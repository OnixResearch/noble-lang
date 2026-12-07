/-
# Consumer-Owned Reflective Symbolic NVMe Queue Contract Checker &
# Candidate-Parametric Closed Composed E2E Theorem (`NobleNvmeQueueReflectiveSem`)

Step 3 Wave 1 Track 1 (`s3-reflective-lean`) — Pure Lean 4.35 reflective symbolic execution,
precondition-guarded `BitVec 64` algebraic normalizer, executed write-footprint tracker, and
candidate-parametric closed machine-trace E2E authorization theorem for ANY unseen AI-authored
NVMe v2 queue `.nssa` candidate (`os_nvme_queue_v2` frozen contract) with ZERO per-candidate
Lean proofs and ZERO untrusted producer tactics!

Imports `NobleComposedNvmeAuthE2E` strictly read-only. Unconditional across ALL 64-bit `cq_phase`
values (Fable 5.2 Audit `P1-2` closed: zero external `cq_phase ∈ {0, 1}` antecedent; `phaseMatch`
implies `cq_phase ∈ {0, 1}` locally on non-stale POLL paths only).
Axiom footprint: strictly ⊆ `["propext", "Classical.choice", "Quot.sound"]`
(0 `sorryAx`, 0 `admit`, 0 `native_decide`, 0 `bv_decide`), verified under ALL THREE
pinned Lean 4.35 kernels (`nanoda_bin` strict 8 MiB stack, `con-ron --verified --jobs=1`,
and `leanchecker-paranoid --fresh`).
-/
import NobleComposedNvmeAuthE2E

namespace NobleNvmeQueueReflectiveSem

open NobleMemSem (Mem MemRange memFramePreserved inAnyRangeSpanB inRange inRangeB
  inRangeSpanB readU8Bv readU16 readU32 readU64 writeU8 writeU8Bv writeU16 writeU32 writeU64)
open X86_64MemSem (MemAbiInitState MemAbiPostState)
open X86_64CallLinkSem (ScalarBinOp LoadWidth evalScalarBinOp evalArgAt readLoadWidth
  CalleeContract LinkEntry LinkedCallee CalleeFramePreserving StackMemDisjoint stackRange
  spanInRanges spanInRanges_subspan argAt4
  linkTableWellFormed hasBytesAt SlotEnv updateSlot initSlotEnv)
open X86_64StoreWorldSem (StoreWidth MemRegionClass StoreWorldStmt StoreWorldProg World
  StoreWorldEntryPre SWEntryPreSat SWEntryPreSatRaw SWPreMapSound StoreWorldCallee
  checkStoreWorldSafeWithCallees checkStoreWorldSafeWithCallees_sound
  validateStoreWorldLinked swArityOkB checkSWEntryPreSat swStaticStackBound
  store_world_to_callee_contract storeWorldToCalleeContract
  execSWLinkedCalleeInclusiveFn peakStackSWLinkedCalleeInclusiveFn
  evalStoreWorldStmt evalStoreWorldProg evalSWForIter
  readLoadWidthBE writeStoreWidth writeStoreWidthBE)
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
  runSWLinkedConcreteDetInclusiveState_fuel_det)
open NobleRegAllocTraceSem
open NobleComposedNvmeAuthE2E

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ============================================================================
    SECTION 1: Executed Write-Footprint Evaluator (`evalStoreWorldProgWithLog`)
               with Exact Erasure to `evalStoreWorldProg`
    ============================================================================ -/

/-- A single concrete `buf.store` / `buf.storeBE` execution event recorded by
`evalStoreWorldStmtWithLog` (NEVER deduplicated or collapsed — rules out transient
store-then-restore on rejected/full/stale queue paths!). -/
structure ConcreteWrite where
  width : StoreWidth
  addr  : BitVec 64
  val   : BitVec 64
  deriving DecidableEq, Repr

/-- Pure executable iteration helper threading linear `World` AND exact write log. -/
def evalSWForIterWithLog
    (step : BitVec 64 → SlotEnv → World → SlotEnv × World × List ConcreteWrite)
    (base : Nat) : Nat → SlotEnv → World → SlotEnv × World × List ConcreteWrite
  | 0, env, w => (env, w, [])
  | k + 1, env, w =>
    let (env1, w1, l1) := step (BitVec.ofNat 64 base) env w
    let (env2, w2, l2) := evalSWForIterWithLog step (base + 1) k env1 w1
    (env2, w2, l1 ++ l2)

/-- Instrumented linear-`World` evaluator logging EVERY executed `buf.store` / `buf.storeBE`. -/
def evalStoreWorldStmtWithLog (linkTable : List LinkEntry) :
    StoreWorldStmt → SlotEnv → World → SlotEnv × World × List ConcreteWrite
  | .nop, env, w => (env, w, [])
  | .setConst dst imm, env, w => (updateSlot env dst imm, w, [])
  | .copy dst src, env, w => (updateSlot env dst (env src), w, [])
  | .binOp op dst lhs rhs, env, w =>
    (updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs)), w, [])
  | .load _ lw dst base idx, env, w =>
    (updateSlot env dst (readLoadWidth w.mem (env base + env idx) lw), w, [])
  | .loadBE _ lw dst base idx, env, w =>
    (updateSlot env dst (readLoadWidthBE w.mem (env base + env idx) lw), w, [])
  | .store _ sw base idx val, env, w =>
    let addr := env base + env idx
    let v := env val
    (env, { mem := writeStoreWidth w.mem addr sw v }, [{ width := sw, addr := addr, val := v }])
  | .storeBE _ sw base idx val, env, w =>
    let addr := env base + env idx
    let v := env val
    (env, { mem := writeStoreWidthBE w.mem addr sw v }, [{ width := sw, addr := addr, val := v }])
  | .call dst calleeIdx _ args, env, w
  | .callSW dst calleeIdx _ args, env, w =>
    match linkTable[calleeIdx]? with
    | some e =>
      let a0 := evalArgAt env args 0
      let a1 := evalArgAt env args 1
      let a2 := evalArgAt env args 2
      let a3 := evalArgAt env args 3
      (updateSlot env dst (e.contract.specRet a0 a1 a2 a3 w.mem),
       { mem := e.contract.specMem a0 a1 a2 a3 w.mem }, [])
    | none => (env, w, [])
  | .ifNz cond thenBody elseBody, env, w =>
    if env cond != 0#64 then
      evalStoreWorldStmtWithLog linkTable thenBody env w
    else
      evalStoreWorldStmtWithLog linkTable elseBody env w
  | .forLoop countSlot iterSlot body, env, w =>
    let cnt := (env countSlot).toNat
    let env0 := updateSlot env iterSlot 0#64
    let stepFn := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (e1, w1, l1) := evalStoreWorldStmtWithLog linkTable body e w0
      (updateSlot e1 iterSlot (i + 1#64), w1, l1)
    evalSWForIterWithLog stepFn 0 cnt env0 w
  | .pair s1 s2, env, w =>
    let (env1, w1, l1) := evalStoreWorldStmtWithLog linkTable s1 env w
    let (env2, w2, l2) := evalStoreWorldStmtWithLog linkTable s2 env1 w1
    (env2, w2, l1 ++ l2)

/-- Instrumented `StoreWorldProg` evaluator returning `(retVal, finalMem, executedWrites)`. -/
def evalStoreWorldProgWithLog (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) : BitVec 64 × Mem × List ConcreteWrite :=
  let (env1, w1, log1) :=
    evalStoreWorldStmtWithLog linkTable prog.body (initSlotEnv a0 a1 a2 a3) { mem := mem }
  (env1 prog.retSlot, w1.mem, log1)

private theorem evalSWForIterWithLog_erases
    {stepL : BitVec 64 → SlotEnv → World → SlotEnv × World × List ConcreteWrite}
    {step  : BitVec 64 → SlotEnv → World → SlotEnv × World}
    (hstep : ∀ i e w,
      let r := stepL i e w
      (r.1, r.2.1) = step i e w) :
    ∀ (base k : Nat) (env : SlotEnv) (w : World),
      let r := evalSWForIterWithLog stepL base k env w
      (r.1, r.2.1) = evalSWForIter step base k env w := by
  intro base k
  induction k generalizing base with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro env w
    simp only [evalSWForIterWithLog, evalSWForIter]
    have h1 := hstep (BitVec.ofNat 64 base) env w
    dsimp only at h1
    cases hs : stepL (BitVec.ofNat 64 base) env w with
    | mk e1 wl1 =>
      rcases wl1 with ⟨w1, l1⟩
      rw [hs] at h1
      dsimp only at h1
      rw [← h1]
      exact ih (base + 1) e1 w1

theorem evalStoreWorldStmtWithLog_erases (linkTable : List LinkEntry) :
    ∀ (stmt : StoreWorldStmt) (env : SlotEnv) (w : World),
      let r := evalStoreWorldStmtWithLog linkTable stmt env w
      (r.1, r.2.1) = evalStoreWorldStmt linkTable stmt env w := by
  intro stmt
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _
  | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _ =>
    intro _ _; rfl
  | call _ cIdx _ _ | callSW _ cIdx _ _ =>
    intro env w
    simp only [evalStoreWorldStmtWithLog, evalStoreWorldStmt]
    cases linkTable[cIdx]? <;> rfl
  | ifNz cond t e iht ihe =>
    intro env w
    simp only [evalStoreWorldStmtWithLog, evalStoreWorldStmt]
    split
    · exact iht env w
    · exact ihe env w
  | forLoop cnt it b ihb =>
    intro env w
    simp only [evalStoreWorldStmtWithLog, evalStoreWorldStmt]
    apply evalSWForIterWithLog_erases
    intro i e w0
    have h := ihb e w0
    dsimp only at h ⊢
    cases hr : evalStoreWorldStmtWithLog linkTable b e w0 with
    | mk e1 wl1 =>
      rcases wl1 with ⟨w1, l1⟩
      rw [hr] at h
      dsimp only at h ⊢
      rw [← h]
  | pair s1 s2 ih1 ih2 =>
    intro env w
    simp only [evalStoreWorldStmtWithLog, evalStoreWorldStmt]
    have h1 := ih1 env w
    dsimp only at h1
    cases hr1 : evalStoreWorldStmtWithLog linkTable s1 env w with
    | mk e1 wl1 =>
      rcases wl1 with ⟨w1, l1⟩
      rw [hr1] at h1
      dsimp only at h1
      rw [← h1]
      exact ih2 e1 w1

theorem evalStoreWorldProgWithLog_erases (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) :
    let r := evalStoreWorldProgWithLog prog linkTable a0 a1 a2 a3 mem
    (r.1, r.2.1) = evalStoreWorldProg prog linkTable a0 a1 a2 a3 mem := by
  dsimp only [evalStoreWorldProgWithLog, evalStoreWorldProg]
  have h := evalStoreWorldStmtWithLog_erases linkTable prog.body (initSlotEnv a0 a1 a2 a3) { mem := mem }
  dsimp only at h
  cases hr : evalStoreWorldStmtWithLog linkTable prog.body (initSlotEnv a0 a1 a2 a3) { mem := mem } with
  | mk e1 wl1 =>
    rcases wl1 with ⟨w1, l1⟩
    rw [hr] at h
    dsimp only at h ⊢
    rw [← h]

/-- Predicate characterizing every non-mutating case of the frozen NVMe v2 queue contract:
`qsize ≠ 16`, invalid `op ∉ {1, 2}`, `submit_bad_cmd`, `submit_full`, or `poll_stale_cqe`. -/
def nvmeV2IsNonMutating (m : Mem) (n io op : BitVec 64) : Prop :=
  ¬ NvmeV2Qsize16 m n ∨
  (op ≠ 1#64 ∧ op ≠ 2#64) ∨
  (op = 1#64 ∧ ¬ NvmeV2ValidSubmit m n io) ∨
  (op = 1#64 ∧ NvmeV2ValidSubmit m n io ∧ NvmeV2Full m n) ∨
  (op = 2#64 ∧ ¬ NvmeV2PhaseMatches m n)

/-! ============================================================================
    SECTION 2: Low-Level Memory & BitVec 64 Algebraic Lemmas
    ============================================================================ -/

private theorem bv64_add_zero_right (x : BitVec 64) : x + 0#64 = x := BitVec.add_zero x
private theorem bv64_add_zero_left (x : BitVec 64) : 0#64 + x = x := BitVec.zero_add x
private theorem bv64_sub_zero (x : BitVec 64) : x - 0#64 = x := BitVec.sub_zero x
private theorem bv64_sub_eq_add_neg (x y : BitVec 64) : x - y = x + (-y) := BitVec.sub_eq_add_neg x y
private theorem bv64_mul_one_right (x : BitVec 64) : x * 1#64 = x := BitVec.mul_one x
private theorem bv64_mul_one_left (x : BitVec 64) : 1#64 * x = x := BitVec.one_mul x
private theorem bv64_mul_zero_right (x : BitVec 64) : x * 0#64 = 0#64 := BitVec.mul_zero
private theorem bv64_mul_zero_left (x : BitVec 64) : 0#64 * x = 0#64 := BitVec.zero_mul
private theorem bv64_and_zero_right (x : BitVec 64) : x &&& 0#64 = 0#64 := BitVec.and_zero
private theorem bv64_and_zero_left (x : BitVec 64) : 0#64 &&& x = 0#64 := BitVec.zero_and
private theorem bv64_allOnes_eq : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
private theorem bv64_and_allOnes_right (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := by
  rw [bv64_allOnes_eq]; exact BitVec.and_allOnes
private theorem bv64_and_allOnes_left (x : BitVec 64) : 0xffffffffffffffff#64 &&& x = x := by
  rw [bv64_allOnes_eq]; exact BitVec.allOnes_and
private theorem bv64_and_self (x : BitVec 64) : x &&& x = x := BitVec.and_self
private theorem bv64_or_zero_right (x : BitVec 64) : x ||| 0#64 = x := BitVec.or_zero
private theorem bv64_or_zero_left (x : BitVec 64) : 0#64 ||| x = x := BitVec.zero_or
private theorem bv64_or_allOnes_right (x : BitVec 64) : x ||| 0xffffffffffffffff#64 = 0xffffffffffffffff#64 := by
  rw [bv64_allOnes_eq]; exact BitVec.or_allOnes
private theorem bv64_or_allOnes_left (x : BitVec 64) : 0xffffffffffffffff#64 ||| x = 0xffffffffffffffff#64 := by
  rw [bv64_allOnes_eq]; exact BitVec.allOnes_or
private theorem bv64_or_self (x : BitVec 64) : x ||| x = x := BitVec.or_self
private theorem bv64_xor_zero_right (x : BitVec 64) : x ^^^ 0#64 = x := BitVec.xor_zero
private theorem bv64_xor_zero_left (x : BitVec 64) : 0#64 ^^^ x = x := BitVec.zero_xor
private theorem bv64_xor_self (x : BitVec 64) : x ^^^ x = 0#64 := BitVec.xor_self

private theorem bv64_getElem_mask_pow (m : Nat) (hm : m ≤ 64) (k : Nat) (hk : k < 64) :
    (BitVec.ofNat 64 (2 ^ m - 1))[k] = decide (k < m) := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
  have hlt : 2 ^ m - 1 < 2 ^ 64 := by
    have : 2 ^ m ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hm
    have : 0 < 2 ^ m := Nat.two_pow_pos m
    omega
  rw [Nat.mod_eq_of_lt hlt, Nat.testBit_two_pow_sub_one]

/-- Sound `BitVec 64` SQ offset equivalence: `((x & 15) << 6) & 0x3c0 = (x & 15) * 64`. -/
theorem bv64_sq_off_shl_mask (x : BitVec 64) :
    (((x &&& 15#64) <<< 6) &&& 0x3c0#64) = 64#64 * (x &&& 15#64) := by
  apply BitVec.eq_of_toNat_eq
  have h15 : (x &&& 15#64).toNat < 16 := by
    rw [BitVec.toNat_and]; have h := Nat.and_le_right (n := x.toNat) (m := (15#64 : BitVec 64).toNat)
    have h15v : (15#64 : BitVec 64).toNat = 15 := rfl; omega
  have hsh : ((x &&& 15#64) <<< 6).toNat = (x &&& 15#64).toNat * 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have : 2 ^ 6 = 64 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
  have hmul : (64#64 * (x &&& 15#64)).toNat = (x &&& 15#64).toNat * 64 := by
    rw [BitVec.toNat_mul, show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_and, hsh, hmul]
  have h16 : (x &&& 15#64).toNat < 16 := h15
  generalize (x &&& 15#64).toNat = k at h16 ⊢
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => omega

/-- Sound `BitVec 64` SQ offset equivalence without outer mask: `(x & 15) << 6 = 64 * (x & 15)`. -/
theorem bv64_sq_off_shl (x : BitVec 64) :
    ((x &&& 15#64) <<< 6) = 64#64 * (x &&& 15#64) := by
  apply BitVec.eq_of_toNat_eq
  have h15 : (x &&& 15#64).toNat < 16 := by
    rw [BitVec.toNat_and]; have h := Nat.and_le_right (n := x.toNat) (m := (15#64 : BitVec 64).toNat)
    have h15v : (15#64 : BitVec 64).toNat = 15 := rfl; omega
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul,
      show (64#64 : BitVec 64).toNat = 64 from rfl, show 2 ^ 6 = 64 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Sound `BitVec 64` SQ offset equivalence with shift before mask: `(x << 6) & 0x3c0 = 64 * (x & 15)`. -/
theorem bv64_sq_off_shl_premask (x : BitVec 64) :
    ((x <<< 6) &&& 0x3c0#64) = 64#64 * (x &&& 15#64) := by
  rw [← bv64_sq_off_shl_mask x]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft]
  by_cases hlt : i < 6
  · simp [hlt]
  · by_cases hlt10 : i < 10
    · have h1 : (15#64 : BitVec 64)[i - 6]'(by omega) = true := by
        have h := bv64_getElem_mask_pow 4 (by decide) (i - 6) (by omega)
        change (BitVec.ofNat 64 (2 ^ 4 - 1))[i - 6]'(by omega) = true
        rw [h]; simp [show i - 6 < 4 by omega]
      simp [hlt, h1]
    · have h0 : (0x3c0#64 : BitVec 64)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, show (0x3c0#64 : BitVec 64).toNat = 960 from rfl]
        exact Nat.testBit_lt_two_pow (by
          have : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
      simp [h0]

/-- Sound `BitVec 64` CQ offset equivalence: `((x & 15) << 4) & 0xf0 = 16 * (x & 15)`. -/
theorem bv64_cq_off_shl_mask (x : BitVec 64) :
    (((x &&& 15#64) <<< 4) &&& 0xf0#64) = 16#64 * (x &&& 15#64) := by
  apply BitVec.eq_of_toNat_eq
  have h15 : (x &&& 15#64).toNat < 16 := by
    rw [BitVec.toNat_and]; have h := Nat.and_le_right (n := x.toNat) (m := (15#64 : BitVec 64).toNat)
    have h15v : (15#64 : BitVec 64).toNat = 15 := rfl; omega
  have hsh : ((x &&& 15#64) <<< 4).toNat = (x &&& 15#64).toNat * 16 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have : 2 ^ 4 = 16 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
  have hmul : (16#64 * (x &&& 15#64)).toNat = (x &&& 15#64).toNat * 16 := by
    rw [BitVec.toNat_mul, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_and, hsh, hmul]
  generalize (x &&& 15#64).toNat = k at h15 ⊢
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => omega

/-- Sound `BitVec 64` CQ offset equivalence without outer mask: `(x & 15) << 4 = 16 * (x & 15)`. -/
theorem bv64_cq_off_shl (x : BitVec 64) :
    ((x &&& 15#64) <<< 4) = 16#64 * (x &&& 15#64) := by
  apply BitVec.eq_of_toNat_eq
  have h15 : (x &&& 15#64).toNat < 16 := by
    rw [BitVec.toNat_and]; have h := Nat.and_le_right (n := x.toNat) (m := (15#64 : BitVec 64).toNat)
    have h15v : (15#64 : BitVec 64).toNat = 15 := rfl; omega
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul,
      show (16#64 : BitVec 64).toNat = 16 from rfl, show 2 ^ 4 = 16 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Sound `BitVec 64` CQ offset equivalence with shift before mask: `(x << 4) & 0xf0 = 16 * (x & 15)`. -/
theorem bv64_cq_off_shl_premask (x : BitVec 64) :
    ((x <<< 4) &&& 0xf0#64) = 16#64 * (x &&& 15#64) := by
  rw [← bv64_cq_off_shl_mask x]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft]
  by_cases hlt : i < 4
  · simp [hlt]
  · by_cases hlt8 : i < 8
    · have h1 : (15#64 : BitVec 64)[i - 4]'(by omega) = true := by
        have h := bv64_getElem_mask_pow 4 (by decide) (i - 4) (by omega)
        change (BitVec.ofNat 64 (2 ^ 4 - 1))[i - 4]'(by omega) = true
        rw [h]; simp [show i - 4 < 4 by omega]
      simp [hlt, h1]
    · have h0 : (0xf0#64 : BitVec 64)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, show (0xf0#64 : BitVec 64).toNat = 240 from rfl]
        exact Nat.testBit_lt_two_pow (by
          have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
      simp [h0]

/-- Sound ring-increment mod 16 equivalence: `((x & 15) + 1) & 15 = (x + 1) & 15`. -/
theorem bv64_ring16_inc (x : BitVec 64) :
    (((x &&& 15#64) + 1#64) &&& 15#64) = ((x + 1#64) &&& 15#64) := by
  apply BitVec.eq_of_toNat_eq
  have hm15 : ∀ y : BitVec 64, (y &&& 15#64).toNat = y.toNat % 16 := by
    intro y; rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [hm15, hm15, BitVec.toNat_add, BitVec.toNat_add, hm15,
      show (1#64 : BitVec 64).toNat = 1 from rfl]
  have hx := x.isLt
  have h1 : (x.toNat % 16 + 1) % 2 ^ 64 = x.toNat % 16 + 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  have hmod : ((x.toNat + 1) % 2 ^ 64) % 16 = (x.toNat + 1) % 16 := by
    have hdiv : 16 ∣ 2 ^ 64 := by decide
    exact Nat.mod_mod_of_dvd (x.toNat + 1) hdiv
  rw [hmod]
  omega

/-- Sound `BitVec 64` wrap predicate equivalence: `((x + 1) & 15 == 0) = ((x & 15) == 15)`. -/
theorem bv64_ring16_wrap_iff (x : BitVec 64) :
    (((x + 1#64) &&& 15#64) == 0#64) = ((x &&& 15#64) == 15#64) := by
  have hm15 : ∀ y : BitVec 64, (y &&& 15#64).toNat = y.toNat % 16 := by
    intro y; rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [← bv64_ring16_inc]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.toNat_eq, hm15, BitVec.toNat_add,
    show (0#64 : BitVec 64).toNat = 0 from rfl,
    show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (15#64 : BitVec 64).toNat = 15 from rfl]
  have : (x.toNat % 16 + 1) % 2 ^ 64 = x.toNat % 16 + 1 := Nat.mod_eq_of_lt (by omega)
  rw [this]; omega

/-- Precondition-guarded `cq_phase` flip lemma: `cq_phase ^ 1 = 1 - cq_phase`
STRICTLY guarded by `cq_phase = 0#64 ∨ cq_phase = 1#64`! -/
theorem bv64_phase_xor1_eq_sub1 (p : BitVec 64) (hp : p = 0#64 ∨ p = 1#64) :
    p ^^^ 1#64 = 1#64 - p := by
  rcases hp with rfl | rfl <;> decide

theorem bv64_phase_xor1_eq_add1_and1 (p : BitVec 64) (hp : p = 0#64 ∨ p = 1#64) :
    p ^^^ 1#64 = (p + 1#64) &&& 1#64 := by
  rcases hp with rfl | rfl <;> decide

theorem bv64_phase_xor1_eq_is0 (p : BitVec 64) (hp : p = 0#64 ∨ p = 1#64) :
    p ^^^ 1#64 = (if p == 0#64 then 1#64 else 0#64) := by
  rcases hp with rfl | rfl <;> decide

theorem bv64_phase_xor_bit_eq_add_and1 (p : BitVec 64) (b : Bool) (hp : p = 0#64 ∨ p = 1#64) :
    p ^^^ (if b then 1#64 else 0#64) = (p + (if b then 1#64 else 0#64)) &&& 1#64 := by
  rcases hp with rfl | rfl <;> cases b <;> decide

/-- Sound `BitVec 64` range/comparison lemmas. -/
theorem bv64_ult16_eq_ule15 (a : BitVec 64) :
    BitVec.ult a 16#64 = BitVec.ule a 15#64 := by
  simp only [BitVec.ult, BitVec.ule, show (16#64 : BitVec 64).toNat = 16 from rfl,
    show (15#64 : BitVec 64).toNat = 15 from rfl]
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

theorem bv64_ule2_eq_ult3 (a : BitVec 64) :
    BitVec.ule a 2#64 = BitVec.ult a 3#64 := by
  simp only [BitVec.ult, BitVec.ule, show (2#64 : BitVec 64).toNat = 2 from rfl,
    show (3#64 : BitVec 64).toNat = 3 from rfl]
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

theorem bv64_ule2_iff_eq012 (a : BitVec 64) :
    BitVec.ule a 2#64 = ((a == 0#64) || (a == 1#64) || (a == 2#64)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ule, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    BitVec.toNat_eq,
    show (0#64 : BitVec 64).toNat = 0 from rfl,
    show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (2#64 : BitVec 64).toNat = 2 from rfl]
  omega

theorem bv64_nlb_sub1_ult8_iff (nlb : BitVec 64) :
    BitVec.ult (nlb - 1#64) 8#64 = (BitVec.ule 1#64 nlb && BitVec.ule nlb 8#64) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ult, BitVec.ule, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_sub,
    show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (8#64 : BitVec 64).toNat = 8 from rfl]
  have hn := nlb.isLt
  by_cases h0 : nlb.toNat = 0
  · rw [h0]; omega
  · have hmod : (2 ^ 64 - 1 + nlb.toNat) % 2 ^ 64 = nlb.toNat - 1 := by
      have : 2 ^ 64 - 1 + nlb.toNat = 2 ^ 64 + (nlb.toNat - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega

theorem bv64_nlb_sub1_ule7_iff (nlb : BitVec 64) :
    BitVec.ule (nlb - 1#64) 7#64 = (BitVec.ule 1#64 nlb && BitVec.ule nlb 8#64) := by
  rw [← bv64_nlb_sub1_ult8_iff]
  simp only [BitVec.ult, BitVec.ule, show (7#64 : BitVec 64).toNat = 7 from rfl,
    show (8#64 : BitVec 64).toNat = 8 from rfl]
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

theorem bv64_op_sub1_ult2_iff (op : BitVec 64) :
    BitVec.ult (op - 1#64) 2#64 = ((op == 1#64) || (op == 2#64)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ult, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    BitVec.toNat_eq, BitVec.toNat_sub,
    show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (2#64 : BitVec 64).toNat = 2 from rfl]
  have ho := op.isLt
  by_cases h0 : op.toNat = 0
  · rw [h0]; omega
  · have hmod : (2 ^ 64 - 1 + op.toNat) % 2 ^ 64 = op.toNat - 1 := by
      have : 2 ^ 64 - 1 + op.toNat = 2 ^ 64 + (op.toNat - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega

theorem bv64_prp_shl52_eq_and4095 (x : BitVec 64) :
    ((x <<< 52) == 0#64) = ((x &&& 4095#64) == 0#64) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_shiftLeft,
    BitVec.toNat_and, Nat.shiftLeft_eq,
    show (0#64 : BitVec 64).toNat = 0 from rfl,
    show (4095#64 : BitVec 64).toNat = 2 ^ 12 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  have hpow : 2 ^ 64 = 2 ^ 12 * 2 ^ 52 := by decide
  rw [hpow]
  constructor
  · intro h
    have hd : 2 ^ 12 * 2 ^ 52 ∣ x.toNat * 2 ^ 52 := Nat.dvd_of_mod_eq_zero h
    have hd2 : 2 ^ 12 ∣ x.toNat := (Nat.mul_dvd_mul_iff_right (by decide : 0 < 2 ^ 52)).mp hd
    exact Nat.mod_eq_zero_of_dvd hd2
  · intro h
    have hd : 2 ^ 12 ∣ x.toNat := Nat.dvd_of_mod_eq_zero h
    have hd2 : 2 ^ 12 * 2 ^ 52 ∣ x.toNat * 2 ^ 52 := Nat.mul_dvd_mul_right hd (2 ^ 52)
    exact Nat.mod_eq_zero_of_dvd hd2

theorem bv64_u16_shr1_eq_andFFFE (v : BitVec 16) :
    (((BitVec.zeroExtend 64 v) >>> 1) == 0#64) =
    (((BitVec.zeroExtend 64 v) &&& 0xFFFE#64) == 0#64) := by
  have hzero : ∀ x : BitVec 64, x = 0#64 ↔ ∀ i : Nat, (hi : i < 64) → x[i] = false := by
    intro x
    constructor
    · intro hx i hi; subst hx; simp
    · intro hall; ext i hi; simp [hall i hi]
  have hge16 : ∀ k : Nat, ¬ k < 16 → v.getLsbD k = false := by
    intro k hk
    change v.toNat.testBit k = false
    have hv := v.isLt
    have hpow : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact Nat.testBit_lt_two_pow (by omega)
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, hzero]
  constructor
  · intro h i hi
    simp only [BitVec.getElem_and, BitVec.getElem_setWidth]
    cases i with
    | zero =>
      have h0 : (0xFFFE#64 : BitVec 64)[0] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]; decide
      rw [h0, Bool.and_false]
    | succ k =>
      by_cases h16 : k + 1 < 16
      · have hk := h k (by omega)
        simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_setWidth, Nat.add_comm 1 k] at hk
        simp only [show k + 1 < 64 by omega, decide_true, Bool.true_and] at hk
        rw [hk, Bool.false_and]
      · rw [hge16 (k + 1) h16, Bool.false_and]
  · intro h i hi
    simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_setWidth]
    by_cases h16 : i + 1 < 16
    · have hi1 := h (i + 1) (by omega)
      simp only [BitVec.getElem_and, BitVec.getElem_setWidth] at hi1
      have hm : (0xFFFE#64 : BitVec 64)[i + 1]'(by omega) = true := by
        rw [BitVec.getElem_eq_testBit_toNat, show (0xFFFE#64 : BitVec 64).toNat = 65534 from rfl]
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => decide
        | _ + 15 => omega
      rw [hm, Bool.and_true] at hi1
      rw [Nat.add_comm 1 i, hi1, Bool.and_false]
    · rw [hge16 (1 + i) (by omega), Bool.and_false]

theorem bv64_u16_andFFFF (v : BitVec 16) :
    (BitVec.zeroExtend 64 v) &&& 0xFFFF#64 = BitVec.zeroExtend 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth,
      show (0xFFFF#64 : BitVec 64).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hv := v.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem bv64_slba_end_equiv (slba nlb maxLba : BitVec 64) :
    (BitVec.ule slba (slba + nlb) && BitVec.ule (slba + nlb) maxLba) =
    (BitVec.ule slba maxLba && BitVec.ule nlb (maxLba - slba)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_sub]
  have hs := slba.isLt; have hn := nlb.isLt; have hm := maxLba.isLt
  constructor
  · rintro ⟨hno, hend⟩
    have hlt : slba.toNat + nlb.toNat < 2 ^ 64 := by
      by_cases h : slba.toNat + nlb.toNat < 2 ^ 64
      · exact h
      · have hmod : (slba.toNat + nlb.toNat) % 2 ^ 64 = slba.toNat + nlb.toNat - 2 ^ 64 := by
          have : slba.toNat + nlb.toNat = 2 ^ 64 + (slba.toNat + nlb.toNat - 2 ^ 64) := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hno; omega
    rw [Nat.mod_eq_of_lt hlt] at hend
    have hsub : (2 ^ 64 - slba.toNat + maxLba.toNat) % 2 ^ 64 = maxLba.toNat - slba.toNat := by
      have : 2 ^ 64 - slba.toNat + maxLba.toNat = 2 ^ 64 + (maxLba.toNat - slba.toNat) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; omega
  · rintro ⟨hsle, hnle⟩
    have hsub : (2 ^ 64 - slba.toNat + maxLba.toNat) % 2 ^ 64 = maxLba.toNat - slba.toNat := by
      have : 2 ^ 64 - slba.toNat + maxLba.toNat = 2 ^ 64 + (maxLba.toNat - slba.toNat) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at hnle
    rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem bv64_add_noovf_symm (slba nlb : BitVec 64) :
    BitVec.ule nlb (slba + nlb) = BitVec.ule slba (slba + nlb) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_add]
  have hs := slba.isLt; have hn := nlb.isLt
  by_cases hlt : slba.toNat + nlb.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hmod : (slba.toNat + nlb.toNat) % 2 ^ 64 = slba.toNat + nlb.toNat - 2 ^ 64 := by
      have : slba.toNat + nlb.toNat = 2 ^ 64 + (slba.toNat + nlb.toNat - 2 ^ 64) := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega

theorem bv64_cdw0_extract32_nomask (sub0 opcode : BitVec 64) :
    BitVec.extractLsb' 0 32 ((sub0 <<< 16) ||| opcode) =
    BitVec.extractLsb' 0 32 (((sub0 &&& 0xFFFF#64) <<< 16) ||| opcode) := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', Nat.zero_add]
  have hlt64 : i < 64 := by omega
  rw [BitVec.getLsbD_eq_getElem hlt64, BitVec.getLsbD_eq_getElem hlt64]
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_and]
  by_cases h16 : i < 16
  · simp [h16]
  · have hmask : (0xFFFF#64 : BitVec 64)[i - 16]'(by omega) = true := by
      have h := bv64_getElem_mask_pow 16 (by decide) (i - 16) (by omega)
      change (BitVec.ofNat 64 (2 ^ 16 - 1))[i - 16]'(by omega) = true
      rw [h]; simp [show i - 16 < 16 by omega]
    simp [h16, hmask]

theorem bv64_cdw0_add_eq_or (sub0 opcode : BitVec 64) (hop : opcode.toNat ≤ 2) :
    (((sub0 &&& 0xFFFF#64) <<< 16) + opcode) =
    (((sub0 &&& 0xFFFF#64) <<< 16) ||| opcode) := by
  have hcases : opcode = 0#64 ∨ opcode = 1#64 ∨ opcode = 2#64 := by
    have h : opcode.toNat = 0 ∨ opcode.toNat = 1 ∨ opcode.toNat = 2 := by omega
    rcases h with h0 | h1 | h2
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h1))
    · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h2))
  have hshLow : (((sub0 &&& 0xFFFF#64) <<< 16) &&& 3#64) = 0#64 := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_zero]
    by_cases h16 : i < 16
    · simp [h16]
    · have h3 : (3#64 : BitVec 64)[i] = false := by
        have h := bv64_getElem_mask_pow 2 (by decide) i hi
        change (BitVec.ofNat 64 (2 ^ 2 - 1))[i] = false
        rw [h]; simp [show ¬ i < 2 by omega]
      simp [h3]
  rcases hcases with rfl | rfl | rfl
  · simp
  · apply BitVec.add_eq_or_of_and_eq_zero
    ext i hi
    have h0 := congrArg (fun v : BitVec 64 => v[i]) hshLow
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at h0 ⊢
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have : (1#64 : BitVec 64)[i] = false := by
        have h := bv64_getElem_mask_pow 1 (by decide) i hi
        change (BitVec.ofNat 64 (2 ^ 1 - 1))[i] = false
        rw [h]; simp [show ¬ i < 1 by omega]
      simp [this]
  · apply BitVec.add_eq_or_of_and_eq_zero
    ext i hi
    have h0 := congrArg (fun v : BitVec 64 => v[i]) hshLow
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at h0 ⊢
    by_cases hi1 : i = 1
    · subst hi1; simp
    · have : (2#64 : BitVec 64)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, show (2#64 : BitVec 64).toNat = 2 from rfl]
        cases i with
        | zero => decide
        | succ k =>
          cases k with
          | zero => exact absurd rfl hi1
          | succ k' =>
            have hpow : 4 ≤ 2 ^ (k' + 2) := by
              have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k' + 2 by omega)
              simpa using this
            exact Nat.testBit_lt_two_pow (show (2 : Nat) < 2 ^ (k' + 2) by omega)
      simp [this]

/-! ### Byte-Level Memory Store/Load Disjointness & Overwrite Lemmas -/

private theorem writeU8Bv_at_eq (m : Mem) (addr : BitVec 64) (v : BitVec 8) :
    writeU8Bv m addr v addr = UInt8.ofBitVec v := by
  simp [writeU8Bv, writeU8]

private theorem writeU8Bv_at_ne (m : Mem) {addr a : BitVec 64} (v : BitVec 8) (hne : a ≠ addr) :
    writeU8Bv m addr v a = m a := by
  simp [writeU8Bv, writeU8, beq_false_of_ne hne]

private theorem writeU8Bv_comm (m : Mem) {a1 a2 : BitVec 64} (v1 v2 : BitVec 8) (hne : a1 ≠ a2) :
    writeU8Bv (writeU8Bv m a1 v1) a2 v2 = writeU8Bv (writeU8Bv m a2 v2) a1 v1 := by
  funext a
  by_cases h1 : a = a1
  · subst h1; simp [writeU8Bv, writeU8, beq_false_of_ne hne]
  · by_cases h2 : a = a2
    · subst h2; simp [writeU8Bv, writeU8, beq_false_of_ne (Ne.symm hne)]
    · simp [writeU8Bv, writeU8, beq_false_of_ne h1, beq_false_of_ne h2]

private theorem writeStoreWidth_outside (m : Mem) {addr a : BitVec 64} {sw : StoreWidth} {v : BitVec 64}
    (hout : ∀ k : Nat, k < sw.byteWidth → a ≠ addr + BitVec.ofNat 64 k) :
    writeStoreWidth m addr sw v a = m a := by
  have h0 : a ≠ addr := by simpa using hout 0 (by cases sw <;> decide)
  cases sw with
  | u8 =>
    exact writeU8Bv_at_ne m _ h0
  | u16 =>
    simp only [writeStoreWidth, writeU16]
    rw [writeU8Bv_at_ne _ _ (hout 1 (by decide)), writeU8Bv_at_ne _ _ h0]
  | u32 =>
    simp only [writeStoreWidth, writeU32]
    rw [writeU8Bv_at_ne _ _ (hout 3 (by decide)), writeU8Bv_at_ne _ _ (hout 2 (by decide)),
        writeU8Bv_at_ne _ _ (hout 1 (by decide)), writeU8Bv_at_ne _ _ h0]
  | u64 =>
    simp only [writeStoreWidth]
    rw [← writeMem64Le_eq_writeU64]
    exact writeMem64Le_outside m addr v a (fun k hk => hout k hk)

private theorem writeStoreWidth_comm_disjoint (m : Mem)
    {a1 a2 : BitVec 64} {w1 w2 : StoreWidth} {v1 v2 : BitVec 64}
    (hdisj : rangesDisjoint a1 w1.byteWidth a2 w2.byteWidth) :
    writeStoreWidth (writeStoreWidth m a1 w1 v1) a2 w2 v2 =
    writeStoreWidth (writeStoreWidth m a2 w2 v2) a1 w1 v1 := by
  funext a
  by_cases h1 : ∃ k, k < w1.byteWidth ∧ a = a1 + BitVec.ofNat 64 k
  · rcases h1 with ⟨k1, hk1, rfl⟩
    have hout2 : ∀ k2, k2 < w2.byteWidth → a1 + BitVec.ofNat 64 k1 ≠ a2 + BitVec.ofNat 64 k2 :=
      fun k2 hk2 => hdisj k1 k2 hk1 hk2
    rw [writeStoreWidth_outside _ hout2]
    -- At `a1 + k1`, the outer `writeStoreWidth _ a1 w1 v1` writes a fixed byte independent of base mem!
    have hsame : ∀ m1 m2 : Mem,
        writeStoreWidth m1 a1 w1 v1 (a1 + BitVec.ofNat 64 k1) =
        writeStoreWidth m2 a1 w1 v1 (a1 + BitVec.ofNat 64 k1) := by
      intro m1 m2
      have hbyte : ∀ (n1 n2 : Mem) (p : BitVec 64) (b : BitVec 8),
          (p = a1 + BitVec.ofNat 64 k1 ∨ n1 (a1 + BitVec.ofNat 64 k1) = n2 (a1 + BitVec.ofNat 64 k1)) →
          writeU8Bv n1 p b (a1 + BitVec.ofNat 64 k1) = writeU8Bv n2 p b (a1 + BitVec.ofNat 64 k1) := by
        intro n1 n2 p b h
        by_cases hp : a1 + BitVec.ofNat 64 k1 = p
        · subst hp; simp [writeU8Bv, writeU8]
        · rcases h with rfl | hEq
          · exact absurd rfl hp
          · simp [writeU8Bv, writeU8, beq_false_of_ne hp, hEq]
      cases w1 with
      | u8 =>
        have hk0 : k1 = 0 := by simp [StoreWidth.byteWidth] at hk1; omega
        subst hk0; simp [writeStoreWidth, writeU8Bv, writeU8]
      | u16 =>
        have hk : k1 = 0 ∨ k1 = 1 := by simp [StoreWidth.byteWidth] at hk1; omega
        simp only [writeStoreWidth, writeU16]
        rcases hk with rfl | rfl
        · exact hbyte _ _ _ _ (Or.inr (by simp [writeU8Bv, writeU8]))
        · exact hbyte _ _ _ _ (Or.inl rfl)
      | u32 =>
        have hk : k1 = 0 ∨ k1 = 1 ∨ k1 = 2 ∨ k1 = 3 := by simp [StoreWidth.byteWidth] at hk1; omega
        simp only [writeStoreWidth, writeU32]
        rcases hk with rfl | rfl | rfl | rfl
        · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (by simp [writeU8Bv, writeU8]))))))
        · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))
        · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))
        · exact hbyte _ _ _ _ (Or.inl rfl)
      | u64 =>
        have hk : k1 = 0 ∨ k1 = 1 ∨ k1 = 2 ∨ k1 = 3 ∨ k1 = 4 ∨ k1 = 5 ∨ k1 = 6 ∨ k1 = 7 := by
          simp [StoreWidth.byteWidth] at hk1; omega
        simp only [writeStoreWidth, writeU64]
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _
            (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _
              (Or.inr (by simp [writeU8Bv, writeU8]))))))))))))))
        · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _
            (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))))))))))
        · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _
            (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))))))))
        · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _
            (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))))))
        · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))))
        · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))
        · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))
        · exact hbyte _ _ _ _ (Or.inl rfl)
    exact hsame m (writeStoreWidth m a2 w2 v2)
  · have hout1 : ∀ k1, k1 < w1.byteWidth → a ≠ a1 + BitVec.ofNat 64 k1 :=
      fun k1 hk1 heq => h1 ⟨k1, hk1, heq⟩
    rw [writeStoreWidth_outside _ hout1]
    by_cases h2 : ∃ k, k < w2.byteWidth ∧ a = a2 + BitVec.ofNat 64 k
    · rcases h2 with ⟨k2, hk2, rfl⟩
      have hsame2 : ∀ m1 m2 : Mem,
          writeStoreWidth m1 a2 w2 v2 (a2 + BitVec.ofNat 64 k2) =
          writeStoreWidth m2 a2 w2 v2 (a2 + BitVec.ofNat 64 k2) := by
        intro m1 m2
        have hbyte : ∀ (n1 n2 : Mem) (p : BitVec 64) (b : BitVec 8),
            (p = a2 + BitVec.ofNat 64 k2 ∨ n1 (a2 + BitVec.ofNat 64 k2) = n2 (a2 + BitVec.ofNat 64 k2)) →
            writeU8Bv n1 p b (a2 + BitVec.ofNat 64 k2) = writeU8Bv n2 p b (a2 + BitVec.ofNat 64 k2) := by
          intro n1 n2 p b h
          by_cases hp : a2 + BitVec.ofNat 64 k2 = p
          · subst hp; simp [writeU8Bv, writeU8]
          · rcases h with rfl | hEq
            · exact absurd rfl hp
            · simp [writeU8Bv, writeU8, beq_false_of_ne hp, hEq]
        cases w2 with
        | u8 =>
          have hk0 : k2 = 0 := by simp [StoreWidth.byteWidth] at hk2; omega
          subst hk0; simp [writeStoreWidth, writeU8Bv, writeU8]
        | u16 =>
          have hk : k2 = 0 ∨ k2 = 1 := by simp [StoreWidth.byteWidth] at hk2; omega
          simp only [writeStoreWidth, writeU16]
          rcases hk with rfl | rfl
          · exact hbyte _ _ _ _ (Or.inr (by simp [writeU8Bv, writeU8]))
          · exact hbyte _ _ _ _ (Or.inl rfl)
        | u32 =>
          have hk : k2 = 0 ∨ k2 = 1 ∨ k2 = 2 ∨ k2 = 3 := by simp [StoreWidth.byteWidth] at hk2; omega
          simp only [writeStoreWidth, writeU32]
          rcases hk with rfl | rfl | rfl | rfl
          · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (by simp [writeU8Bv, writeU8]))))))
          · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))
          · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))
          · exact hbyte _ _ _ _ (Or.inl rfl)
        | u64 =>
          have hk : k2 = 0 ∨ k2 = 1 ∨ k2 = 2 ∨ k2 = 3 ∨ k2 = 4 ∨ k2 = 5 ∨ k2 = 6 ∨ k2 = 7 := by
            simp [StoreWidth.byteWidth] at hk2; omega
          simp only [writeStoreWidth, writeU64]
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _
              (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _
                (Or.inr (by simp [writeU8Bv, writeU8]))))))))))))))
          · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _
              (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))))))))))
          · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _
              (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))))))))
          · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _
              (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))))))
          · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))))
          · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))
          · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))
          · exact hbyte _ _ _ _ (Or.inl rfl)
      exact hsame2 (writeStoreWidth m a1 w1 v1) m
    · have hout2 : ∀ k2, k2 < w2.byteWidth → a ≠ a2 + BitVec.ofNat 64 k2 :=
        fun k2 hk2 heq => h2 ⟨k2, hk2, heq⟩
      rw [writeStoreWidth_outside _ hout2, writeStoreWidth_outside _ hout1, writeStoreWidth_outside _ hout2]

private theorem writeStoreWidth_overwrite_same (m : Mem) (addr : BitVec 64) (w : StoreWidth) (v1 v2 : BitVec 64) :
    writeStoreWidth (writeStoreWidth m addr w v1) addr w v2 =
    writeStoreWidth m addr w v2 := by
  funext a
  by_cases hin : ∃ k, k < w.byteWidth ∧ a = addr + BitVec.ofNat 64 k
  · rcases hin with ⟨k, hk, rfl⟩
    have hbyte : ∀ (n1 n2 : Mem) (p : BitVec 64) (b : BitVec 8),
        (p = addr + BitVec.ofNat 64 k ∨ n1 (addr + BitVec.ofNat 64 k) = n2 (addr + BitVec.ofNat 64 k)) →
        writeU8Bv n1 p b (addr + BitVec.ofNat 64 k) = writeU8Bv n2 p b (addr + BitVec.ofNat 64 k) := by
      intro n1 n2 p b h
      by_cases hp : addr + BitVec.ofNat 64 k = p
      · subst hp; simp [writeU8Bv, writeU8]
      · rcases h with rfl | hEq
        · exact absurd rfl hp
        · simp [writeU8Bv, writeU8, beq_false_of_ne hp, hEq]
    cases w with
    | u8 =>
      have hk0 : k = 0 := by simp [StoreWidth.byteWidth] at hk; omega
      subst hk0; simp [writeStoreWidth, writeU8Bv, writeU8]
    | u16 =>
      have hk' : k = 0 ∨ k = 1 := by simp [StoreWidth.byteWidth] at hk; omega
      simp only [writeStoreWidth, writeU16]
      rcases hk' with rfl | rfl
      · exact hbyte _ _ _ _ (Or.inr (by simp [writeU8Bv, writeU8]))
      · exact hbyte _ _ _ _ (Or.inl rfl)
    | u32 =>
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp [StoreWidth.byteWidth] at hk; omega
      simp only [writeStoreWidth, writeU32]
      rcases hk' with rfl | rfl | rfl | rfl
      · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (by simp [writeU8Bv, writeU8]))))))
      · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))
      · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))
      · exact hbyte _ _ _ _ (Or.inl rfl)
    | u64 =>
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
        simp [StoreWidth.byteWidth] at hk; omega
      simp only [writeStoreWidth, writeU64]
      rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _
          (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _
            (Or.inr (by simp [writeU8Bv, writeU8]))))))))))))))
      · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _
          (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))))))))))
      · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _
          (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))))))))
      · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _
          (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))))))
      · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))))
      · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))))
      · exact hbyte _ _ _ _ (Or.inr (hbyte _ _ _ _ (Or.inl rfl)))
      · exact hbyte _ _ _ _ (Or.inl rfl)
  · have hout : ∀ k, k < w.byteWidth → a ≠ addr + BitVec.ofNat 64 k :=
      fun k hk heq => hin ⟨k, hk, heq⟩
    rw [writeStoreWidth_outside _ hout, writeStoreWidth_outside _ hout, writeStoreWidth_outside _ hout]

private theorem writeU64_eq_writeU32_pair (m : Mem) (addr v : BitVec 64) :
    writeU64 m addr v =
    writeU32 (writeU32 m addr (BitVec.extractLsb' 0 32 v)) (addr + 4#64) (BitVec.extractLsb' 32 32 v) := by
  have hext : ∀ (lo sz : Nat), lo + 8 ≤ 32 →
      BitVec.extractLsb' lo 8 (BitVec.extractLsb' sz 32 v) =
      BitVec.extractLsb' (sz + lo) 8 v := by
    intro lo sz hle
    ext i hi
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
    simp [show lo + i < 32 by omega, Nat.add_assoc]
  have haddr : ∀ k : Nat, (addr + 4#64) + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (4 + k) := by
    intro k; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold writeU64 writeU32
  have h41 : addr + 4#64 + 1#64 = addr + 5#64 := haddr 1
  have h42 : addr + 4#64 + 2#64 = addr + 6#64 := haddr 2
  have h43 : addr + 4#64 + 3#64 = addr + 7#64 := haddr 3
  rw [h41, h42, h43]
  have e0 := hext 0 0 (by decide)
  have e1 := hext 8 0 (by decide)
  have e2 := hext 16 0 (by decide)
  have e3 := hext 24 0 (by decide)
  have e4 := hext 0 32 (by decide)
  have e5 := hext 8 32 (by decide)
  have e6 := hext 16 32 (by decide)
  have e7 := hext 24 32 (by decide)
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

private theorem readLoadWidth_writeStoreWidth_disjoint (m : Mem)
    {aLoad aStore : BitVec 64} {lw : LoadWidth} {sw : StoreWidth} {v : BitVec 64}
    (hdisj : rangesDisjoint aLoad lw.byteWidth aStore sw.byteWidth) :
    readLoadWidth (writeStoreWidth m aStore sw v) aLoad lw = readLoadWidth m aLoad lw := by
  have hb : ∀ k : Nat, k < lw.byteWidth →
      writeStoreWidth m aStore sw v (aLoad + BitVec.ofNat 64 k) = m (aLoad + BitVec.ofNat 64 k) := by
    intro k hk
    exact writeStoreWidth_outside m (fun j hj => hdisj k j hk hj)
  have hb0 : writeStoreWidth m aStore sw v aLoad = m aLoad := by
    simpa using hb 0 (by cases lw <;> decide)
  cases lw with
  | u8 => simp only [readLoadWidth, readU8Bv, hb0]
  | u16 => simp only [readLoadWidth, readU16, hb0, hb 1 (by decide)]
  | u32 => simp only [readLoadWidth, readU32, hb0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  | u64 =>
    simp only [readLoadWidth]
    rw [← readMem64Le_eq_readU64, ← readMem64Le_eq_readU64]
    exact readMem64Le_congr hb

private theorem readLoadWidth_writeStoreWidth_same (m : Mem) (addr v : BitVec 64)
    (lw : LoadWidth) (sw : StoreWidth) (hw : lw.byteWidth = sw.byteWidth) :
    readLoadWidth (writeStoreWidth m addr sw v) addr lw =
    match lw with
    | .u8  => v &&& 0xFF#64
    | .u16 => v &&& 0xFFFF#64
    | .u32 => v &&& 0xFFFFFFFF#64
    | .u64 => v := by
  have hne : ∀ {i j : Nat}, i < 4 → j < 4 → i ≠ j → addr + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j := by
    intro i j hi hj hneq heq
    have hsub : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by
      have := congrArg (fun x => x - addr) heq
      have hcancel : ∀ b : BitVec 64, (addr + b) - addr = b := fun b => by bv_omega
      simpa [hcancel] using this
    have hn := congrArg BitVec.toNat hsub
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
    exact hneq hn
  cases lw <;> cases sw <;> simp only [LoadWidth.byteWidth, StoreWidth.byteWidth] at hw <;> try contradiction
  · -- u8
    simp only [readLoadWidth, writeStoreWidth, readU8Bv, writeU8Bv, writeU8, beq_self_eq_true, Bool.cond_true]
    ext i hi
    have hm : (0xFF#64 : BitVec 64)[i] = decide (i < 8) := bv64_getElem_mask_pow 8 (by decide) i hi
    simp only [BitVec.getElem_setWidth, BitVec.getElem_and, hm]
    by_cases h8 : i < 8
    · simp [h8, BitVec.getLsbD_eq_getElem hi]
    · simp [h8]
  · -- u16
    have h01 : addr ≠ addr + 1#64 := by simp
    simp only [readLoadWidth, writeStoreWidth, readU16, writeU16, writeU8Bv, writeU8,
      beq_self_eq_true, beq_false_of_ne h01, Bool.cond_true, Bool.cond_false]
    ext i hi
    have hm : (0xFFFF#64 : BitVec 64)[i] = decide (i < 16) := bv64_getElem_mask_pow 16 (by decide) i hi
    simp only [BitVec.getElem_setWidth, BitVec.getElem_and, hm]
    by_cases h16 : i < 16
    · by_cases h8 : i < 8
      · simp [h16, h8, BitVec.getLsbD_eq_getElem hi]
      · simp [h16, h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem hi]
    · simp [h16]
  · -- u32
    have h01 : addr ≠ addr + 1#64 := by simp
    have h02 : addr ≠ addr + 2#64 := by simp
    have h03 : addr ≠ addr + 3#64 := by simp
    have h12 : addr + 1#64 ≠ addr + 2#64 := hne (i := 1) (j := 2) (by decide) (by decide) (by decide)
    have h13 : addr + 1#64 ≠ addr + 3#64 := hne (i := 1) (j := 3) (by decide) (by decide) (by decide)
    have h23 : addr + 2#64 ≠ addr + 3#64 := hne (i := 2) (j := 3) (by decide) (by decide) (by decide)
    simp only [readLoadWidth, writeStoreWidth, readU32, writeU32, writeU8Bv, writeU8,
      beq_self_eq_true, beq_false_of_ne h01, beq_false_of_ne h02, beq_false_of_ne h03,
      beq_false_of_ne h12, beq_false_of_ne h13, beq_false_of_ne h23,
      Bool.cond_true, Bool.cond_false]
    ext i hi
    have hm : (0xFFFFFFFF#64 : BitVec 64)[i] = decide (i < 32) := bv64_getElem_mask_pow 32 (by decide) i hi
    simp only [BitVec.getElem_setWidth, BitVec.getElem_and, hm]
    by_cases h32 : i < 32
    · have hsplit : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
      rcases hsplit with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h32, h, show i < 16 by omega, show i < 24 by omega, BitVec.getLsbD_eq_getElem hi]
      · simp [h32, show ¬ i < 8 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
              h2, show i < 24 by omega, BitVec.getLsbD_eq_getElem hi]
      · simp [h32, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i < 16 by omega,
              show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega, h2, BitVec.getLsbD_eq_getElem hi]
      · simp [h32, show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
              show ¬ i < 16 by omega, show ¬ i < 24 by omega, show i - 24 < 8 by omega,
              show 24 + (i - 24) = i by omega, BitVec.getLsbD_eq_getElem hi]
    · simp [h32]
  · -- u64
    simp only [readLoadWidth, writeStoreWidth]
    rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64]
    exact readMem64Le_writeMem64Le_eq m addr v

/-! ============================================================================
    SECTION 3: General Symbolic Execution Engine (`symExecSW`) Over
               Arbitrary `StoreWorldProg` with `NvmeV2IoLayout` & Write Log
    ============================================================================ -/

/-- Symbolic ABI argument identifier (`arg0 = n`, `arg1 = io`, `arg2 = op`, `arg3 = arg`). -/
inductive SymArg where
  | a0 | a1 | a2 | a3
  deriving DecidableEq, Repr

/-- Symbolic 64-bit value expression (loads reference initial memory `m` directly;
read-after-write resolution occurs via `symReadMem` under `NvmeV2IoLayout`). -/
inductive SymVal where
  | const (v : BitVec 64)
  | arg   (a : SymArg)
  | bin   (op : ScalarBinOp) (lhs rhs : SymVal)
  | load0 (w : LoadWidth) (addr : SymVal)
  | ite   (cond t e : SymVal)
  deriving DecidableEq, Repr

/-- Concrete evaluation of a `SymVal` against initial `(m, n, io, op, arg)`. -/
def evalSymVal (m : Mem) (n io op arg : BitVec 64) : SymVal → BitVec 64
  | .const v => v
  | .arg .a0 => n
  | .arg .a1 => io
  | .arg .a2 => op
  | .arg .a3 => arg
  | .bin bop l r => evalScalarBinOp bop (evalSymVal m n io op arg l) (evalSymVal m n io op arg r)
  | .load0 lw addr => readLoadWidth m (evalSymVal m n io op arg addr) lw
  | .ite c t e =>
    if evalSymVal m n io op arg c != 0#64 then
      evalSymVal m n io op arg t
    else
      evalSymVal m n io op arg e

/-- Symbolic `buf.store` entry recording width, address expression, and written value. -/
structure SymWrite where
  width : StoreWidth
  addr  : SymVal
  val   : SymVal
  deriving DecidableEq, Repr

/-- Evaluate a single `SymWrite` to a `ConcreteWrite`. -/
def evalSymWrite (m : Mem) (n io op arg : BitVec 64) (w : SymWrite) : ConcreteWrite where
  width := w.width
  addr  := evalSymVal m n io op arg w.addr
  val   := evalSymVal m n io op arg w.val

/-- Symbolic memory state: reverse-chronological list of writes on top of initial memory `m`
(so head is the most recent write for O(1) cons; `.reverse` is chronological execution order). -/
abbrev SymMem := List SymWrite

/-- Evaluate a `SymMem` (reverse-chronological) to concrete `Mem` on top of initial `m`. -/
def evalSymMem (m : Mem) (n io op arg : BitVec 64) : SymMem → Mem
  | [] => m
  | w :: ws =>
    writeStoreWidth (evalSymMem m n io op arg ws)
      (evalSymVal m n io op arg w.addr) w.width (evalSymVal m n io op arg w.val)

/-- Symbolic branch condition: `(expr != 0#64) = isTrue`. -/
structure SymCond where
  expr   : SymVal
  isTrue : Bool
  deriving DecidableEq, Repr

def evalSymCond (m : Mem) (n io op arg : BitVec 64) (c : SymCond) : Bool :=
  (evalSymVal m n io op arg c.expr != 0#64) == c.isTrue

def evalSymConds (m : Mem) (n io op arg : BitVec 64) : List SymCond → Bool
  | [] => true
  | c :: cs => evalSymCond m n io op arg c && evalSymConds m n io op arg cs

/-! ### Canonical `NvmeV2IoLayout` Domain Addresses (`CanonAddr`) & Disjointness -/

/-- Canonical NVMe v2 memory address inside `[n, n+4096)` or `[io, io+128)`. -/
inductive CanonAddr where
  | nvmeOff (off : Nat)       -- n + off (off < 4096)
  | ioOff   (off : Nat)       -- io + off (off < 128)
  | sqeOff  (fieldOff : Nat)  -- n + 64 + 64 * (sq_tail &&& 15) + fieldOff (fieldOff < 64)
  | cqeOff  (fieldOff : Nat)  -- n + 1088 + 16 * (cq_head &&& 15) + fieldOff (fieldOff < 16)
  deriving DecidableEq, Repr

/-- Canonical `SymVal` for `sq_tail = readU64 m (n + 8)` and `cq_head = readU64 m (n + 16)`. -/
def symSqTail : SymVal := .load0 .u64 (.bin .add (.arg .a0) (.const 8#64))
def symCqHead : SymVal := .load0 .u64 (.bin .add (.arg .a0) (.const 16#64))

/-- Unique canonical `SymVal` representing each `CanonAddr`. -/
def canonAddrToSymVal : CanonAddr → SymVal
  | .nvmeOff off =>
    if off == 0 then .arg .a0 else .bin .add (.arg .a0) (.const (BitVec.ofNat 64 off))
  | .ioOff off =>
    if off == 0 then .arg .a1 else .bin .add (.arg .a1) (.const (BitVec.ofNat 64 off))
  | .sqeOff d =>
    let sqBase := .bin .add (.bin .add (.arg .a0) (.const 64#64))
      (.bin .mul (.const 64#64) (.bin .band symSqTail (.const 15#64)))
    if d == 0 then sqBase else .bin .add sqBase (.const (BitVec.ofNat 64 d))
  | .cqeOff d =>
    let cqBase := .bin .add (.bin .add (.arg .a0) (.const 1088#64))
      (.bin .mul (.const 16#64) (.bin .band symCqHead (.const 15#64)))
    if d == 0 then cqBase else .bin .add cqBase (.const (BitVec.ofNat 64 d))

/-- Concrete 64-bit address denoted by a `CanonAddr`. -/
def evalCanonAddr (m : Mem) (n io : BitVec 64) : CanonAddr → BitVec 64
  | .nvmeOff off => n + BitVec.ofNat 64 off
  | .ioOff off   => io + BitVec.ofNat 64 off
  | .sqeOff d    => n + 64#64 + 64#64 * (readU64 m (n + 8#64) &&& 15#64) + BitVec.ofNat 64 d
  | .cqeOff d    => n + 1088#64 + 16#64 * (readU64 m (n + 16#64) &&& 15#64) + BitVec.ofNat 64 d

private theorem evalSymVal_canonAddrToSymVal (m : Mem) (n io op arg : BitVec 64) (ca : CanonAddr) :
    evalSymVal m n io op arg (canonAddrToSymVal ca) = evalCanonAddr m n io ca := by
  cases ca with
  | nvmeOff off =>
    unfold canonAddrToSymVal evalCanonAddr
    by_cases h0 : off = 0
    · subst h0; simp [evalSymVal]
    · simp [beq_false_of_ne h0, evalSymVal]
  | ioOff off =>
    unfold canonAddrToSymVal evalCanonAddr
    by_cases h0 : off = 0
    · subst h0; simp [evalSymVal]
    · simp [beq_false_of_ne h0, evalSymVal]
  | sqeOff d =>
    unfold canonAddrToSymVal evalCanonAddr
    by_cases h0 : d = 0
    · subst h0; simp [evalSymVal, symSqTail]
    · simp [beq_false_of_ne h0, evalSymVal, symSqTail]
  | cqeOff d =>
    unfold canonAddrToSymVal evalCanonAddr
    by_cases h0 : d = 0
    · subst h0; simp [evalSymVal, symCqHead]
    · simp [beq_false_of_ne h0, evalSymVal, symCqHead]

/-- Check whether `e` is a known-equivalent expression for `64 * (sq_tail &&& 15)` (SQE offset). -/
def isSqOffExpr (e : SymVal) : Bool :=
  let slot := SymVal.bin .band symSqTail (.const 15#64)
  let slotR := SymVal.bin .band (.const 15#64) symSqTail
  let isSlot (x : SymVal) : Bool := (x == slot) || (x == slotR)
  match e with
  | .bin .mul (.const 64#64) x => isSlot x
  | .bin .mul x (.const 64#64) => isSlot x
  | .bin .shl x (.const 6#64)  => isSlot x
  | .bin .band (.bin .shl x (.const 6#64)) (.const 0x3c0#64) => isSlot x || (x == symSqTail)
  | .bin .band (.const 0x3c0#64) (.bin .shl x (.const 6#64)) => isSlot x || (x == symSqTail)
  | .bin .band (.bin .mul (.const 64#64) x) (.const 0x3c0#64) => isSlot x
  | .bin .band (.bin .mul x (.const 64#64)) (.const 0x3c0#64) => isSlot x
  | .bin .band (.const 0x3c0#64) (.bin .mul (.const 64#64) x) => isSlot x
  | .bin .band (.const 0x3c0#64) (.bin .mul x (.const 64#64)) => isSlot x
  | _ => false

/-- Check whether `e` is a known-equivalent expression for `16 * (cq_head &&& 15)` (CQE offset). -/
def isCqOffExpr (e : SymVal) : Bool :=
  let slot := SymVal.bin .band symCqHead (.const 15#64)
  let slotR := SymVal.bin .band (.const 15#64) symCqHead
  let isSlot (x : SymVal) : Bool := (x == slot) || (x == slotR)
  match e with
  | .bin .mul (.const 16#64) x => isSlot x
  | .bin .mul x (.const 16#64) => isSlot x
  | .bin .shl x (.const 4#64)  => isSlot x
  | .bin .band (.bin .shl x (.const 4#64)) (.const 0xf0#64) => isSlot x || (x == symCqHead)
  | .bin .band (.const 0xf0#64) (.bin .shl x (.const 4#64)) => isSlot x || (x == symCqHead)
  | .bin .band (.bin .mul (.const 16#64) x) (.const 0xf0#64) => isSlot x
  | .bin .band (.bin .mul x (.const 16#64)) (.const 0xf0#64) => isSlot x
  | .bin .band (.const 0xf0#64) (.bin .mul (.const 16#64) x) => isSlot x
  | .bin .band (.const 0xf0#64) (.bin .mul x (.const 16#64)) => isSlot x
  | _ => false

private theorem isSqOffExpr_sound (m : Mem) (n io op arg : BitVec 64) (e : SymVal)
    (h : isSqOffExpr e = true) :
    evalSymVal m n io op arg e = 64#64 * (readU64 m (n + 8#64) &&& 15#64) := by
  have hslot : ∀ x : SymVal,
      ((x == SymVal.bin .band symSqTail (.const 15#64)) ||
       (x == SymVal.bin .band (.const 15#64) symSqTail)) = true →
      evalSymVal m n io op arg x = readU64 m (n + 8#64) &&& 15#64 := by
    intro x hx
    simp only [Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with rfl | rfl
    · simp [evalSymVal, symSqTail]
    · simp [evalSymVal, symSqTail, BitVec.and_comm]
  have hmulMask : (64#64 * (readU64 m (n + 8#64) &&& 15#64)) &&& 0x3c0#64 =
      64#64 * (readU64 m (n + 8#64) &&& 15#64) := by
    conv => lhs; rw [← bv64_sq_off_shl]
    exact bv64_sq_off_shl_mask _
  unfold isSqOffExpr at h
  split at h
  · rw [show evalSymVal m n io op arg _ = 64#64 * evalSymVal m n io op arg _ from rfl, hslot _ h]
  · rw [show evalSymVal m n io op arg _ = evalSymVal m n io op arg _ * 64#64 from rfl, hslot _ h, BitVec.mul_comm]
  · rw [show evalSymVal m n io op arg _ = evalSymVal m n io op arg _ <<< 6 from rfl, hslot _ h]
    exact bv64_sq_off_shl _
  · rcases (Bool.or_eq_true _ _).mp h with hs | heq
    · rw [show evalSymVal m n io op arg _ = (evalSymVal m n io op arg _ <<< 6) &&& 0x3c0#64 from rfl, hslot _ hs]
      exact bv64_sq_off_shl_mask _
    · have hxeq := eq_of_beq heq; subst hxeq
      exact bv64_sq_off_shl_premask _
  · rcases (Bool.or_eq_true _ _).mp h with hs | heq
    · rw [show evalSymVal m n io op arg _ = 0x3c0#64 &&& (evalSymVal m n io op arg _ <<< 6) from rfl,
          BitVec.and_comm, hslot _ hs]
      exact bv64_sq_off_shl_mask _
    · have hxeq := eq_of_beq heq; subst hxeq
      rw [show evalSymVal m n io op arg _ = 0x3c0#64 &&& (readU64 m (n + 8#64) <<< 6) from rfl, BitVec.and_comm]
      exact bv64_sq_off_shl_premask _
  · rw [show evalSymVal m n io op arg _ = (64#64 * evalSymVal m n io op arg _) &&& 0x3c0#64 from rfl, hslot _ h]
    exact hmulMask
  · rw [show evalSymVal m n io op arg _ = (evalSymVal m n io op arg _ * 64#64) &&& 0x3c0#64 from rfl,
        hslot _ h, BitVec.mul_comm]
    exact hmulMask
  · rw [show evalSymVal m n io op arg _ = 0x3c0#64 &&& (64#64 * evalSymVal m n io op arg _) from rfl,
        BitVec.and_comm, hslot _ h]
    exact hmulMask
  · rw [show evalSymVal m n io op arg _ = 0x3c0#64 &&& (evalSymVal m n io op arg _ * 64#64) from rfl,
        BitVec.and_comm, hslot _ h, BitVec.mul_comm]
    exact hmulMask
  · cases h

private theorem isCqOffExpr_sound (m : Mem) (n io op arg : BitVec 64) (e : SymVal)
    (h : isCqOffExpr e = true) :
    evalSymVal m n io op arg e = 16#64 * (readU64 m (n + 16#64) &&& 15#64) := by
  have hslot : ∀ x : SymVal,
      ((x == SymVal.bin .band symCqHead (.const 15#64)) ||
       (x == SymVal.bin .band (.const 15#64) symCqHead)) = true →
      evalSymVal m n io op arg x = readU64 m (n + 16#64) &&& 15#64 := by
    intro x hx
    simp only [Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with rfl | rfl
    · simp [evalSymVal, symCqHead]
    · simp [evalSymVal, symCqHead, BitVec.and_comm]
  have hmulMask : (16#64 * (readU64 m (n + 16#64) &&& 15#64)) &&& 0xf0#64 =
      16#64 * (readU64 m (n + 16#64) &&& 15#64) := by
    conv => lhs; rw [← bv64_cq_off_shl]
    exact bv64_cq_off_shl_mask _
  unfold isCqOffExpr at h
  split at h
  · rw [show evalSymVal m n io op arg _ = 16#64 * evalSymVal m n io op arg _ from rfl, hslot _ h]
  · rw [show evalSymVal m n io op arg _ = evalSymVal m n io op arg _ * 16#64 from rfl, hslot _ h, BitVec.mul_comm]
  · rw [show evalSymVal m n io op arg _ = evalSymVal m n io op arg _ <<< 4 from rfl, hslot _ h]
    exact bv64_cq_off_shl _
  · rcases (Bool.or_eq_true _ _).mp h with hs | heq
    · rw [show evalSymVal m n io op arg _ = (evalSymVal m n io op arg _ <<< 4) &&& 0xf0#64 from rfl, hslot _ hs]
      exact bv64_cq_off_shl_mask _
    · have hxeq := eq_of_beq heq; subst hxeq
      exact bv64_cq_off_shl_premask _
  · rcases (Bool.or_eq_true _ _).mp h with hs | heq
    · rw [show evalSymVal m n io op arg _ = 0xf0#64 &&& (evalSymVal m n io op arg _ <<< 4) from rfl,
          BitVec.and_comm, hslot _ hs]
      exact bv64_cq_off_shl_mask _
    · have hxeq := eq_of_beq heq; subst hxeq
      rw [show evalSymVal m n io op arg _ = 0xf0#64 &&& (readU64 m (n + 16#64) <<< 4) from rfl, BitVec.and_comm]
      exact bv64_cq_off_shl_premask _
  · rw [show evalSymVal m n io op arg _ = (16#64 * evalSymVal m n io op arg _) &&& 0xf0#64 from rfl, hslot _ h]
    exact hmulMask
  · rw [show evalSymVal m n io op arg _ = (evalSymVal m n io op arg _ * 16#64) &&& 0xf0#64 from rfl,
        hslot _ h, BitVec.mul_comm]
    exact hmulMask
  · rw [show evalSymVal m n io op arg _ = 0xf0#64 &&& (16#64 * evalSymVal m n io op arg _) from rfl,
        BitVec.and_comm, hslot _ h]
    exact hmulMask
  · rw [show evalSymVal m n io op arg _ = 0xf0#64 &&& (evalSymVal m n io op arg _ * 16#64) from rfl,
        BitVec.and_comm, hslot _ h, BitVec.mul_comm]
    exact hmulMask
  · cases h

/-- Flatten any nested `+` tree into `(constSum, nonConstTerms)`. -/
def collectAddTerms : SymVal → BitVec 64 × List SymVal
  | .const c => (c, [])
  | .bin .add l r =>
    let (c1, ts1) := collectAddTerms l
    let (c2, ts2) := collectAddTerms r
    (c1 + c2, ts1 ++ ts2)
  | e => (0#64, [e])

private def sumSymVals (m : Mem) (n io op arg : BitVec 64) : List SymVal → BitVec 64
  | [] => 0#64
  | e :: es => evalSymVal m n io op arg e + sumSymVals m n io op arg es

private theorem sumSymVals_append (m : Mem) (n io op arg : BitVec 64) (xs ys : List SymVal) :
    sumSymVals m n io op arg (xs ++ ys) =
    sumSymVals m n io op arg xs + sumSymVals m n io op arg ys := by
  induction xs with
  | nil => simp [sumSymVals]
  | cons x xs ih => simp [sumSymVals, ih, BitVec.add_assoc]

private theorem collectAddTerms_sound (m : Mem) (n io op arg : BitVec 64) (e : SymVal) :
    let (c, ts) := collectAddTerms e
    evalSymVal m n io op arg e = sumSymVals m n io op arg ts + c := by
  induction e with
  | const v => simp [collectAddTerms, sumSymVals, evalSymVal]
  | arg a => simp [collectAddTerms, sumSymVals]
  | load0 w a => simp [collectAddTerms, sumSymVals]
  | ite c t e => simp [collectAddTerms, sumSymVals]
  | bin bop l r ihl ihr =>
    cases bop with
    | add =>
      simp only [collectAddTerms, evalSymVal, evalScalarBinOp]
      dsimp only at ihl ihr
      rw [ihl, ihr, sumSymVals_append]
      bv_omega
    | sub | mul | band | bor | bxor | shl | shr | eq | ne | ult | ule | slt | sle =>
      simp [collectAddTerms, sumSymVals]

/-- Parse ANY additive/permuted symbolic address expression into a canonical `CanonAddr`. -/
def parseCanonAddrTerms (c : BitVec 64) (ts : List SymVal) : Option CanonAddr :=
  let cn := c.toNat
  match ts with
  | [t0] =>
    match t0 with
    | .arg .a0 => if cn < 4096 then some (.nvmeOff cn) else none
    | .arg .a1 => if cn < 128 then some (.ioOff cn) else none
    | _ => none
  | [t0, t1] =>
    let idxOpt : Option SymVal :=
      if t0 == .arg .a0 then some t1
      else if t1 == .arg .a0 then some t0
      else none
    match idxOpt with
    | some idx =>
      if isSqOffExpr idx && 64 ≤ cn && cn < 128 then
        some (.sqeOff (cn - 64))
      else if isCqOffExpr idx && 1088 ≤ cn && cn < 1104 then
        some (.cqeOff (cn - 1088))
      else none
    | none => none
  | _ => none

def parseCanonAddr (e : SymVal) : Option CanonAddr :=
  let (c, ts) := collectAddTerms e
  parseCanonAddrTerms c ts

theorem parseCanonAddr_sound (m : Mem) (n io op arg : BitVec 64) (e : SymVal) (ca : CanonAddr)
    (h : parseCanonAddr e = some ca) :
    evalSymVal m n io op arg e = evalCanonAddr m n io ca := by
  have hcol := collectAddTerms_sound m n io op arg e
  unfold parseCanonAddr at h
  rcases hpair : collectAddTerms e with ⟨c, ts⟩
  rw [hpair] at h hcol
  dsimp only at h hcol
  have hofNat : BitVec.ofNat 64 c.toNat = c := by
    apply BitVec.eq_of_toNat_eq; simp
  unfold parseCanonAddrTerms at h
  dsimp only at h
  match ts with
  | [] => cases h
  | [t0] =>
    cases t0 with
    | arg a =>
      cases a with
      | a0 =>
        by_cases hcn : c.toNat < 4096
        · simp only [hcn, ↓reduceIte, Option.some.injEq] at h; subst h
          simp only [sumSymVals, evalSymVal, BitVec.add_zero] at hcol
          rw [hcol, evalCanonAddr, hofNat]
        · simp only [hcn, ↓reduceIte] at h; cases h
      | a1 =>
        by_cases hcn : c.toNat < 128
        · simp only [hcn, ↓reduceIte, Option.some.injEq] at h; subst h
          simp only [sumSymVals, evalSymVal, BitVec.add_zero] at hcol
          rw [hcol, evalCanonAddr, hofNat]
        · simp only [hcn, ↓reduceIte] at h; cases h
      | a2 | a3 => cases h
    | const _ | bin _ _ _ | load0 _ _ | ite _ _ _ => cases h
  | [t0, t1] =>
    have hreassoc : ∀ x y a b : BitVec 64, (x + y) + (a + b) = x + a + y + b := fun x y a b => by bv_omega
    have htwo : ∀ (idx : SymVal),
        (evalSymVal m n io op arg t0 + evalSymVal m n io op arg t1 = n + evalSymVal m n io op arg idx) →
        (if isSqOffExpr idx && decide (64 ≤ c.toNat) && decide (c.toNat < 128) then some (CanonAddr.sqeOff (c.toNat - 64))
         else if isCqOffExpr idx && decide (1088 ≤ c.toNat) && decide (c.toNat < 1104) then some (CanonAddr.cqeOff (c.toNat - 1088))
         else none) = some ca →
        evalSymVal m n io op arg e = evalCanonAddr m n io ca := by
      intro idx hsum hres
      simp only [sumSymVals, BitVec.add_zero] at hcol
      rw [hsum] at hcol
      by_cases hsq : (isSqOffExpr idx && decide (64 ≤ c.toNat) && decide (c.toNat < 128)) = true
      · simp only [hsq, ↓reduceIte, Option.some.injEq] at hres; subst hres
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsq
        have hidx := isSqOffExpr_sound m n io op arg idx hsq.1.1
        rw [hcol, hidx, evalCanonAddr]
        have hcEq : c = 64#64 + BitVec.ofNat 64 (c.toNat - 64) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        conv => lhs; rw [hcEq]
        exact hreassoc n _ 64#64 _
      · simp only [hsq, Bool.false_eq_true, ↓reduceIte] at hres
        by_cases hcq : (isCqOffExpr idx && decide (1088 ≤ c.toNat) && decide (c.toNat < 1104)) = true
        · simp only [hcq, ↓reduceIte, Option.some.injEq] at hres; subst hres
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcq
          have hidx := isCqOffExpr_sound m n io op arg idx hcq.1.1
          rw [hcol, hidx, evalCanonAddr]
          have hcEq : c = 1088#64 + BitVec.ofNat 64 (c.toNat - 1088) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, show (1088#64 : BitVec 64).toNat = 1088 from rfl,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          conv => lhs; rw [hcEq]
          exact hreassoc n _ 1088#64 _
        · simp only [hcq, Bool.false_eq_true, ↓reduceIte] at hres; cases hres
    by_cases ht0 : (t0 == .arg .a0) = true
    · have ht0Eq : t0 = .arg .a0 := eq_of_beq ht0
      simp only [ht0, ↓reduceIte] at h
      exact htwo t1 (by rw [ht0Eq]; rfl) h
    · by_cases ht1 : (t1 == .arg .a0) = true
      · have ht1Eq : t1 = .arg .a0 := eq_of_beq ht1
        simp only [ht0, ht1, Bool.false_eq_true, ↓reduceIte] at h
        exact htwo t0 (by rw [ht1Eq, BitVec.add_comm]; rfl) h
      · simp only [ht0, ht1, Bool.false_eq_true, ↓reduceIte] at h
        cases h
  | _ :: _ :: _ :: _ => cases h

/-- O(1) decidable span-disjointness checker for two `CanonAddr` intervals under `NvmeV2IoLayout`. -/
def canonSpanDisjoint (a1 : CanonAddr) (w1 : Nat) (a2 : CanonAddr) (w2 : Nat) : Bool :=
  match a1, a2 with
  | .nvmeOff o1, .nvmeOff o2 =>
    (o1 + w1 ≤ 4096) && (o2 + w2 ≤ 4096) && ((o1 + w1 ≤ o2) || (o2 + w2 ≤ o1))
  | .ioOff o1, .ioOff o2 =>
    (o1 + w1 ≤ 128) && (o2 + w2 ≤ 128) && ((o1 + w1 ≤ o2) || (o2 + w2 ≤ o1))
  | .nvmeOff o1, .ioOff o2 =>
    (o1 + w1 ≤ 4096) && (o2 + w2 ≤ 128)
  | .ioOff o1, .nvmeOff o2 =>
    (o1 + w1 ≤ 128) && (o2 + w2 ≤ 4096)
  | .sqeOff d1, .ioOff o2 =>
    (d1 + w1 ≤ 64) && (o2 + w2 ≤ 128)
  | .ioOff o1, .sqeOff d2 =>
    (o1 + w1 ≤ 128) && (d2 + w2 ≤ 64)
  | .cqeOff d1, .ioOff o2 =>
    (d1 + w1 ≤ 16) && (o2 + w2 ≤ 128)
  | .ioOff o1, .cqeOff d2 =>
    (o1 + w1 ≤ 128) && (d2 + w2 ≤ 16)
  | .sqeOff d1, .nvmeOff o2 =>
    (d1 + w1 ≤ 64) && (o2 + w2 ≤ 4096) && ((o2 + w2 ≤ 64) || (1088 ≤ o2))
  | .nvmeOff o1, .sqeOff d2 =>
    (o1 + w1 ≤ 4096) && (d2 + w2 ≤ 64) && ((o1 + w1 ≤ 64) || (1088 ≤ o1))
  | .cqeOff d1, .nvmeOff o2 =>
    (d1 + w1 ≤ 16) && (o2 + w2 ≤ 4096) && ((o2 + w2 ≤ 1088) || (1344 ≤ o2))
  | .nvmeOff o1, .cqeOff d2 =>
    (o1 + w1 ≤ 4096) && (d2 + w2 ≤ 16) && ((o1 + w1 ≤ 1088) || (1344 ≤ o1))
  | .sqeOff d1, .cqeOff d2 =>
    (d1 + w1 ≤ 64) && (d2 + w2 ≤ 16)
  | .cqeOff d1, .sqeOff d2 =>
    (d1 + w1 ≤ 16) && (d2 + w2 ≤ 64)
  | .sqeOff d1, .sqeOff d2 =>
    (d1 + w1 ≤ 64) && (d2 + w2 ≤ 64) && ((d1 + w1 ≤ d2) || (d2 + w2 ≤ d1))
  | .cqeOff d1, .cqeOff d2 =>
    (d1 + w1 ≤ 16) && (d2 + w2 ≤ 16) && ((d1 + w1 ≤ d2) || (d2 + w2 ≤ d1))

private theorem canonAddr_byte_toNat_nvme (n : BitVec 64) (off k : Nat)
    (hn : n.toNat + 4096 ≤ 2 ^ 64) (hlt : off + k < 4096) :
    (n + BitVec.ofNat 64 off + BitVec.ofNat 64 k).toNat = n.toNat + off + k := by
  have h1 : (n + BitVec.ofNat 64 off).toNat = n.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem canonAddr_byte_toNat_io (io : BitVec 64) (off k : Nat)
    (hio : io.toNat + 128 ≤ 2 ^ 64) (hlt : off + k < 128) :
    (io + BitVec.ofNat 64 off + BitVec.ofNat 64 k).toNat = io.toNat + off + k := by
  have h1 : (io + BitVec.ofNat 64 off).toNat = io.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem canonAddr_byte_toNat_sqe (m : Mem) (n : BitVec 64) (d k : Nat)
    (hn : n.toNat + 4096 ≤ 2 ^ 64) (hlt : d + k < 64) :
    (evalCanonAddr m n 0#64 (.sqeOff d) + BitVec.ofNat 64 k).toNat =
    n.toNat + 64 + 64 * (readU64 m (n + 8#64) &&& 15#64).toNat + d + k := by
  have hidx : (readU64 m (n + 8#64) &&& 15#64).toNat ≤ 15 := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have h64 : (n + 64#64).toNat = n.toNat + 64 := by
    rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hmul : (64#64 * (readU64 m (n + 8#64) &&& 15#64)).toNat =
      64 * (readU64 m (n + 8#64) &&& 15#64).toNat := by
    rw [BitVec.toNat_mul, show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hbase : (n + 64#64 + 64#64 * (readU64 m (n + 8#64) &&& 15#64)).toNat =
      n.toNat + 64 + 64 * (readU64 m (n + 8#64) &&& 15#64).toNat := by
    rw [BitVec.toNat_add, h64, hmul, Nat.mod_eq_of_lt (by omega)]
  have hd : (n + 64#64 + 64#64 * (readU64 m (n + 8#64) &&& 15#64) + BitVec.ofNat 64 d).toNat =
      n.toNat + 64 + 64 * (readU64 m (n + 8#64) &&& 15#64).toNat + d := by
    rw [BitVec.toNat_add, hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [evalCanonAddr]
  rw [BitVec.toNat_add, hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem canonAddr_byte_toNat_cqe (m : Mem) (n : BitVec 64) (d k : Nat)
    (hn : n.toNat + 4096 ≤ 2 ^ 64) (hlt : d + k < 16) :
    (evalCanonAddr m n 0#64 (.cqeOff d) + BitVec.ofNat 64 k).toNat =
    n.toNat + 1088 + 16 * (readU64 m (n + 16#64) &&& 15#64).toNat + d + k := by
  have hidx : (readU64 m (n + 16#64) &&& 15#64).toNat ≤ 15 := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have h1088 : (n + 1088#64).toNat = n.toNat + 1088 := by
    rw [BitVec.toNat_add, show (1088#64 : BitVec 64).toNat = 1088 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hmul : (16#64 * (readU64 m (n + 16#64) &&& 15#64)).toNat =
      16 * (readU64 m (n + 16#64) &&& 15#64).toNat := by
    rw [BitVec.toNat_mul, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hbase : (n + 1088#64 + 16#64 * (readU64 m (n + 16#64) &&& 15#64)).toNat =
      n.toNat + 1088 + 16 * (readU64 m (n + 16#64) &&& 15#64).toNat := by
    rw [BitVec.toNat_add, h1088, hmul, Nat.mod_eq_of_lt (by omega)]
  have hd : (n + 1088#64 + 16#64 * (readU64 m (n + 16#64) &&& 15#64) + BitVec.ofNat 64 d).toNat =
      n.toNat + 1088 + 16 * (readU64 m (n + 16#64) &&& 15#64).toNat + d := by
    rw [BitVec.toNat_add, hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [evalCanonAddr]
  rw [BitVec.toNat_add, hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem canonSpanDisjoint_sound (m : Mem) {n io : BitVec 64}
    (hlay : NvmeV2IoLayout n io) {a1 a2 : CanonAddr} {w1 w2 : Nat}
    (h : canonSpanDisjoint a1 w1 a2 w2 = true) :
    rangesDisjoint (evalCanonAddr m n io a1) w1 (evalCanonAddr m n io a2) w2 := by
  obtain ⟨hn, hio, hsep⟩ := hlay
  have hsqIdx : (readU64 m (n + 8#64) &&& 15#64).toNat ≤ 15 := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have hcqIdx : (readU64 m (n + 16#64) &&& 15#64).toNat ≤ 15 := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  intro k1 k2 hk1 hk2 heq
  have hnat := congrArg BitVec.toNat heq
  cases a1 <;> cases a2 <;>
    simp only [canonSpanDisjoint, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  · rw [evalCanonAddr, evalCanonAddr,
        canonAddr_byte_toNat_nvme n _ k1 hn (by omega),
        canonAddr_byte_toNat_nvme n _ k2 hn (by omega)] at hnat
    rcases h.2 with h1 | h2 <;> omega
  · rw [evalCanonAddr, evalCanonAddr,
        canonAddr_byte_toNat_nvme n _ k1 hn (by omega),
        canonAddr_byte_toNat_io io _ k2 hio (by omega)] at hnat
    rcases hsep with hs | hs <;> omega
  · rw [evalCanonAddr,
        canonAddr_byte_toNat_nvme n _ k1 hn (by omega),
        show evalCanonAddr m n io (.sqeOff _) = evalCanonAddr m n 0#64 (.sqeOff _) from rfl,
        canonAddr_byte_toNat_sqe m n _ k2 hn (by omega)] at hnat
    rcases h.2 with h1 | h2 <;> omega
  · rw [evalCanonAddr,
        canonAddr_byte_toNat_nvme n _ k1 hn (by omega),
        show evalCanonAddr m n io (.cqeOff _) = evalCanonAddr m n 0#64 (.cqeOff _) from rfl,
        canonAddr_byte_toNat_cqe m n _ k2 hn (by omega)] at hnat
    rcases h.2 with h1 | h2 <;> omega
  · rw [evalCanonAddr, evalCanonAddr,
        canonAddr_byte_toNat_io io _ k1 hio (by omega),
        canonAddr_byte_toNat_nvme n _ k2 hn (by omega)] at hnat
    rcases hsep with hs | hs <;> omega
  · rw [evalCanonAddr, evalCanonAddr,
        canonAddr_byte_toNat_io io _ k1 hio (by omega),
        canonAddr_byte_toNat_io io _ k2 hio (by omega)] at hnat
    rcases h.2 with h1 | h2 <;> omega
  · rw [evalCanonAddr,
        canonAddr_byte_toNat_io io _ k1 hio (by omega),
        show evalCanonAddr m n io (.sqeOff _) = evalCanonAddr m n 0#64 (.sqeOff _) from rfl,
        canonAddr_byte_toNat_sqe m n _ k2 hn (by omega)] at hnat
    rcases hsep with hs | hs <;> omega
  · rw [evalCanonAddr,
        canonAddr_byte_toNat_io io _ k1 hio (by omega),
        show evalCanonAddr m n io (.cqeOff _) = evalCanonAddr m n 0#64 (.cqeOff _) from rfl,
        canonAddr_byte_toNat_cqe m n _ k2 hn (by omega)] at hnat
    rcases hsep with hs | hs <;> omega
  · rw [show evalCanonAddr m n io (.sqeOff _) = evalCanonAddr m n 0#64 (.sqeOff _) from rfl,
        canonAddr_byte_toNat_sqe m n _ k1 hn (by omega),
        evalCanonAddr,
        canonAddr_byte_toNat_nvme n _ k2 hn (by omega)] at hnat
    rcases h.2 with h1 | h2 <;> omega
  · rw [show evalCanonAddr m n io (.sqeOff _) = evalCanonAddr m n 0#64 (.sqeOff _) from rfl,
        canonAddr_byte_toNat_sqe m n _ k1 hn (by omega),
        evalCanonAddr,
        canonAddr_byte_toNat_io io _ k2 hio (by omega)] at hnat
    rcases hsep with hs | hs <;> omega
  · rw [show evalCanonAddr m n io (.sqeOff _) = evalCanonAddr m n 0#64 (.sqeOff _) from rfl,
        show evalCanonAddr m n io (.sqeOff _) = evalCanonAddr m n 0#64 (.sqeOff _) from rfl,
        canonAddr_byte_toNat_sqe m n _ k1 hn (by omega),
        canonAddr_byte_toNat_sqe m n _ k2 hn (by omega)] at hnat
    rcases h.2 with h1 | h2 <;> omega
  · rw [show evalCanonAddr m n io (.sqeOff _) = evalCanonAddr m n 0#64 (.sqeOff _) from rfl,
        show evalCanonAddr m n io (.cqeOff _) = evalCanonAddr m n 0#64 (.cqeOff _) from rfl,
        canonAddr_byte_toNat_sqe m n _ k1 hn (by omega),
        canonAddr_byte_toNat_cqe m n _ k2 hn (by omega)] at hnat
    omega
  · rw [show evalCanonAddr m n io (.cqeOff _) = evalCanonAddr m n 0#64 (.cqeOff _) from rfl,
        canonAddr_byte_toNat_cqe m n _ k1 hn (by omega),
        evalCanonAddr,
        canonAddr_byte_toNat_nvme n _ k2 hn (by omega)] at hnat
    rcases h.2 with h1 | h2 <;> omega
  · rw [show evalCanonAddr m n io (.cqeOff _) = evalCanonAddr m n 0#64 (.cqeOff _) from rfl,
        canonAddr_byte_toNat_cqe m n _ k1 hn (by omega),
        evalCanonAddr,
        canonAddr_byte_toNat_io io _ k2 hio (by omega)] at hnat
    rcases hsep with hs | hs <;> omega
  · rw [show evalCanonAddr m n io (.cqeOff _) = evalCanonAddr m n 0#64 (.cqeOff _) from rfl,
        show evalCanonAddr m n io (.sqeOff _) = evalCanonAddr m n 0#64 (.sqeOff _) from rfl,
        canonAddr_byte_toNat_cqe m n _ k1 hn (by omega),
        canonAddr_byte_toNat_sqe m n _ k2 hn (by omega)] at hnat
    omega
  · rw [show evalCanonAddr m n io (.cqeOff _) = evalCanonAddr m n 0#64 (.cqeOff _) from rfl,
        show evalCanonAddr m n io (.cqeOff _) = evalCanonAddr m n 0#64 (.cqeOff _) from rfl,
        canonAddr_byte_toNat_cqe m n _ k1 hn (by omega),
        canonAddr_byte_toNat_cqe m n _ k2 hn (by omega)] at hnat
    rcases h.2 with h1 | h2 <;> omega

/-! ### Unconditional Sound `BitVec 64` Algebraic Normalizer (`normBin` / `normVal`) -/

/-- Structural rank for canonicalizing commutative binary operators (strictly preserves semantics;
NEVER re-associates `eq`/`ne`!). -/
def symArgRank : SymArg → Nat
  | .a0 => 0 | .a1 => 1 | .a2 => 2 | .a3 => 3

def scalarBinOpRank : ScalarBinOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .band => 3 | .bor => 4 | .bxor => 5
  | .shl => 6 | .shr => 7 | .eq => 8 | .ne => 9 | .ult => 10 | .ule => 11
  | .slt => 12 | .sle => 13

def loadWidthRank : LoadWidth → Nat
  | .u8 => 0 | .u16 => 1 | .u32 => 2 | .u64 => 3

def symValCmp : SymVal → SymVal → Ordering
  | .const a, .const b => compare a.toNat b.toNat
  | .const _, _ => .lt
  | _, .const _ => .gt
  | .arg a, .arg b => compare (symArgRank a) (symArgRank b)
  | .arg _, _ => .lt
  | _, .arg _ => .gt
  | .load0 w1 a1, .load0 w2 a2 =>
    match compare (loadWidthRank w1) (loadWidthRank w2) with
    | .eq => symValCmp a1 a2
    | o => o
  | .load0 _ _, _ => .lt
  | _, .load0 _ _ => .gt
  | .bin o1 l1 r1, .bin o2 l2 r2 =>
    match compare (scalarBinOpRank o1) (scalarBinOpRank o2) with
    | .eq =>
      match symValCmp l1 l2 with
      | .eq => symValCmp r1 r2
      | o => o
    | o => o
  | .bin _ _ _, _ => .lt
  | _, .bin _ _ _ => .gt
  | .ite c1 t1 e1, .ite c2 t2 e2 =>
    match symValCmp c1 c2 with
    | .eq =>
      match symValCmp t1 t2 with
      | .eq => symValCmp e1 e2
      | o => o
    | o => o

/-- Non-recursive normalizer for `.add` (also used by `.sub x (.const c)`). -/
def mkNormAdd (l r : SymVal) : SymVal :=
  match l, r with
  | .const a, .const b => .const (a + b)
  | .const 0#64, x | x, .const 0#64 => x
  | .bin .add x (.const c1), .const c2 =>
    let c := c1 + c2
    if c == 0#64 then x else .bin .add x (.const c)
  | .const c2, .bin .add x (.const c1) =>
    let c := c1 + c2
    if c == 0#64 then x else .bin .add x (.const c)
  | .const c, x => .bin .add x (.const c)
  | x, .const c => .bin .add x (.const c)
  | x, y => if symValCmp y x == .lt then .bin .add y x else .bin .add x y

/-- Sound single-step algebraic simplifier for `bin op l r` (preserves `evalSymVal` unconditionally!). -/
def mkNormBin (op : ScalarBinOp) (l r : SymVal) : SymVal :=
  match l, r with
  | .const a, .const b => .const (evalScalarBinOp op a b)
  | _, _ =>
    match op with
    | .add => mkNormAdd l r
    | .sub =>
      match l, r with
      | x, .const 0#64 => x
      | x, .const c => mkNormAdd x (.const (-c))
      | x, y => .bin .sub x y
    | .mul =>
      match l, r with
      | .const 0#64, _ | _, .const 0#64 => .const 0#64
      | .const 1#64, x | x, .const 1#64 => x
      | x, y => if symValCmp y x == .lt then .bin .mul y x else .bin .mul x y
    | .band =>
      match l, r with
      | .const 0#64, _ | _, .const 0#64 => .const 0#64
      | .const 0xffffffffffffffff#64, x | x, .const 0xffffffffffffffff#64 => x
      | .bin .band (.const 15#64) x, .const 15#64
      | .bin .band x (.const 15#64), .const 15#64 => .bin .band x (.const 15#64)
      | .bin .add (.bin .band x (.const 15#64)) (.const 1#64), .const 15#64 =>
        .bin .band (.bin .add x (.const 1#64)) (.const 15#64)
      | .const 15#64, .bin .add (.bin .band x (.const 15#64)) (.const 1#64) =>
        .bin .band (.bin .add x (.const 1#64)) (.const 15#64)
      | .load0 .u16 a, .const 0xFFFF#64 | .const 0xFFFF#64, .load0 .u16 a => .load0 .u16 a
      | .bin .shl (.bin .band x (.const 15#64)) (.const 6#64), .const 0x3c0#64
      | .const 0x3c0#64, .bin .shl (.bin .band x (.const 15#64)) (.const 6#64) =>
        .bin .mul (.const 64#64) (.bin .band x (.const 15#64))
      | .bin .shl x (.const 6#64), .const 0x3c0#64
      | .const 0x3c0#64, .bin .shl x (.const 6#64) =>
        .bin .mul (.const 64#64) (.bin .band x (.const 15#64))
      | .bin .shl (.bin .band x (.const 15#64)) (.const 4#64), .const 0xf0#64
      | .const 0xf0#64, .bin .shl (.bin .band x (.const 15#64)) (.const 4#64) =>
        .bin .mul (.const 16#64) (.bin .band x (.const 15#64))
      | .bin .shl x (.const 4#64), .const 0xf0#64
      | .const 0xf0#64, .bin .shl x (.const 4#64) =>
        .bin .mul (.const 16#64) (.bin .band x (.const 15#64))
      | x, y =>
        if x == y then x
        else match x, y with
          | .const c, z => .bin .band z (.const c)
          | z, .const c => .bin .band z (.const c)
          | _, _ => if symValCmp y x == .lt then .bin .band y x else .bin .band x y
    | .bor =>
      match l, r with
      | .const 0#64, x | x, .const 0#64 => x
      | .const 0xffffffffffffffff#64, _ | _, .const 0xffffffffffffffff#64 => .const 0xffffffffffffffff#64
      | x, y =>
        if x == y then x
        else if symValCmp y x == .lt then .bin .bor y x else .bin .bor x y
    | .bxor =>
      match l, r with
      | .const 0#64, x | x, .const 0#64 => x
      | x, y =>
        if x == y then .const 0#64
        else if symValCmp y x == .lt then .bin .bxor y x else .bin .bxor x y
    | .shl =>
      match l, r with
      | x, .const 0#64 => x
      | .bin .band x (.const 15#64), .const 6#64 =>
        .bin .mul (.const 64#64) (.bin .band x (.const 15#64))
      | .bin .band x (.const 15#64), .const 4#64 =>
        .bin .mul (.const 16#64) (.bin .band x (.const 15#64))
      | x, y => .bin .shl x y
    | .shr =>
      match l, r with
      | x, .const 0#64 => x
      | x, y => .bin .shr x y
    | .eq =>
      -- Commutative ONLY (NEVER associative!)
      if l == r then .const 1#64
      else if symValCmp r l == .lt then .bin .eq r l else .bin .eq l r
    | .ne =>
      -- Commutative ONLY (NEVER associative!)
      if l == r then .const 0#64
      else if symValCmp r l == .lt then .bin .ne r l else .bin .ne l r
    | .ult | .ule | .slt | .sle => .bin op l r

private theorem mkNormAdd_sound (m : Mem) (n io op arg : BitVec 64) (l r : SymVal) :
    evalSymVal m n io op arg (mkNormAdd l r) =
    evalSymVal m n io op arg l + evalSymVal m n io op arg r := by
  have hre : ∀ a b c : BitVec 64, c + (a + b) = a + (b + c) := fun a b c => by bv_omega
  unfold mkNormAdd
  split
  · simp [evalSymVal]
  · simp [evalSymVal]
  · simp [evalSymVal]
  · dsimp only
    split
    · rename_i hc
      have hc0 := eq_of_beq hc
      simp only [evalSymVal, evalScalarBinOp]
      rw [BitVec.add_assoc, hc0, BitVec.add_zero]
    · simp only [evalSymVal, evalScalarBinOp, BitVec.add_assoc]
  · dsimp only
    split
    · rename_i hc
      have hc0 := eq_of_beq hc
      simp only [evalSymVal, evalScalarBinOp]
      rw [hre, hc0, BitVec.add_zero]
    · simp only [evalSymVal, evalScalarBinOp]
      exact (hre _ _ _).symm
  · simp only [evalSymVal, evalScalarBinOp]; exact BitVec.add_comm _ _
  · rfl
  · split
    · simp only [evalSymVal, evalScalarBinOp]; exact BitVec.add_comm _ _
    · rfl

private theorem mkNormBin_add_sound (m : Mem) (n io op arg : BitVec 64) (l r : SymVal) :
    evalSymVal m n io op arg (mkNormBin .add l r) =
    evalSymVal m n io op arg l + evalSymVal m n io op arg r := by
  unfold mkNormBin
  split
  · simp [evalSymVal, evalScalarBinOp]
  · exact mkNormAdd_sound m n io op arg l r

private theorem mkNormBin_band_sound (m : Mem) (n io op arg : BitVec 64) (l r : SymVal) :
    evalSymVal m n io op arg (mkNormBin .band l r) =
    evalSymVal m n io op arg l &&& evalSymVal m n io op arg r := by
  unfold mkNormBin
  split
  · simp [evalSymVal, evalScalarBinOp]
  · dsimp only
    split
    · simp [evalSymVal]
    · simp [evalSymVal]
    · simp [evalSymVal, bv64_and_allOnes_left]
    · simp [evalSymVal, bv64_and_allOnes_right]
    · simp only [evalSymVal, evalScalarBinOp]
      rw [BitVec.and_comm 15#64, BitVec.and_assoc, bv64_and_self]
    · simp only [evalSymVal, evalScalarBinOp, BitVec.and_assoc, bv64_and_self]
    · simp only [evalSymVal, evalScalarBinOp]; exact (bv64_ring16_inc _).symm
    · simp only [evalSymVal, evalScalarBinOp]; rw [BitVec.and_comm 15#64]; exact (bv64_ring16_inc _).symm
    · simp only [evalSymVal, readLoadWidth]; exact (bv64_u16_andFFFF _).symm
    · simp only [evalSymVal, readLoadWidth]; rw [BitVec.and_comm]; exact (bv64_u16_andFFFF _).symm
    · simp only [evalSymVal, evalScalarBinOp]
      exact (bv64_sq_off_shl_mask _).symm
    · simp only [evalSymVal, evalScalarBinOp]
      rw [BitVec.and_comm 0x3c0#64]; exact (bv64_sq_off_shl_mask _).symm
    · simp only [evalSymVal, evalScalarBinOp]
      exact (bv64_sq_off_shl_premask _).symm
    · simp only [evalSymVal, evalScalarBinOp]
      rw [BitVec.and_comm 0x3c0#64]; exact (bv64_sq_off_shl_premask _).symm
    · simp only [evalSymVal, evalScalarBinOp]
      exact (bv64_cq_off_shl_mask _).symm
    · simp only [evalSymVal, evalScalarBinOp]
      rw [BitVec.and_comm 0xf0#64]; exact (bv64_cq_off_shl_mask _).symm
    · simp only [evalSymVal, evalScalarBinOp]
      exact (bv64_cq_off_shl_premask _).symm
    · simp only [evalSymVal, evalScalarBinOp]
      rw [BitVec.and_comm 0xf0#64]; exact (bv64_cq_off_shl_premask _).symm
    · by_cases hlr : (l == r) = true
      · have heq : l = r := eq_of_beq hlr
        rw [hlr]; simp only [↓reduceIte, heq, bv64_and_self]
      · simp only [hlr, Bool.false_eq_true, ↓reduceIte]
        split
        · simp only [evalSymVal, evalScalarBinOp]; exact BitVec.and_comm _ _
        · rfl
        · split
          · simp only [evalSymVal, evalScalarBinOp]; exact BitVec.and_comm _ _
          · rfl

theorem mkNormBin_sound (m : Mem) (n io op arg : BitVec 64)
    (bop : ScalarBinOp) (l r : SymVal) :
    evalSymVal m n io op arg (mkNormBin bop l r) =
    evalScalarBinOp bop (evalSymVal m n io op arg l) (evalSymVal m n io op arg r) := by
  have hbeqComm : ∀ a b : BitVec 64, (b == a) = (a == b) := fun a b =>
    Bool.eq_iff_iff.mpr ⟨fun h => beq_iff_eq.mpr (eq_of_beq h).symm, fun h => beq_iff_eq.mpr (eq_of_beq h).symm⟩
  cases bop with
  | add => exact mkNormBin_add_sound m n io op arg l r
  | band => exact mkNormBin_band_sound m n io op arg l r
  | sub =>
    unfold mkNormBin
    split
    · simp [evalSymVal, evalScalarBinOp]
    · dsimp only
      split
      · simp [evalSymVal, evalScalarBinOp]
      · next x c =>
        rw [mkNormAdd_sound]
        simp [evalSymVal, evalScalarBinOp, BitVec.sub_eq_add_neg]
      · rfl
  | mul =>
    unfold mkNormBin
    split
    · simp [evalSymVal, evalScalarBinOp]
    · dsimp only
      split
      · simp [evalSymVal, evalScalarBinOp]
      · simp [evalSymVal, evalScalarBinOp]
      · simp [evalSymVal, evalScalarBinOp]
      · simp [evalSymVal, evalScalarBinOp]
      · split
        · simp only [evalSymVal, evalScalarBinOp]; exact BitVec.mul_comm _ _
        · rfl
  | bor =>
    unfold mkNormBin
    split
    · simp [evalSymVal, evalScalarBinOp]
    · dsimp only
      split
      · simp [evalSymVal, evalScalarBinOp]
      · simp [evalSymVal, evalScalarBinOp]
      · simp [evalSymVal, evalScalarBinOp, bv64_or_allOnes_left]
      · simp [evalSymVal, evalScalarBinOp, bv64_or_allOnes_right]
      · by_cases hlr : (l == r) = true
        · have heq : l = r := eq_of_beq hlr
          rw [hlr]; simp only [↓reduceIte, heq, evalScalarBinOp, bv64_or_self]
        · simp only [hlr, Bool.false_eq_true, ↓reduceIte]
          split
          · simp only [evalSymVal, evalScalarBinOp]; exact BitVec.or_comm _ _
          · rfl
  | bxor =>
    unfold mkNormBin
    split
    · simp [evalSymVal, evalScalarBinOp]
    · dsimp only
      split
      · simp [evalSymVal, evalScalarBinOp]
      · simp [evalSymVal, evalScalarBinOp]
      · by_cases hlr : (l == r) = true
        · have heq : l = r := eq_of_beq hlr
          rw [hlr]; simp only [↓reduceIte, heq, evalSymVal, evalScalarBinOp, bv64_xor_self]
        · simp only [hlr, Bool.false_eq_true, ↓reduceIte]
          split
          · simp only [evalSymVal, evalScalarBinOp]; exact BitVec.xor_comm _ _
          · rfl
  | shl =>
    unfold mkNormBin
    split
    · simp [evalSymVal, evalScalarBinOp]
    · dsimp only
      split
      · simp [evalSymVal, evalScalarBinOp]
      · simp only [evalSymVal, evalScalarBinOp]
        exact (bv64_sq_off_shl _).symm
      · simp only [evalSymVal, evalScalarBinOp]
        exact (bv64_cq_off_shl _).symm
      · rfl
  | shr =>
    unfold mkNormBin
    split
    · simp [evalSymVal, evalScalarBinOp]
    · dsimp only
      split
      · simp [evalSymVal, evalScalarBinOp]
      · rfl
  | eq =>
    unfold mkNormBin
    split
    · simp [evalSymVal, evalScalarBinOp]
    · dsimp only
      by_cases hlr : (l == r) = true
      · have heq : l = r := eq_of_beq hlr
        rw [hlr]; simp only [↓reduceIte, heq, evalSymVal, evalScalarBinOp, beq_self_eq_true]
      · simp only [hlr, Bool.false_eq_true, ↓reduceIte]
        split
        · simp only [evalSymVal, evalScalarBinOp, hbeqComm]
        · rfl
  | ne =>
    unfold mkNormBin
    split
    · simp [evalSymVal, evalScalarBinOp]
    · dsimp only
      by_cases hlr : (l == r) = true
      · have heq : l = r := eq_of_beq hlr
        rw [hlr]; simp only [↓reduceIte, heq, evalSymVal, evalScalarBinOp, bne_self_eq_false, Bool.false_eq_true]
      · simp only [hlr, Bool.false_eq_true, ↓reduceIte]
        split
        · simp only [evalSymVal, evalScalarBinOp, bne, hbeqComm]
        · rfl
  | ult | ule | slt | sle =>
    unfold mkNormBin
    split
    · rfl
    · rfl

/-! ### Fast O(log 1024) Symbolic Slot Environment (`SymSlotTree` / `SymEnv`) -/

inductive SymSlotTree where
  | empty
  | leaf (v : SymVal)
  | node (l r : SymSlotTree)
  deriving DecidableEq, Repr

def slotTreeGet : Nat → SymSlotTree → Nat → SymVal
  | 0, .leaf v, _ => v
  | 0, _, _ => .const 0#64
  | d + 1, .node l r, k =>
    if k % 2 == 0 then slotTreeGet d l (k / 2) else slotTreeGet d r (k / 2)
  | _ + 1, _, _ => .const 0#64

def slotTreeSet : Nat → SymSlotTree → Nat → SymVal → SymSlotTree
  | 0, _, _, v => .leaf v
  | d + 1, .node l r, k, v =>
    if k % 2 == 0 then .node (slotTreeSet d l (k / 2) v) r
    else .node l (slotTreeSet d r (k / 2) v)
  | d + 1, _, k, v =>
    if k % 2 == 0 then .node (slotTreeSet d .empty (k / 2) v) .empty
    else .node .empty (slotTreeSet d .empty (k / 2) v)

private theorem slotTreeGet_empty (d k : Nat) : slotTreeGet d .empty k = .const 0#64 := by
  cases d <;> rfl

private theorem slotTreeGet_set :
    ∀ (d : Nat) (t : SymSlotTree) (k1 k2 : Nat) (v : SymVal),
      k1 < 2 ^ d → k2 < 2 ^ d →
      slotTreeGet d (slotTreeSet d t k1 v) k2 =
        if k2 == k1 then v else slotTreeGet d t k2 := by
  intro d
  induction d with
  | zero =>
    intro t k1 k2 v h1 h2
    have hk1 : k1 = 0 := by omega
    have hk2 : k2 = 0 := by omega
    subst hk1; subst hk2; rfl
  | succ d ih =>
    intro t k1 k2 v h1 h2
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    have hd1 : k1 / 2 < 2 ^ d := by omega
    have hd2 : k2 / 2 < 2 ^ d := by omega
    cases t with
    | node l r =>
      by_cases hm1 : k1 % 2 = 0 <;> by_cases hm2 : k2 % 2 = 0
      · simp only [slotTreeSet, slotTreeGet, hm1, hm2, beq_self_eq_true, ↓reduceIte]
        rw [ih l (k1 / 2) (k2 / 2) v hd1 hd2]
        have hiff : (k2 / 2 == k1 / 2) = (k2 == k1) := by
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
        rw [hiff]
      · have hne : k2 ≠ k1 := by omega
        simp only [slotTreeSet, slotTreeGet, hm1, beq_self_eq_true, beq_false_of_ne hm2,
          beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      · have hne : k2 ≠ k1 := by omega
        simp only [slotTreeSet, slotTreeGet, hm2, beq_self_eq_true, beq_false_of_ne hm1,
          beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      · simp only [slotTreeSet, slotTreeGet, beq_false_of_ne hm1, beq_false_of_ne hm2,
          Bool.false_eq_true, ↓reduceIte]
        rw [ih r (k1 / 2) (k2 / 2) v hd1 hd2]
        have hiff : (k2 / 2 == k1 / 2) = (k2 == k1) := by
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
        rw [hiff]
    | empty | leaf _ =>
      by_cases hm1 : k1 % 2 = 0 <;> by_cases hm2 : k2 % 2 = 0
      · simp only [slotTreeSet, slotTreeGet, hm1, hm2, beq_self_eq_true, ↓reduceIte]
        rw [ih .empty (k1 / 2) (k2 / 2) v hd1 hd2, slotTreeGet_empty]
        have hiff : (k2 / 2 == k1 / 2) = (k2 == k1) := by
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
        rw [hiff]
      · have hne : k2 ≠ k1 := by omega
        simp only [slotTreeSet, slotTreeGet, hm1, beq_self_eq_true, beq_false_of_ne hm2,
          beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, slotTreeGet_empty]
      · have hne : k2 ≠ k1 := by omega
        simp only [slotTreeSet, slotTreeGet, hm2, beq_self_eq_true, beq_false_of_ne hm1,
          beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, slotTreeGet_empty]
      · simp only [slotTreeSet, slotTreeGet, beq_false_of_ne hm1, beq_false_of_ne hm2,
          Bool.false_eq_true, ↓reduceIte]
        rw [ih .empty (k1 / 2) (k2 / 2) v hd1 hd2, slotTreeGet_empty]
        have hiff : (k2 / 2 == k1 / 2) = (k2 == k1) := by
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
        rw [hiff]

/-- Total symbolic slot map: O(10) binary trie for slots `< 1024`, assoc-list fallback for `≥ 1024`. -/
structure SymEnv where
  tree  : SymSlotTree
  extra : List (Nat × SymVal)
  deriving DecidableEq, Repr

def symEnvLookupExtra (k : Nat) : List (Nat × SymVal) → SymVal
  | [] => .const 0#64
  | (s, v) :: rest => if k == s then v else symEnvLookupExtra k rest

def symEnvGet (env : SymEnv) (k : Nat) : SymVal :=
  if k < 1024 then slotTreeGet 10 env.tree k else symEnvLookupExtra k env.extra

def symEnvSet (env : SymEnv) (k : Nat) (v : SymVal) : SymEnv :=
  if k < 1024 then { env with tree := slotTreeSet 10 env.tree k v }
  else { env with extra := (k, v) :: env.extra }

def initSymEnv : SymEnv :=
  let e0 : SymEnv := { tree := .empty, extra := [] }
  let e1 := symEnvSet e0 0 (.arg .a0)
  let e2 := symEnvSet e1 1 (.arg .a1)
  let e3 := symEnvSet e2 2 (.arg .a2)
  symEnvSet e3 3 (.arg .a3)

private theorem symEnvGet_set (env : SymEnv) (k1 k2 : Nat) (v : SymVal) :
    symEnvGet (symEnvSet env k1 v) k2 = if k2 == k1 then v else symEnvGet env k2 := by
  unfold symEnvGet symEnvSet
  by_cases h1 : k1 < 1024 <;> by_cases h2 : k2 < 1024
  · simp only [h1, h2, ↓reduceIte]
    exact slotTreeGet_set 10 env.tree k1 k2 v (by omega) (by omega)
  · have hne : k2 ≠ k1 := by omega
    simp only [h1, h2, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]
  · have hne : k2 ≠ k1 := by omega
    simp only [h1, h2, ↓reduceIte, beq_false_of_ne hne, Bool.false_eq_true]
  · simp only [h1, h2, ↓reduceIte, symEnvLookupExtra]

private theorem evalSymEnv_init (m : Mem) (n io op arg : BitVec 64) (k : Nat) :
    evalSymVal m n io op arg (symEnvGet initSymEnv k) = initSlotEnv n io op arg k := by
  unfold initSymEnv
  rw [symEnvGet_set, symEnvGet_set, symEnvGet_set, symEnvGet_set]
  match k with
  | 0 | 1 | 2 | 3 => rfl
  | k + 4 =>
    have h0 : (k + 4 == 0) = false := beq_false_of_ne (by omega)
    have h1 : (k + 4 == 1) = false := beq_false_of_ne (by omega)
    have h2 : (k + 4 == 2) = false := beq_false_of_ne (by omega)
    have h3 : (k + 4 == 3) = false := beq_false_of_ne (by omega)
    simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, initSlotEnv]
    unfold symEnvGet
    split
    · rw [slotTreeGet_empty]; rfl
    · rfl

/-! ### Read-After-Write Symbolic Memory Resolution (`symReadMem`) -/

def maskSymValForLoad (lw : LoadWidth) (v : SymVal) : SymVal :=
  match lw with
  | .u8  => mkNormBin .band v (.const 0xFF#64)
  | .u16 => mkNormBin .band v (.const 0xFFFF#64)
  | .u32 => mkNormBin .band v (.const 0xFFFFFFFF#64)
  | .u64 => v

def symReadMemAux (lw : LoadWidth) (loadCA : CanonAddr) : List SymWrite → Option SymVal
  | [] => some (.load0 lw (canonAddrToSymVal loadCA))
  | w :: ws =>
    match parseCanonAddr w.addr with
    | none => none
    | some wCA =>
      if wCA == loadCA && lw.byteWidth == w.width.byteWidth then
        some (maskSymValForLoad lw w.val)
      else if canonSpanDisjoint loadCA lw.byteWidth wCA w.width.byteWidth then
        symReadMemAux lw loadCA ws
      else
        none

def symReadMem (revWrites : SymMem) (lw : LoadWidth) (addrExpr : SymVal) : Option SymVal :=
  match parseCanonAddr addrExpr with
  | some loadCA => symReadMemAux lw loadCA revWrites
  | none =>
    match revWrites with
    | [] => some (.load0 lw addrExpr)
    | _ :: _ => none

private theorem symReadMemAux_sound (m : Mem) {n io op arg : BitVec 64}
    (hlay : NvmeV2IoLayout n io) (lw : LoadWidth) (loadCA : CanonAddr) :
    ∀ (ws : SymMem) (res : SymVal),
      symReadMemAux lw loadCA ws = some res →
      evalSymVal m n io op arg res =
      readLoadWidth (evalSymMem m n io op arg ws) (evalCanonAddr m n io loadCA) lw := by
  intro ws
  induction ws with
  | nil =>
    intro res h
    simp only [symReadMemAux, Option.some.injEq] at h
    subst h
    simp only [evalSymVal, evalSymMem, evalSymVal_canonAddrToSymVal]
  | cons w ws ih =>
    intro res h
    simp only [symReadMemAux] at h
    cases hp : parseCanonAddr w.addr with
    | none => rw [hp] at h; cases h
    | some wCA =>
      rw [hp] at h
      have hwAddr := parseCanonAddr_sound m n io op arg w.addr wCA hp
      by_cases hsame : (wCA == loadCA && lw.byteWidth == w.width.byteWidth) = true
      · simp only [hsame, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hsame
        rcases hsame with ⟨rfl, hwEq⟩
        simp only [evalSymMem, hwAddr]
        rw [readLoadWidth_writeStoreWidth_same _ _ _ lw w.width hwEq]
        cases lw <;> simp only [maskSymValForLoad, mkNormBin_sound, evalSymVal, evalScalarBinOp]
      · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hdisj : canonSpanDisjoint loadCA lw.byteWidth wCA w.width.byteWidth = true
        · simp only [hdisj, ↓reduceIte] at h
          have hrd := canonSpanDisjoint_sound m hlay hdisj
          simp only [evalSymMem, hwAddr]
          rw [readLoadWidth_writeStoreWidth_disjoint _ hrd]
          exact ih res h
        · simp only [hdisj, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem symReadMem_sound (m : Mem) {n io op arg : BitVec 64}
    (hlay : NvmeV2IoLayout n io) (ws : SymMem) (lw : LoadWidth)
    (addrExpr res : SymVal) (h : symReadMem ws lw addrExpr = some res) :
    evalSymVal m n io op arg res =
    readLoadWidth (evalSymMem m n io op arg ws) (evalSymVal m n io op arg addrExpr) lw := by
  unfold symReadMem at h
  cases hp : parseCanonAddr addrExpr with
  | some loadCA =>
    rw [hp] at h
    rw [parseCanonAddr_sound m n io op arg addrExpr loadCA hp]
    exact symReadMemAux_sound m hlay lw loadCA ws res h
  | none =>
    rw [hp] at h
    cases ws with
    | nil =>
      simp only [Option.some.injEq] at h; subst h; rfl
    | cons _ _ => cases h

/-! ### Symbolic State, Path, Pure Flag-If Merge, and `symExecSW` -/

/-- Symbolic execution state along a single feasible/candidate path. -/
structure SymState where
  env       : SymEnv
  revWrites : SymMem
  conds     : List SymCond
  deriving DecidableEq, Repr

/-- Completed symbolic path produced by `symExecSW`, exposing BOTH `mem` (symbolic memory)
and `writes` (chronological executed write log — empty iff ZERO `buf.store` executed!). -/
structure SymPath where
  conds  : List SymCond
  ret    : SymVal
  mem    : SymMem
  writes : List SymWrite
  deriving DecidableEq, Repr

def initSymState : SymState where
  env       := initSymEnv
  revWrites := []
  conds     := []

/-- Match a pure, store-free, branch-free single-slot update statement (for merging flat-flag `if`s
into `SymVal.ite` without exponential path explosion). -/
def pureSingleSlotUpdate (env : SymEnv) : StoreWorldStmt → Option (Option (Nat × SymVal))
  | .nop => some none
  | .setConst dst imm => some (some (dst, .const imm))
  | .copy dst src => some (some (dst, symEnvGet env src))
  | _ => none

def isConst01 : SymVal → Bool
  | .const 0#64 | .const 1#64 => true
  | _ => false

/-- Merge pure single-slot boolean-flag `ifNz cond t e` into a single `SymVal.ite` update when
at least one arm produces constant `0#64` or `1#64` (keeps flat-flag validation to O(1) paths!). -/
def tryMergeFlagIf (env : SymEnv) (condVal : SymVal) (t e : StoreWorldStmt) : Option SymEnv :=
  match pureSingleSlotUpdate env t, pureSingleSlotUpdate env e with
  | some none, some none => some env
  | some (some (d, vt)), some none =>
    let ve := symEnvGet env d
    if isConst01 vt || isConst01 ve then some (symEnvSet env d (.ite condVal vt ve)) else none
  | some none, some (some (d, ve)) =>
    let vt := symEnvGet env d
    if isConst01 vt || isConst01 ve then some (symEnvSet env d (.ite condVal vt ve)) else none
  | some (some (d1, vt)), some (some (d2, ve)) =>
    if d1 == d2 && (isConst01 vt || isConst01 ve) then
      some (symEnvSet env d1 (.ite condVal vt ve))
    else none
  | _, _ => none

private theorem pureSingleSlotUpdate_sound (m : Mem) (n io op arg : BitVec 64)
    (env : SymEnv) (cEnv : SlotEnv) (w : World) (s : StoreWorldStmt) (res : Option (Nat × SymVal))
    (henv : ∀ k, evalSymVal m n io op arg (symEnvGet env k) = cEnv k)
    (h : pureSingleSlotUpdate env s = some res) :
    let r := evalStoreWorldStmtWithLog [] s cEnv w
    r.2.1 = w ∧ r.2.2 = [] ∧
    match res with
    | none => r.1 = cEnv
    | some (d, v) => r.1 = updateSlot cEnv d (evalSymVal m n io op arg v) := by
  cases s with
  | nop =>
    simp only [pureSingleSlotUpdate, Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl⟩
  | setConst dst imm =>
    simp only [pureSingleSlotUpdate, Option.some.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl⟩
  | copy dst src =>
    simp only [pureSingleSlotUpdate, Option.some.injEq] at h; subst h
    refine ⟨rfl, rfl, ?_⟩
    simp only [evalStoreWorldStmtWithLog, henv]
  | binOp _ _ _ _ | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _
  | call _ _ _ _ | callSW _ _ _ _ | ifNz _ _ _ | forLoop _ _ _ | pair _ _ =>
    simp only [pureSingleSlotUpdate] at h; cases h

private theorem tryMergeFlagIf_sound (m : Mem) (n io op arg : BitVec 64)
    (env env' : SymEnv) (cEnv : SlotEnv) (w : World) (condSlot : Nat) (t e : StoreWorldStmt)
    (henv : ∀ k, evalSymVal m n io op arg (symEnvGet env k) = cEnv k)
    (hmerge : tryMergeFlagIf env (symEnvGet env condSlot) t e = some env') :
    let r := evalStoreWorldStmtWithLog [] (.ifNz condSlot t e) cEnv w
    r.2.1 = w ∧ r.2.2 = [] ∧
    (∀ k, evalSymVal m n io op arg (symEnvGet env' k) = r.1 k) := by
  unfold tryMergeFlagIf at hmerge
  cases ht : pureSingleSlotUpdate env t with
  | none => rw [ht] at hmerge; simp at hmerge
  | some rt =>
    cases he : pureSingleSlotUpdate env e with
    | none => rw [ht, he] at hmerge; simp at hmerge
    | some re =>
      rw [ht, he] at hmerge
      have hst := pureSingleSlotUpdate_sound m n io op arg env cEnv w t rt henv ht
      have hse := pureSingleSlotUpdate_sound m n io op arg env cEnv w e re henv he
      dsimp only at hst hse ⊢
      simp only [evalStoreWorldStmtWithLog]
      by_cases hc : (cEnv condSlot != 0#64) = true
      · have hcs : (evalSymVal m n io op arg (symEnvGet env condSlot) != 0#64) = true := by
          rw [henv]; exact hc
        simp only [hc, ↓reduceIte]
        refine ⟨hst.1, hst.2.1, fun k => ?_⟩
        cases rt with
        | none =>
          cases re with
          | none =>
            simp only [Option.some.injEq] at hmerge; subst hmerge
            rw [hst.2.2, henv]
          | some pe =>
            rcases pe with ⟨d, ve⟩
            dsimp only at hmerge
            split at hmerge
            · injection hmerge with hmerge; subst hmerge
              rw [symEnvGet_set, hst.2.2]
              by_cases hk : k = d
              · subst hk; simp only [beq_self_eq_true, ↓reduceIte, evalSymVal, henv, hc]
              · simp [beq_false_of_ne hk, henv]
            · cases hmerge
        | some pt =>
          rcases pt with ⟨d1, vt⟩
          cases re with
          | none =>
            dsimp only at hmerge
            split at hmerge
            · injection hmerge with hmerge; subst hmerge
              rw [symEnvGet_set, hst.2.2]
              by_cases hk : k = d1
              · subst hk; simp [evalSymVal, hcs, updateSlot]
              · simp [beq_false_of_ne hk, updateSlot, henv]
            · cases hmerge
          | some pe =>
            rcases pe with ⟨d2, ve⟩
            dsimp only at hmerge
            split at hmerge
            · injection hmerge with hmerge; subst hmerge
              rw [symEnvGet_set, hst.2.2]
              by_cases hk : k = d1
              · subst hk; simp [evalSymVal, hcs, updateSlot]
              · simp [beq_false_of_ne hk, updateSlot, henv]
            · cases hmerge
      · have hcf : (cEnv condSlot != 0#64) = false := Bool.eq_false_iff.mpr hc
        have hcs : (evalSymVal m n io op arg (symEnvGet env condSlot) != 0#64) = false := by
          rw [henv]; exact hcf
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hse.1, hse.2.1, fun k => ?_⟩
        cases rt with
        | none =>
          cases re with
          | none =>
            simp only [Option.some.injEq] at hmerge; subst hmerge
            rw [hse.2.2, henv]
          | some pe =>
            rcases pe with ⟨d, ve⟩
            dsimp only at hmerge
            split at hmerge
            · injection hmerge with hmerge; subst hmerge
              rw [symEnvGet_set, hse.2.2]
              by_cases hk : k = d
              · subst hk; simp [evalSymVal, hcs, updateSlot]
              · simp [beq_false_of_ne hk, updateSlot, henv]
            · cases hmerge
        | some pt =>
          rcases pt with ⟨d1, vt⟩
          cases re with
          | none =>
            dsimp only at hmerge
            split at hmerge
            · injection hmerge with hmerge; subst hmerge
              rw [symEnvGet_set, hse.2.2]
              by_cases hk : k = d1
              · subst hk; simp only [beq_self_eq_true, ↓reduceIte, evalSymVal, henv, hcf, Bool.false_eq_true]
              · simp [beq_false_of_ne hk, henv]
            · cases hmerge
          | some pe =>
            rcases pe with ⟨d2, ve⟩
            dsimp only at hmerge
            split at hmerge
            · rename_i hcondM
              simp only [Bool.and_eq_true, beq_iff_eq] at hcondM
              rcases hcondM with ⟨rfl, _⟩
              injection hmerge with hmerge; subst hmerge
              rw [symEnvGet_set, hse.2.2]
              by_cases hk : k = d1
              · subst hk; simp [evalSymVal, hcs, updateSlot]
              · simp [beq_false_of_ne hk, updateSlot, henv]
            · cases hmerge

/-- Maximum symbolic paths allowed during `symExecSW` (fail closed returning `none` if exceeded). -/
def symExecMaxPaths : Nat := 256

/-- Structurally recursive list-bind helper for `symExecStmt` (keeping `symExecStmt` 100%
structurally recursive so kernel `rfl` reduction executes cleanly without `WellFounded.fix`). -/
def symExecBind (f : SymState → Option (List SymState)) : List SymState → Option (List SymState)
  | [] => some []
  | s :: rest =>
    match f s, symExecBind f rest with
    | some r1, some r2 =>
      let comb := r1 ++ r2
      if comb.length ≤ symExecMaxPaths then some comb else none
    | _, _ => none

/-- Execute a `StoreWorldStmt` symbolically over a single `SymState`, returning `Option (List SymState)`.
Fails closed (`none`) on unsupported ops (`loadBE`, `storeBE`, `call`, `callSW`, `forLoop`),
ambiguous read-after-write overlap, or exceeding `symExecMaxPaths`. -/
def symExecStmt : StoreWorldStmt → SymState → Option (List SymState)
  | .nop, st => some [st]
  | .setConst dst imm, st =>
    some [{ st with env := symEnvSet st.env dst (.const imm) }]
  | .copy dst src, st =>
    some [{ st with env := symEnvSet st.env dst (symEnvGet st.env src) }]
  | .binOp bop dst lhs rhs, st =>
    let v := mkNormBin bop (symEnvGet st.env lhs) (symEnvGet st.env rhs)
    some [{ st with env := symEnvSet st.env dst v }]
  | .load _ lw dst base idx, st =>
    let addr := mkNormBin .add (symEnvGet st.env base) (symEnvGet st.env idx)
    match symReadMem st.revWrites lw addr with
    | some v => some [{ st with env := symEnvSet st.env dst v }]
    | none => none
  | .store _ sw base idx val, st =>
    let addr := mkNormBin .add (symEnvGet st.env base) (symEnvGet st.env idx)
    let v := symEnvGet st.env val
    let w : SymWrite := { width := sw, addr := addr, val := v }
    some [{ st with revWrites := w :: st.revWrites }]
  | .ifNz cond t e, st =>
    let cVal := symEnvGet st.env cond
    match cVal with
    | .const v =>
      if v != 0#64 then symExecStmt t st else symExecStmt e st
    | _ =>
      match tryMergeFlagIf st.env cVal t e with
      | some env' => some [{ st with env := env' }]
      | none =>
        match symExecStmt t { st with conds := { expr := cVal, isTrue := true } :: st.conds },
              symExecStmt e { st with conds := { expr := cVal, isTrue := false } :: st.conds } with
        | some ts, some es =>
          let all := ts ++ es
          if all.length ≤ symExecMaxPaths then some all else none
        | _, _ => none
  | .pair s1 s2, st =>
    match symExecStmt s1 st with
    | none => none
    | some sts1 => symExecBind (symExecStmt s2) sts1
  | .loadBE _ _ _ _ _, _ => none
  | .storeBE _ _ _ _ _, _ => none
  | .call _ _ _ _, _ => none
  | .callSW _ _ _ _, _ => none
  | .forLoop _ _ _, _ => none

/-- General symbolic executor `symExecSW (prog : StoreWorldProg) (initState : SymState)` producing
exhaustive symbolic paths with exact `ret`, `mem`, and chronological `writes` log. -/
def symExecSW (prog : StoreWorldProg) (initState : SymState := initSymState) : Option (List SymPath) :=
  match symExecStmt prog.body initState with
  | none => none
  | some sts =>
    some (sts.map fun st =>
      { conds  := st.conds.reverse,
        ret    := symEnvGet st.env prog.retSlot,
        mem    := st.revWrites,
        writes := st.revWrites.reverse })

/-- Semantic satisfaction invariant linking a concrete execution state `(cEnv, cWorld, cLog)` to a
symbolic state `st : SymState` under `(m, n, io, op, arg)`. -/
def SymStateMatches (m : Mem) (n io op arg : BitVec 64)
    (st : SymState) (cEnv : SlotEnv) (cMem : Mem) (cLog : List ConcreteWrite) : Prop :=
  evalSymConds m n io op arg st.conds = true ∧
  (∀ k : Nat, evalSymVal m n io op arg (symEnvGet st.env k) = cEnv k) ∧
  evalSymMem m n io op arg st.revWrites = cMem ∧
  st.revWrites.reverse.map (evalSymWrite m n io op arg) = cLog

private theorem evalSymConds_reverse (m : Mem) (n io op arg : BitVec 64) (cs : List SymCond) :
    evalSymConds m n io op arg cs.reverse = evalSymConds m n io op arg cs := by
  have happ : ∀ xs ys : List SymCond,
      evalSymConds m n io op arg (xs ++ ys) =
      (evalSymConds m n io op arg xs && evalSymConds m n io op arg ys) := by
    intro xs ys
    induction xs with
    | nil => simp [evalSymConds]
    | cons x xs ih => simp [evalSymConds, ih, Bool.and_assoc]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.reverse_cons, happ, evalSymConds, ih, Bool.and_comm]
    cases evalSymCond m n io op arg c <;> cases evalSymConds m n io op arg cs <;> rfl

private theorem symExecStmt_pair_go_sound (m : Mem) {n io op arg : BitVec 64}
    (s2 : StoreWorldStmt)
    (ih2 : ∀ (st : SymState) (cEnv : SlotEnv) (cMem : Mem) (cLog : List ConcreteWrite) (outs : List SymState),
      SymStateMatches m n io op arg st cEnv cMem cLog →
      symExecStmt s2 st = some outs →
      let r := evalStoreWorldStmtWithLog [] s2 cEnv { mem := cMem }
      ∃ st' ∈ outs, SymStateMatches m n io op arg st' r.1 r.2.1.mem (cLog ++ r.2.2))
    (cEnv : SlotEnv) (cMem : Mem) (cLog : List ConcreteWrite) :
    ∀ (sts1 outs : List SymState),
      (∃ st1 ∈ sts1, SymStateMatches m n io op arg st1 cEnv cMem cLog) →
      symExecBind (symExecStmt s2) sts1 = some outs →
      let r := evalStoreWorldStmtWithLog [] s2 cEnv { mem := cMem }
      ∃ st' ∈ outs, SymStateMatches m n io op arg st' r.1 r.2.1.mem (cLog ++ r.2.2) := by
  intro sts1
  induction sts1 with
  | nil => intro _ ⟨_, hm, _⟩ _; cases hm
  | cons s rest ih =>
    intro outs ⟨st1, hmem, hmat⟩ hgo
    simp only [symExecBind] at hgo
    cases h1 : symExecStmt s2 s with
    | none => rw [h1] at hgo; cases hgo
    | some r1 =>
      cases h2 : symExecBind (symExecStmt s2) rest with
      | none => rw [h1, h2] at hgo; cases hgo
      | some r2 =>
        rw [h1, h2] at hgo
        dsimp only at hgo
        split at hgo
        · injection hgo with hgo; subst hgo
          rcases List.mem_cons.mp hmem with rfl | hrest
          · obtain ⟨st', hst', hmat'⟩ := ih2 st1 cEnv cMem cLog r1 hmat h1
            exact ⟨st', List.mem_append_left r2 hst', hmat'⟩
          · obtain ⟨st', hst', hmat'⟩ := ih r2 ⟨st1, hrest, hmat⟩ h2
            exact ⟨st', List.mem_append_right r1 hst', hmat'⟩
        · cases hgo

private theorem symExecStmt_sound (m : Mem) {n io op arg : BitVec 64}
    (hlay : NvmeV2IoLayout n io) :
    ∀ (stmt : StoreWorldStmt) (st : SymState) (cEnv : SlotEnv) (cMem : Mem) (cLog : List ConcreteWrite)
      (outs : List SymState),
      SymStateMatches m n io op arg st cEnv cMem cLog →
      symExecStmt stmt st = some outs →
      let r := evalStoreWorldStmtWithLog [] stmt cEnv { mem := cMem }
      ∃ st' ∈ outs, SymStateMatches m n io op arg st' r.1 r.2.1.mem (cLog ++ r.2.2) := by
  intro stmt
  induction stmt with
  | nop =>
    intro st cEnv cMem cLog outs hmat h
    simp only [symExecStmt, Option.some.injEq] at h; subst h
    refine ⟨st, List.mem_singleton_self _, ?_⟩
    simpa [evalStoreWorldStmtWithLog, SymStateMatches] using hmat
  | setConst dst imm =>
    intro st cEnv cMem cLog outs ⟨hc, henv, hmem, hlog⟩ h
    simp only [symExecStmt, Option.some.injEq] at h; subst h
    refine ⟨{ st with env := symEnvSet st.env dst (.const imm) }, List.mem_singleton_self _,
      hc, ?_, hmem, by simpa [evalStoreWorldStmtWithLog] using hlog⟩
    intro k
    rw [symEnvGet_set]
    simp only [evalStoreWorldStmtWithLog, updateSlot]
    by_cases hk : k = dst
    · subst hk; simp [evalSymVal]
    · simp [beq_false_of_ne hk, henv]
  | copy dst src =>
    intro st cEnv cMem cLog outs ⟨hc, henv, hmem, hlog⟩ h
    simp only [symExecStmt, Option.some.injEq] at h; subst h
    refine ⟨{ st with env := symEnvSet st.env dst (symEnvGet st.env src) }, List.mem_singleton_self _,
      hc, ?_, hmem, by simpa [evalStoreWorldStmtWithLog] using hlog⟩
    intro k
    rw [symEnvGet_set]
    simp only [evalStoreWorldStmtWithLog, updateSlot]
    by_cases hk : k = dst
    · subst hk; simp [henv]
    · simp [beq_false_of_ne hk, henv]
  | binOp bop dst lhs rhs =>
    intro st cEnv cMem cLog outs ⟨hc, henv, hmem, hlog⟩ h
    simp only [symExecStmt, Option.some.injEq] at h; subst h
    refine ⟨_, List.mem_singleton_self _, hc, ?_, hmem, by simpa [evalStoreWorldStmtWithLog] using hlog⟩
    intro k
    rw [symEnvGet_set]
    simp only [evalStoreWorldStmtWithLog, updateSlot]
    by_cases hk : k = dst
    · subst hk; simp [mkNormBin_sound, henv]
    · simp [beq_false_of_ne hk, henv]
  | load rc lw dst base idx =>
    intro st cEnv cMem cLog outs ⟨hc, henv, hmem, hlog⟩ h
    simp only [symExecStmt] at h
    cases hr : symReadMem st.revWrites lw (mkNormBin .add (symEnvGet st.env base) (symEnvGet st.env idx)) with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; simp only [Option.some.injEq] at h; subst h
      have hv := symReadMem_sound m (op := op) (arg := arg) hlay st.revWrites lw _ v hr
      rw [hmem, mkNormBin_sound, evalScalarBinOp, henv, henv] at hv
      refine ⟨_, List.mem_singleton_self _, hc, ?_, hmem, by simpa [evalStoreWorldStmtWithLog] using hlog⟩
      intro k
      rw [symEnvGet_set]
      simp only [evalStoreWorldStmtWithLog, updateSlot]
      by_cases hk : k = dst
      · subst hk; simp [hv]
      · simp [beq_false_of_ne hk, henv]
  | store rc sw base idx val =>
    intro st cEnv cMem cLog outs ⟨hc, henv, hmem, hlog⟩ h
    simp only [symExecStmt, Option.some.injEq] at h; subst h
    let addrE := mkNormBin .add (symEnvGet st.env base) (symEnvGet st.env idx)
    let valE := symEnvGet st.env val
    let w : SymWrite := { width := sw, addr := addrE, val := valE }
    have haddr : evalSymVal m n io op arg addrE = cEnv base + cEnv idx := by
      simp [addrE, mkNormBin_sound, henv]
    refine ⟨{ st with revWrites := w :: st.revWrites }, List.mem_singleton_self _,
      hc, henv, ?_, ?_⟩
    · simp only [evalSymMem, w, hmem, haddr, valE, henv, evalStoreWorldStmtWithLog]
    · simp only [List.reverse_cons, List.map_append, List.map_singleton, hlog,
        evalStoreWorldStmtWithLog, evalSymWrite, w, haddr, valE, henv]
  | ifNz cond t e iht ihe =>
    intro st cEnv cMem cLog outs hmat h
    rcases hmat with ⟨hc, henv, hmem, hlog⟩
    simp only [symExecStmt] at h
    split at h
    · rename_i v hcVal
      have hce : cEnv cond = v := by rw [← henv cond, hcVal]; rfl
      simp only [evalStoreWorldStmtWithLog, hce]
      by_cases hv : (v != 0#64) = true
      · simp only [hv, ↓reduceIte] at h ⊢
        exact iht st cEnv cMem cLog outs ⟨hc, henv, hmem, hlog⟩ h
      · have hvf : (v != 0#64) = false := Bool.eq_false_iff.mpr hv
        simp only [hvf, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ihe st cEnv cMem cLog outs ⟨hc, henv, hmem, hlog⟩ h
    · cases hm : tryMergeFlagIf st.env (symEnvGet st.env cond) t e with
      | some env' =>
        rw [hm] at h
        simp only [Option.some.injEq] at h; subst h
        have hms := tryMergeFlagIf_sound m n io op arg st.env env' cEnv { mem := cMem } cond t e henv hm
        dsimp only at hms
        refine ⟨{ st with env := env' }, List.mem_singleton_self _, hc, hms.2.2, ?_, ?_⟩
        · rw [hms.1]; exact hmem
        · rw [hms.2.1, List.append_nil]; exact hlog
      | none =>
        rw [hm] at h
        dsimp only at h
        cases ht : symExecStmt t { st with conds := { expr := symEnvGet st.env cond, isTrue := true } :: st.conds } with
        | none => rw [ht] at h; cases h
        | some ts =>
          cases he : symExecStmt e { st with conds := { expr := symEnvGet st.env cond, isTrue := false } :: st.conds } with
          | none => rw [ht, he] at h; cases h
          | some es =>
            rw [ht, he] at h
            dsimp only at h
            split at h
            · injection h with h; subst h
              simp only [evalStoreWorldStmtWithLog]
              by_cases hcond : (cEnv cond != 0#64) = true
              · simp only [hcond, ↓reduceIte]
                have hcT : evalSymConds m n io op arg
                    ({ expr := symEnvGet st.env cond, isTrue := true } :: st.conds) = true := by
                  simp [evalSymConds, evalSymCond, henv, hcond, hc]
                obtain ⟨st', hst', hmat'⟩ :=
                  iht { st with conds := { expr := symEnvGet st.env cond, isTrue := true } :: st.conds }
                    cEnv cMem cLog ts ⟨hcT, henv, hmem, hlog⟩ ht
                exact ⟨st', List.mem_append_left es hst', hmat'⟩
              · have hcondF : (cEnv cond != 0#64) = false := Bool.eq_false_iff.mpr hcond
                simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
                have hcF : evalSymConds m n io op arg
                    ({ expr := symEnvGet st.env cond, isTrue := false } :: st.conds) = true := by
                  simp [evalSymConds, evalSymCond, henv, hcondF, hc]
                obtain ⟨st', hst', hmat'⟩ :=
                  ihe { st with conds := { expr := symEnvGet st.env cond, isTrue := false } :: st.conds }
                    cEnv cMem cLog es ⟨hcF, henv, hmem, hlog⟩ he
                exact ⟨st', List.mem_append_right ts hst', hmat'⟩
            · cases h
  | pair s1 s2 ih1 ih2 =>
    intro st cEnv cMem cLog outs hmat h
    simp only [symExecStmt] at h
    cases h1 : symExecStmt s1 st with
    | none => rw [h1] at h; cases h
    | some sts1 =>
      rw [h1] at h
      have hr1 := ih1 st cEnv cMem cLog sts1 hmat h1
      dsimp only at hr1
      simp only [evalStoreWorldStmtWithLog]
      cases he1 : evalStoreWorldStmtWithLog [] s1 cEnv { mem := cMem } with
      | mk env1 wl1 =>
        rcases wl1 with ⟨w1, log1⟩
        rw [he1] at hr1
        dsimp only at hr1
        have hr2 := symExecStmt_pair_go_sound m s2 ih2 env1 w1.mem (cLog ++ log1) sts1 outs hr1 h
        dsimp only at hr2
        cases he2 : evalStoreWorldStmtWithLog [] s2 env1 w1 with
        | mk env2 wl2 =>
          rcases wl2 with ⟨w2, log2⟩
          rw [he2] at hr2
          dsimp only at hr2 ⊢
          rcases hr2 with ⟨st', hst', hmat'⟩
          rw [List.append_assoc] at hmat'
          exact ⟨st', hst', hmat'⟩
  | loadBE _ _ _ _ _ | storeBE _ _ _ _ _ | call _ _ _ _ | callSW _ _ _ _ | forLoop _ _ _ =>
    intro _ _ _ _ _ _ h; simp [symExecStmt] at h

/-- **Soundness & Path-Coverage Theorem for `symExecSW` (`symExecSW_sound`)**:
For ANY `candProg : StoreWorldProg` and ANY concrete `(n, io, op, arg, m)` satisfying
`NvmeV2IoLayout n io`, if `symExecSW candProg initSymState = some paths`, then there exists
`p ∈ paths` whose path condition holds AND:
1. `evalStoreWorldProg candProg [] n io op arg m = (evalSymVal p.ret, evalSymMem p.mem)`
   (exact return value + byte-addressed memory & frame preservation), AND
2. `(evalStoreWorldProgWithLog candProg [] n io op arg m).2.2 = p.writes.map (evalSymWrite ...)`
   (exact chronological executed write-footprint log — so `p.writes = []` proves ZERO `buf.store`
   statements executed!). -/
theorem symExecSW_sound (candProg : StoreWorldProg) (paths : List SymPath)
    (hsym : symExecSW candProg initSymState = some paths)
    (n io op arg : BitVec 64) (m : Mem)
    (hlay : NvmeV2IoLayout n io) :
    ∃ p ∈ paths,
      evalSymConds m n io op arg p.conds = true ∧
      evalStoreWorldProg candProg [] n io op arg m =
        (evalSymVal m n io op arg p.ret, evalSymMem m n io op arg p.mem) ∧
      (evalStoreWorldProgWithLog candProg [] n io op arg m).2.2 =
        p.writes.map (evalSymWrite m n io op arg) := by
  unfold symExecSW at hsym
  cases hst : symExecStmt candProg.body initSymState with
  | none => rw [hst] at hsym; cases hsym
  | some sts =>
    rw [hst] at hsym; simp only [Option.some.injEq] at hsym; subst hsym
    have hinit : SymStateMatches m n io op arg initSymState (initSlotEnv n io op arg) m [] :=
      ⟨rfl, evalSymEnv_init m n io op arg, rfl, rfl⟩
    obtain ⟨st', hst', hc', henv', hmem', hlog'⟩ :=
      symExecStmt_sound m hlay candProg.body initSymState (initSlotEnv n io op arg) m [] sts hinit hst
    refine ⟨{ conds := st'.conds.reverse, ret := symEnvGet st'.env candProg.retSlot,
              mem := st'.revWrites, writes := st'.revWrites.reverse },
      List.mem_map_of_mem hst', ?_, ?_, ?_⟩
    · rw [evalSymConds_reverse]; exact hc'
    · have herase := evalStoreWorldProgWithLog_erases candProg [] n io op arg m
      dsimp only [evalStoreWorldProgWithLog] at herase
      rw [← herase]
      dsimp only
      rw [henv', hmem']
    · dsimp only [evalStoreWorldProgWithLog]
      simpa using hlog'.symm

/-! ============================================================================
    SECTION 4: Precondition-Guarded Reflective NVMe v2 Contract Checker
               (`checkNvmeV2QueueContract`) & Soundness Theorem
               (`checkNvmeV2QueueContract_sound`)
    ============================================================================ -/

/-- Canonical symbolic expressions for the 15 NVMe v2 input fields. -/
def symOp        : SymVal := .arg .a2
def symQsize     : SymVal := .load0 .u64 (canonAddrToSymVal (.nvmeOff 0))
def symCqPhase   : SymVal := .load0 .u64 (canonAddrToSymVal (.nvmeOff 24))
def symMaxLba    : SymVal := .load0 .u64 (canonAddrToSymVal (.nvmeOff 32))
def symSubmitted : SymVal := .load0 .u64 (canonAddrToSymVal (.nvmeOff 40))
def symCompleted : SymVal := .load0 .u64 (canonAddrToSymVal (.nvmeOff 48))
def symOpcode    : SymVal := .load0 .u64 (canonAddrToSymVal (.ioOff 32))
def symNsid      : SymVal := .load0 .u64 (canonAddrToSymVal (.ioOff 40))
def symSlba      : SymVal := .load0 .u64 (canonAddrToSymVal (.ioOff 48))
def symNlb       : SymVal := .load0 .u64 (canonAddrToSymVal (.ioOff 56))
def symPrp1      : SymVal := .load0 .u64 (canonAddrToSymVal (.ioOff 64))
def symCCid      : SymVal := .load0 .u16 (canonAddrToSymVal (.cqeOff 12))
def symCStat     : SymVal := .load0 .u16 (canonAddrToSymVal (.cqeOff 14))

/-- Domain atomic predicates for the frozen NVMe v2 behavioral contract. -/
inductive NvmeAtom where
  | qsize16
  | opEq1
  | opEq2
  | opcodeEq0
  | opcodeEq1
  | opcodeEq2
  | opcodeLe2
  | nsidEq1
  | prpAligned
  | nlbGe1
  | nlbLe8
  | slbaLeMax
  | nlbLeRem
  | endNoOvf
  | endLeMax
  | hasSpace
  | phaseMatch
  | sfZero
  | cqWrap
  | sqWrap
  | cqPhaseIs0
  deriving DecidableEq, Repr

/-- Executable semantic meaning of each `NvmeAtom`. -/
def evalAtom (m : Mem) (n io op : BitVec 64) : NvmeAtom → Bool
  | .qsize16    => readU64 m n == 16#64
  | .opEq1      => op == 1#64
  | .opEq2      => op == 2#64
  | .opcodeEq0  => readU64 m (io + 32#64) == 0#64
  | .opcodeEq1  => readU64 m (io + 32#64) == 1#64
  | .opcodeEq2  => readU64 m (io + 32#64) == 2#64
  | .opcodeLe2  => BitVec.ule (readU64 m (io + 32#64)) 2#64
  | .nsidEq1    => readU64 m (io + 40#64) == 1#64
  | .prpAligned => (readU64 m (io + 64#64) &&& 4095#64) == 0#64
  | .nlbGe1     => BitVec.ule 1#64 (readU64 m (io + 56#64))
  | .nlbLe8     => BitVec.ule (readU64 m (io + 56#64)) 8#64
  | .slbaLeMax  => BitVec.ule (readU64 m (io + 48#64)) (readU64 m (n + 32#64))
  | .nlbLeRem   => BitVec.ule (readU64 m (io + 56#64)) (readU64 m (n + 32#64) - readU64 m (io + 48#64))
  | .endNoOvf   => BitVec.ule (readU64 m (io + 48#64)) (readU64 m (io + 48#64) + readU64 m (io + 56#64))
  | .endLeMax   => BitVec.ule (readU64 m (io + 48#64) + readU64 m (io + 56#64)) (readU64 m (n + 32#64))
  | .hasSpace   => BitVec.ult (readU64 m (n + 40#64) - readU64 m (n + 48#64)) 16#64
  | .phaseMatch => nvmeV2PhaseMatchesB m n
  | .sfZero     => nvmeV2SfZeroB m n
  | .cqWrap     => ((readU64 m (n + 16#64) + 1#64) &&& 15#64) == 0#64
  | .sqWrap     => ((readU64 m (n + 8#64) + 1#64) &&& 15#64) == 0#64
  | .cqPhaseIs0 => readU64 m (n + 24#64) == 0#64

/-- Negation Normal Form propositional formula over `NvmeAtom`. -/
inductive NNFProp where
  | tt
  | ff
  | lit (a : NvmeAtom) (pol : Bool)
  | and (p q : NNFProp)
  | or  (p q : NNFProp)
  deriving DecidableEq, Repr

def evalNNF (m : Mem) (n io op : BitVec 64) : NNFProp → Bool
  | .tt        => true
  | .ff        => false
  | .lit a pol => evalAtom m n io op a == pol
  | .and p q   => evalNNF m n io op p && evalNNF m n io op q
  | .or  p q   => evalNNF m n io op p || evalNNF m n io op q

/-- Partial truth assignment over `NvmeAtom`. -/
abbrev AtomAssign := List (NvmeAtom × Bool)

def assignLookup (a : NvmeAtom) : AtomAssign → Option Bool
  | [] => none
  | (k, v) :: rest => if k == a then some v else assignLookup a rest

def AssignSat (m : Mem) (n io op : BitVec 64) (assign : AtomAssign) : Prop :=
  ∀ p ∈ assign, evalAtom m n io op p.1 = p.2

private theorem assignLookup_sound {m : Mem} {n io op : BitVec 64} {assign : AtomAssign}
    (hsat : AssignSat m n io op assign) {a : NvmeAtom} {b : Bool}
    (hl : assignLookup a assign = some b) :
    evalAtom m n io op a = b := by
  induction assign with
  | nil => cases hl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [assignLookup] at hl
    by_cases hk : (k == a) = true
    · have hkEq : k = a := eq_of_beq hk
      simp only [hk, ↓reduceIte, Option.some.injEq] at hl; subst hl; subst hkEq
      exact hsat (k, v) (List.mem_cons_self ..)
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hl
      exact ih (fun p hp => hsat p (List.mem_cons_of_mem _ hp)) hl

/-- Add a single literal `(a, pol)` without propagation (`none` on direct contradiction). -/
def assignPut (assign : AtomAssign) (a : NvmeAtom) (pol : Bool) : Option AtomAssign :=
  match assignLookup a assign with
  | some v => if v == pol then some assign else none
  | none   => some ((a, pol) :: assign)

private theorem assignPut_sound {m : Mem} {n io op : BitVec 64} {assign : AtomAssign}
    (hsat : AssignSat m n io op assign) {a : NvmeAtom} {pol : Bool}
    (ha : evalAtom m n io op a = pol) :
    ∃ assign', assignPut assign a pol = some assign' ∧ AssignSat m n io op assign' := by
  unfold assignPut
  cases hl : assignLookup a assign with
  | none =>
    refine ⟨(a, pol) :: assign, rfl, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact ha
    · exact hsat p hrest
  | some v =>
    have hv := assignLookup_sound hsat hl
    have heq : v = pol := hv.symm.trans ha
    subst heq
    exact ⟨assign, by simp, hsat⟩

/-- Assert `(a, pol)` plus sound NVMe theory propagation (`op` mutex, `opcode` 0/1/2/le2,
and `slba`/`nlb`/`end` equivalence). Returns `none` iff contradictory. -/
def assumeAtom (assign : AtomAssign) (a : NvmeAtom) (pol : Bool) : Option AtomAssign := do
  let s ← assignPut assign a pol
  match a, pol with
  | .opEq1, true => assignPut s .opEq2 false
  | .opEq2, true => assignPut s .opEq1 false
  | .opcodeEq0, true =>
    let s ← assignPut s .opcodeEq1 false
    let s ← assignPut s .opcodeEq2 false
    assignPut s .opcodeLe2 true
  | .opcodeEq1, true =>
    let s ← assignPut s .opcodeEq0 false
    let s ← assignPut s .opcodeEq2 false
    assignPut s .opcodeLe2 true
  | .opcodeEq2, true =>
    let s ← assignPut s .opcodeEq0 false
    let s ← assignPut s .opcodeEq1 false
    assignPut s .opcodeLe2 true
  | .opcodeLe2, false =>
    let s ← assignPut s .opcodeEq0 false
    let s ← assignPut s .opcodeEq1 false
    assignPut s .opcodeEq2 false
  | .opcodeEq0, false | .opcodeEq1, false | .opcodeEq2, false =>
    if assignLookup .opcodeEq0 s == some false &&
       assignLookup .opcodeEq1 s == some false &&
       assignLookup .opcodeEq2 s == some false then
      assignPut s .opcodeLe2 false
    else
      some s
  | .slbaLeMax, true | .nlbLeRem, true =>
    if assignLookup .slbaLeMax s == some true && assignLookup .nlbLeRem s == some true then
      let s ← assignPut s .endNoOvf true
      assignPut s .endLeMax true
    else some s
  | .endNoOvf, true | .endLeMax, true =>
    if assignLookup .endNoOvf s == some true && assignLookup .endLeMax s == some true then
      let s ← assignPut s .slbaLeMax true
      assignPut s .nlbLeRem true
    else some s
  | .slbaLeMax, false | .nlbLeRem, false =>
    if assignLookup .endNoOvf s == some true then assignPut s .endLeMax false
    else if assignLookup .endLeMax s == some true then assignPut s .endNoOvf false
    else some s
  | .endNoOvf, false | .endLeMax, false =>
    if assignLookup .slbaLeMax s == some true then assignPut s .nlbLeRem false
    else if assignLookup .nlbLeRem s == some true then assignPut s .slbaLeMax false
    else some s
  | _, _ => some s

private theorem evalAtom_op_mutex (m : Mem) (n io op : BitVec 64)
    (h1 : evalAtom m n io op .opEq1 = true) : evalAtom m n io op .opEq2 = false := by
  simp only [evalAtom, beq_iff_eq] at h1; subst h1; rfl

private theorem evalAtom_op_mutex2 (m : Mem) (n io op : BitVec 64)
    (h2 : evalAtom m n io op .opEq2 = true) : evalAtom m n io op .opEq1 = false := by
  simp only [evalAtom, beq_iff_eq] at h2; subst h2; rfl

private theorem evalAtom_opcode_iff (m : Mem) (n io op : BitVec 64) :
    evalAtom m n io op .opcodeLe2 =
      (evalAtom m n io op .opcodeEq0 || evalAtom m n io op .opcodeEq1 || evalAtom m n io op .opcodeEq2) :=
  bv64_ule2_iff_eq012 (readU64 m (io + 32#64))

private theorem evalAtom_slba_end_iff (m : Mem) (n io op : BitVec 64) :
    (evalAtom m n io op .endNoOvf && evalAtom m n io op .endLeMax) =
    (evalAtom m n io op .slbaLeMax && evalAtom m n io op .nlbLeRem) :=
  bv64_slba_end_equiv (readU64 m (io + 48#64)) (readU64 m (io + 56#64)) (readU64 m (n + 32#64))

private theorem assumeAtom_sound {m : Mem} {n io op : BitVec 64} {assign : AtomAssign}
    (hsat : AssignSat m n io op assign) {a : NvmeAtom} {pol : Bool}
    (ha : evalAtom m n io op a = pol) :
    ∃ assign', assumeAtom assign a pol = some assign' ∧ AssignSat m n io op assign' := by
  obtain ⟨s, hs, hsatS⟩ := assignPut_sound hsat ha
  unfold assumeAtom
  simp only [Bind.bind, Option.bind, hs]
  cases a <;> cases pol
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact assignPut_sound hsatS (evalAtom_op_mutex m n io op ha)
  · exact ⟨s, rfl, hsatS⟩
  · exact assignPut_sound hsatS (evalAtom_op_mutex2 m n io op ha)
  · -- opcodeEq0 = false
    by_cases hall : (assignLookup .opcodeEq0 s == some false &&
        assignLookup .opcodeEq1 s == some false &&
        assignLookup .opcodeEq2 s == some false) = true
    · simp only [hall, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hall
      have h0 := assignLookup_sound hsatS hall.1.1
      have h1 := assignLookup_sound hsatS hall.1.2
      have h2 := assignLookup_sound hsatS hall.2
      have hle : evalAtom m n io op .opcodeLe2 = false := by
        rw [evalAtom_opcode_iff, h0, h1, h2]; rfl
      exact assignPut_sound hsatS hle
    · simp only [hall, Bool.false_eq_true, ↓reduceIte]; exact ⟨s, rfl, hsatS⟩
  · -- opcodeEq0 = true
    have h0eq : readU64 m (io + 32#64) = 0#64 := eq_of_beq ha
    have h1f : evalAtom m n io op .opcodeEq1 = false := by simp only [evalAtom]; rw [h0eq]; rfl
    have h2f : evalAtom m n io op .opcodeEq2 = false := by simp only [evalAtom]; rw [h0eq]; rfl
    have hle : evalAtom m n io op .opcodeLe2 = true := by rw [evalAtom_opcode_iff, ha]; rfl
    obtain ⟨s1, hs1, hsat1⟩ := assignPut_sound hsatS h1f
    obtain ⟨s2, hs2, hsat2⟩ := assignPut_sound hsat1 h2f
    obtain ⟨s3, hs3, hsat3⟩ := assignPut_sound hsat2 hle
    simp only [hs1, hs2, hs3]; exact ⟨s3, rfl, hsat3⟩
  · -- opcodeEq1 = false
    by_cases hall : (assignLookup .opcodeEq0 s == some false &&
        assignLookup .opcodeEq1 s == some false &&
        assignLookup .opcodeEq2 s == some false) = true
    · simp only [hall, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hall
      have h0 := assignLookup_sound hsatS hall.1.1
      have h1 := assignLookup_sound hsatS hall.1.2
      have h2 := assignLookup_sound hsatS hall.2
      have hle : evalAtom m n io op .opcodeLe2 = false := by
        rw [evalAtom_opcode_iff, h0, h1, h2]; rfl
      exact assignPut_sound hsatS hle
    · simp only [hall, Bool.false_eq_true, ↓reduceIte]; exact ⟨s, rfl, hsatS⟩
  · -- opcodeEq1 = true
    have h1eq : readU64 m (io + 32#64) = 1#64 := eq_of_beq ha
    have h0f : evalAtom m n io op .opcodeEq0 = false := by simp only [evalAtom]; rw [h1eq]; rfl
    have h2f : evalAtom m n io op .opcodeEq2 = false := by simp only [evalAtom]; rw [h1eq]; rfl
    have hle : evalAtom m n io op .opcodeLe2 = true := by rw [evalAtom_opcode_iff, ha]; simp
    obtain ⟨s1, hs1, hsat1⟩ := assignPut_sound hsatS h0f
    obtain ⟨s2, hs2, hsat2⟩ := assignPut_sound hsat1 h2f
    obtain ⟨s3, hs3, hsat3⟩ := assignPut_sound hsat2 hle
    simp only [hs1, hs2, hs3]; exact ⟨s3, rfl, hsat3⟩
  · -- opcodeEq2 = false
    by_cases hall : (assignLookup .opcodeEq0 s == some false &&
        assignLookup .opcodeEq1 s == some false &&
        assignLookup .opcodeEq2 s == some false) = true
    · simp only [hall, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hall
      have h0 := assignLookup_sound hsatS hall.1.1
      have h1 := assignLookup_sound hsatS hall.1.2
      have h2 := assignLookup_sound hsatS hall.2
      have hle : evalAtom m n io op .opcodeLe2 = false := by
        rw [evalAtom_opcode_iff, h0, h1, h2]; rfl
      exact assignPut_sound hsatS hle
    · simp only [hall, Bool.false_eq_true, ↓reduceIte]; exact ⟨s, rfl, hsatS⟩
  · -- opcodeEq2 = true
    have h2eq : readU64 m (io + 32#64) = 2#64 := eq_of_beq ha
    have h0f : evalAtom m n io op .opcodeEq0 = false := by simp only [evalAtom]; rw [h2eq]; rfl
    have h1f : evalAtom m n io op .opcodeEq1 = false := by simp only [evalAtom]; rw [h2eq]; rfl
    have hle : evalAtom m n io op .opcodeLe2 = true := by rw [evalAtom_opcode_iff, ha]; simp
    obtain ⟨s1, hs1, hsat1⟩ := assignPut_sound hsatS h0f
    obtain ⟨s2, hs2, hsat2⟩ := assignPut_sound hsat1 h1f
    obtain ⟨s3, hs3, hsat3⟩ := assignPut_sound hsat2 hle
    simp only [hs1, hs2, hs3]; exact ⟨s3, rfl, hsat3⟩
  · -- opcodeLe2 = false
    have hor := evalAtom_opcode_iff m n io op
    rw [ha] at hor
    have h0f : evalAtom m n io op .opcodeEq0 = false := by
      cases h : evalAtom m n io op .opcodeEq0 <;> simp [h] at hor ⊢
    have h1f : evalAtom m n io op .opcodeEq1 = false := by
      cases h : evalAtom m n io op .opcodeEq1 <;> simp [h, h0f] at hor ⊢
    have h2f : evalAtom m n io op .opcodeEq2 = false := by
      cases h : evalAtom m n io op .opcodeEq2 <;> simp [h, h0f, h1f] at hor ⊢
    obtain ⟨s1, hs1, hsat1⟩ := assignPut_sound hsatS h0f
    obtain ⟨s2, hs2, hsat2⟩ := assignPut_sound hsat1 h1f
    obtain ⟨s3, hs3, hsat3⟩ := assignPut_sound hsat2 h2f
    simp only [hs1, hs2, hs3]; exact ⟨s3, rfl, hsat3⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · -- slbaLeMax = false
    have hiff := evalAtom_slba_end_iff m n io op
    rw [ha, Bool.false_and] at hiff
    by_cases h1 : (assignLookup .endNoOvf s == some true) = true
    · simp only [h1, ↓reduceIte]
      have he1 := assignLookup_sound hsatS (eq_of_beq h1)
      rw [he1, Bool.true_and] at hiff
      exact assignPut_sound hsatS hiff
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (assignLookup .endLeMax s == some true) = true
      · simp only [h2, ↓reduceIte]
        have he2 := assignLookup_sound hsatS (eq_of_beq h2)
        rw [he2, Bool.and_true] at hiff
        exact assignPut_sound hsatS hiff
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact ⟨s, rfl, hsatS⟩
  · -- slbaLeMax = true
    by_cases hboth : (assignLookup .slbaLeMax s == some true && assignLookup .nlbLeRem s == some true) = true
    · simp only [hboth, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hboth
      have h1 := assignLookup_sound hsatS hboth.1
      have h2 := assignLookup_sound hsatS hboth.2
      have hiff := evalAtom_slba_end_iff m n io op
      rw [h1, h2] at hiff
      have ⟨he1, he2⟩ := Bool.and_eq_true _ _ |>.mp hiff
      obtain ⟨s1, hs1, hsat1⟩ := assignPut_sound hsatS he1
      obtain ⟨s2, hs2, hsat2⟩ := assignPut_sound hsat1 he2
      simp only [hs1, hs2]; exact ⟨s2, rfl, hsat2⟩
    · simp only [hboth, Bool.false_eq_true, ↓reduceIte]; exact ⟨s, rfl, hsatS⟩
  · -- nlbLeRem = false
    have hiff := evalAtom_slba_end_iff m n io op
    rw [ha, Bool.and_false] at hiff
    by_cases h1 : (assignLookup .endNoOvf s == some true) = true
    · simp only [h1, ↓reduceIte]
      have he1 := assignLookup_sound hsatS (eq_of_beq h1)
      rw [he1, Bool.true_and] at hiff
      exact assignPut_sound hsatS hiff
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (assignLookup .endLeMax s == some true) = true
      · simp only [h2, ↓reduceIte]
        have he2 := assignLookup_sound hsatS (eq_of_beq h2)
        rw [he2, Bool.and_true] at hiff
        exact assignPut_sound hsatS hiff
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact ⟨s, rfl, hsatS⟩
  · -- nlbLeRem = true
    by_cases hboth : (assignLookup .slbaLeMax s == some true && assignLookup .nlbLeRem s == some true) = true
    · simp only [hboth, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hboth
      have h1 := assignLookup_sound hsatS hboth.1
      have h2 := assignLookup_sound hsatS hboth.2
      have hiff := evalAtom_slba_end_iff m n io op
      rw [h1, h2] at hiff
      have ⟨he1, he2⟩ := Bool.and_eq_true _ _ |>.mp hiff
      obtain ⟨s1, hs1, hsat1⟩ := assignPut_sound hsatS he1
      obtain ⟨s2, hs2, hsat2⟩ := assignPut_sound hsat1 he2
      simp only [hs1, hs2]; exact ⟨s2, rfl, hsat2⟩
    · simp only [hboth, Bool.false_eq_true, ↓reduceIte]; exact ⟨s, rfl, hsatS⟩
  · -- endNoOvf = false
    have hiff := evalAtom_slba_end_iff m n io op
    rw [ha, Bool.false_and] at hiff
    by_cases h1 : (assignLookup .slbaLeMax s == some true) = true
    · simp only [h1, ↓reduceIte]
      have he1 := assignLookup_sound hsatS (eq_of_beq h1)
      rw [he1, Bool.true_and] at hiff
      exact assignPut_sound hsatS hiff.symm
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (assignLookup .nlbLeRem s == some true) = true
      · simp only [h2, ↓reduceIte]
        have he2 := assignLookup_sound hsatS (eq_of_beq h2)
        rw [he2, Bool.and_true] at hiff
        exact assignPut_sound hsatS hiff.symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact ⟨s, rfl, hsatS⟩
  · -- endNoOvf = true
    by_cases hboth : (assignLookup .endNoOvf s == some true && assignLookup .endLeMax s == some true) = true
    · simp only [hboth, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hboth
      have h1 := assignLookup_sound hsatS hboth.1
      have h2 := assignLookup_sound hsatS hboth.2
      have hiff := evalAtom_slba_end_iff m n io op
      rw [h1, h2] at hiff
      have ⟨he1, he2⟩ := Bool.and_eq_true _ _ |>.mp hiff.symm
      obtain ⟨s1, hs1, hsat1⟩ := assignPut_sound hsatS he1
      obtain ⟨s2, hs2, hsat2⟩ := assignPut_sound hsat1 he2
      simp only [hs1, hs2]; exact ⟨s2, rfl, hsat2⟩
    · simp only [hboth, Bool.false_eq_true, ↓reduceIte]; exact ⟨s, rfl, hsatS⟩
  · -- endLeMax = false
    have hiff := evalAtom_slba_end_iff m n io op
    rw [ha, Bool.and_false] at hiff
    by_cases h1 : (assignLookup .slbaLeMax s == some true) = true
    · simp only [h1, ↓reduceIte]
      have he1 := assignLookup_sound hsatS (eq_of_beq h1)
      rw [he1, Bool.true_and] at hiff
      exact assignPut_sound hsatS hiff.symm
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (assignLookup .nlbLeRem s == some true) = true
      · simp only [h2, ↓reduceIte]
        have he2 := assignLookup_sound hsatS (eq_of_beq h2)
        rw [he2, Bool.and_true] at hiff
        exact assignPut_sound hsatS hiff.symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact ⟨s, rfl, hsatS⟩
  · -- endLeMax = true
    by_cases hboth : (assignLookup .endNoOvf s == some true && assignLookup .endLeMax s == some true) = true
    · simp only [hboth, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hboth
      have h1 := assignLookup_sound hsatS hboth.1
      have h2 := assignLookup_sound hsatS hboth.2
      have hiff := evalAtom_slba_end_iff m n io op
      rw [h1, h2] at hiff
      have ⟨he1, he2⟩ := Bool.and_eq_true _ _ |>.mp hiff.symm
      obtain ⟨s1, hs1, hsat1⟩ := assignPut_sound hsatS he1
      obtain ⟨s2, hs2, hsat2⟩ := assignPut_sound hsat1 he2
      simp only [hs1, hs2]; exact ⟨s2, rfl, hsat2⟩
    · simp only [hboth, Bool.false_eq_true, ↓reduceIte]; exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩
  · exact ⟨s, rfl, hsatS⟩

/-- Sound fuel-bounded DPLL / tableau refutation engine for `NNFProp` lists.
Processes all unit literals and conjunctions BEFORE splitting any disjunction! -/
def refuteNNF : Nat → AtomAssign → List NNFProp → List NNFProp → Bool
  | 0, _, _, _ => false
  | fuel + 1, assign, units, ors =>
    match units with
    | .ff :: _ => true
    | .tt :: rest => refuteNNF fuel assign rest ors
    | .and p q :: rest => refuteNNF fuel assign (p :: q :: rest) ors
    | .or p q :: rest => refuteNNF fuel assign rest (.or p q :: ors)
    | .lit a pol :: rest =>
      match assumeAtom assign a pol with
      | none => true
      | some assign' => refuteNNF fuel assign' rest ors
    | [] =>
      match ors with
      | [] => false
      | .or p q :: restOrs =>
        refuteNNF fuel assign [p] restOrs && refuteNNF fuel assign [q] restOrs
      | x :: restOrs =>
        refuteNNF fuel assign [x] restOrs

theorem refuteNNF_sound (m : Mem) (n io op : BitVec 64) :
    ∀ (fuel : Nat) (assign : AtomAssign) (units ors : List NNFProp),
      refuteNNF fuel assign units ors = true →
      AssignSat m n io op assign →
      (∀ u ∈ units, evalNNF m n io op u = true) →
      (∀ o ∈ ors, evalNNF m n io op o = true) →
      False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ fuel ih =>
    intro assign units ors h hsat hu ho
    cases units with
    | nil =>
      cases ors with
      | nil => simp [refuteNNF] at h
      | cons o restOrs =>
        have ho0 := ho o (List.mem_cons_self ..)
        have hoRest : ∀ x ∈ restOrs, evalNNF m n io op x = true :=
          fun x hx => ho x (List.mem_cons_of_mem _ hx)
        cases o with
        | or p q =>
          simp only [refuteNNF, Bool.and_eq_true] at h
          simp only [evalNNF, Bool.or_eq_true] at ho0
          rcases ho0 with hp | hq
          · exact ih assign [p] restOrs h.1 hsat (by simp [hp]) hoRest
          · exact ih assign [q] restOrs h.2 hsat (by simp [hq]) hoRest
        | tt | ff | lit _ _ | and _ _ =>
          simp only [refuteNNF] at h
          exact ih assign [_] restOrs h hsat (by simp [ho0]) hoRest
    | cons u rest =>
      have hu0 := hu u (List.mem_cons_self ..)
      have huRest : ∀ x ∈ rest, evalNNF m n io op x = true :=
        fun x hx => hu x (List.mem_cons_of_mem _ hx)
      cases u with
      | ff => simp [evalNNF] at hu0
      | tt =>
        simp only [refuteNNF] at h
        exact ih assign rest ors h hsat huRest ho
      | and p q =>
        simp only [refuteNNF] at h
        simp only [evalNNF, Bool.and_eq_true] at hu0
        refine ih assign (p :: q :: rest) ors h hsat ?_ ho
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact hu0.1
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact hu0.2
          · exact huRest x hx2
      | or p q =>
        simp only [refuteNNF] at h
        refine ih assign rest (.or p q :: ors) h hsat huRest ?_
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact hu0
        · exact ho x hx1
      | lit a pol =>
        simp only [refuteNNF] at h
        have ha : evalAtom m n io op a = pol := eq_of_beq hu0
        obtain ⟨assign', haEq, hsat'⟩ := assumeAtom_sound hsat ha
        rw [haEq] at h
        exact ih assign' rest ors h hsat' huRest ho

/-- Negate an `NNFProp` (De Morgan dual). -/
def negNNF : NNFProp → NNFProp
  | .tt => .ff
  | .ff => .tt
  | .lit a pol => .lit a (!pol)
  | .and p q => .or (negNNF p) (negNNF q)
  | .or p q => .and (negNNF p) (negNNF q)

private theorem evalNNF_negNNF (m : Mem) (n io op : BitVec 64) (p : NNFProp) :
    evalNNF m n io op (negNNF p) = !evalNNF m n io op p := by
  induction p with
  | tt => rfl
  | ff => rfl
  | lit a pol =>
    simp only [negNNF, evalNNF]
    cases evalAtom m n io op a <;> cases pol <;> rfl
  | and p q ihp ihq =>
    simp only [negNNF, evalNNF, ihp, ihq, Bool.not_and]
  | or p q ihp ihq =>
    simp only [negNNF, evalNNF, ihp, ihq, Bool.not_or]

/-- Decidable check that `hyps` entails `target` via `refuteNNF` (fuel = 64). -/
def entailsNNF (hyps : List NNFProp) (target : NNFProp) : Bool :=
  refuteNNF 64 [] (negNNF target :: hyps) []

theorem entailsNNF_sound (m : Mem) (n io op : BitVec 64)
    (hyps : List NNFProp) (target : NNFProp)
    (hent : entailsNNF hyps target = true)
    (hhyps : ∀ h ∈ hyps, evalNNF m n io op h = true) :
    evalNNF m n io op target = true := by
  cases ht : evalNNF m n io op target with
  | true => rfl
  | false =>
    exfalso
    refine refuteNNF_sound m n io op 64 [] (negNNF target :: hyps) [] hent (fun _ hp => by cases hp) ?_ (fun _ hp => by cases hp)
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hrest
    · rw [evalNNF_negNNF, ht]; rfl
    · exact hhyps u hrest

/-! ### Translating Arbitrary `SymVal` Branch Conditions into Implied `NNFProp` -/

/-- Sound static check that `v` always evaluates to `0#64` or `1#64` (unconditionally). -/
def isBool01 : SymVal → Bool
  | .const c => c == 0#64 || c == 1#64
  | .bin .eq _ _ | .bin .ne _ _ | .bin .ult _ _ | .bin .ule _ _
  | .bin .slt _ _ | .bin .sle _ _ => true
  | .bin .band l r | .bin .bor l r | .bin .bxor l r => isBool01 l && isBool01 r
  | .ite _ t e => isBool01 t && isBool01 e
  | _ => false

private theorem isBool01_sound (m : Mem) (n io op arg : BitVec 64) :
    ∀ v : SymVal, isBool01 v = true →
      evalSymVal m n io op arg v = 0#64 ∨ evalSymVal m n io op arg v = 1#64 := by
  intro v
  induction v with
  | const c =>
    intro h
    simp only [isBool01, Bool.or_eq_true, beq_iff_eq] at h
    exact h
  | arg _ | load0 _ _ => intro h; cases h
  | ite c t e _ iht ihe =>
    intro h
    simp only [isBool01, Bool.and_eq_true] at h
    simp only [evalSymVal]
    split
    · exact iht h.1
    · exact ihe h.2
  | bin bop l r ihl ihr =>
    intro h
    cases bop with
    | eq | ne | ult | ule | slt | sle =>
      simp only [evalSymVal, evalScalarBinOp]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    | band =>
      simp only [isBool01, Bool.and_eq_true] at h
      simp only [evalSymVal, evalScalarBinOp]
      rcases ihl h.1 with hl | hl <;> rcases ihr h.2 with hr | hr <;> rw [hl, hr] <;> decide
    | bor =>
      simp only [isBool01, Bool.and_eq_true] at h
      simp only [evalSymVal, evalScalarBinOp]
      rcases ihl h.1 with hl | hl <;> rcases ihr h.2 with hr | hr <;> rw [hl, hr] <;> decide
    | bxor =>
      simp only [isBool01, Bool.and_eq_true] at h
      simp only [evalSymVal, evalScalarBinOp]
      rcases ihl h.1 with hl | hl <;> rcases ihr h.2 with hr | hr <;> rw [hl, hr] <;> decide
    | add | sub | mul | shl | shr => cases h

/-- Ordered single-direction equality matcher for `matchEqAtom`. -/
def matchEqAtomPair (isEq : Bool) (x y : SymVal) : Option NNFProp :=
  let lit (a : NvmeAtom) (pol : Bool) : NNFProp := .lit a (if isEq then pol else !pol)
  if x == symQsize && y == .const 16#64 then some (lit .qsize16 true)
  else if x == symOp && y == .const 1#64 then some (lit .opEq1 true)
  else if x == symOp && y == .const 2#64 then some (lit .opEq2 true)
  else if x == symOpcode && y == .const 0#64 then some (lit .opcodeEq0 true)
  else if x == symOpcode && y == .const 1#64 then some (lit .opcodeEq1 true)
  else if x == symOpcode && y == .const 2#64 then some (lit .opcodeEq2 true)
  else if x == symNsid && y == .const 1#64 then some (lit .nsidEq1 true)
  else if x == symNlb && y == .const 0#64 then some (lit .nlbGe1 false)
  else if x == .bin .band symPrp1 (.const 4095#64) && y == .const 0#64 then some (lit .prpAligned true)
  else if x == .bin .shl symPrp1 (.const 52#64) && y == .const 0#64 then some (lit .prpAligned true)
  else if x == .bin .band symCStat (.const 1#64) && y == symCqPhase then some (lit .phaseMatch true)
  else if x == .bin .band symCStat (.const 0xFFFE#64) && y == .const 0#64 then some (lit .sfZero true)
  else if x == .bin .shr symCStat (.const 1#64) && y == .const 0#64 then some (lit .sfZero true)
  else if x == .bin .band (.bin .add symCqHead (.const 1#64)) (.const 15#64) && y == .const 0#64 then some (lit .cqWrap true)
  else if x == .bin .band symCqHead (.const 15#64) && y == .const 15#64 then some (lit .cqWrap true)
  else if x == .bin .band (.bin .add symSqTail (.const 1#64)) (.const 15#64) && y == .const 0#64 then some (lit .sqWrap true)
  else if x == .bin .band symSqTail (.const 15#64) && y == .const 15#64 then some (lit .sqWrap true)
  else if x == symCqPhase && y == .const 0#64 then some (lit .cqPhaseIs0 true)
  else if isEq && x == symCqPhase && y == .const 1#64 then some (.lit .cqPhaseIs0 false)
  else none

/-- Match an equality `lhs == rhs` (in either operand order, with `isEq = true` for `==` and
`false` for `!=`) to an `NNFProp` (unconditional over all 64-bit `cq_phase` values). -/
def matchEqAtom (isEq : Bool) (lhs rhs : SymVal) : NNFProp :=
  match matchEqAtomPair isEq lhs rhs with
  | some p => p
  | none =>
    match matchEqAtomPair isEq rhs lhs with
    | some p => p
    | none => .tt

/-- Match an unsigned comparison (`isLt = true` for `ult`, `false` for `ule`) with polarity `pol`
into an `NNFProp`. -/
def matchUnsignedCmp (isLt : Bool) (pol : Bool) (lhs rhs : SymVal) : NNFProp :=
  let lit (a : NvmeAtom) (p : Bool) : NNFProp := .lit a (if pol then p else !p)
  let sub1 (x : SymVal) : SymVal := .bin .add x (.const 0xffffffffffffffff#64)
  let slbaPlusNlb1 : SymVal := .bin .add symSlba symNlb
  let slbaPlusNlb2 : SymVal := .bin .add symNlb symSlba
  let isSlbaPlusNlb (v : SymVal) : Bool := (v == slbaPlusNlb1) || (v == slbaPlusNlb2)
  if isLt then
    -- lhs < rhs (unsigned)
    if lhs == symOpcode && rhs == .const 3#64 then lit .opcodeLe2 true
    else if lhs == .const 2#64 && rhs == symOpcode then lit .opcodeLe2 false
    else if lhs == .const 0#64 && rhs == symNlb then lit .nlbGe1 true
    else if lhs == symNlb && rhs == .const 1#64 then lit .nlbGe1 false
    else if lhs == symNlb && rhs == .const 9#64 then lit .nlbLe8 true
    else if lhs == .const 8#64 && rhs == symNlb then lit .nlbLe8 false
    else if lhs == sub1 symNlb && rhs == .const 8#64 then
      if pol then .and (.lit .nlbGe1 true) (.lit .nlbLe8 true)
      else .or (.lit .nlbGe1 false) (.lit .nlbLe8 false)
    else if lhs == .const 7#64 && rhs == sub1 symNlb then
      if pol then .or (.lit .nlbGe1 false) (.lit .nlbLe8 false)
      else .and (.lit .nlbGe1 true) (.lit .nlbLe8 true)
    else if lhs == sub1 symOp && rhs == .const 2#64 then
      if pol then .or (.lit .opEq1 true) (.lit .opEq2 true)
      else .and (.lit .opEq1 false) (.lit .opEq2 false)
    else if lhs == symMaxLba && rhs == symSlba then lit .slbaLeMax false
    else if lhs == .bin .sub symMaxLba symSlba && rhs == symNlb then lit .nlbLeRem false
    else if isSlbaPlusNlb lhs && (rhs == symSlba || rhs == symNlb) then lit .endNoOvf false
    else if lhs == symMaxLba && isSlbaPlusNlb rhs then lit .endLeMax false
    else if lhs == .bin .sub symSubmitted symCompleted && rhs == .const 16#64 then lit .hasSpace true
    else if lhs == .const 15#64 && rhs == .bin .sub symSubmitted symCompleted then lit .hasSpace false
    else .tt
  else
    -- lhs ≤ rhs (unsigned)
    if lhs == symOpcode && rhs == .const 2#64 then lit .opcodeLe2 true
    else if lhs == .const 3#64 && rhs == symOpcode then lit .opcodeLe2 false
    else if lhs == .const 1#64 && rhs == symNlb then lit .nlbGe1 true
    else if lhs == symNlb && rhs == .const 0#64 then lit .nlbGe1 false
    else if lhs == symNlb && rhs == .const 8#64 then lit .nlbLe8 true
    else if lhs == .const 9#64 && rhs == symNlb then lit .nlbLe8 false
    else if lhs == sub1 symNlb && rhs == .const 7#64 then
      if pol then .and (.lit .nlbGe1 true) (.lit .nlbLe8 true)
      else .or (.lit .nlbGe1 false) (.lit .nlbLe8 false)
    else if lhs == .const 8#64 && rhs == sub1 symNlb then
      if pol then .or (.lit .nlbGe1 false) (.lit .nlbLe8 false)
      else .and (.lit .nlbGe1 true) (.lit .nlbLe8 true)
    else if lhs == sub1 symOp && rhs == .const 1#64 then
      if pol then .or (.lit .opEq1 true) (.lit .opEq2 true)
      else .and (.lit .opEq1 false) (.lit .opEq2 false)
    else if lhs == symSlba && rhs == symMaxLba then lit .slbaLeMax true
    else if lhs == symNlb && rhs == .bin .sub symMaxLba symSlba then lit .nlbLeRem true
    else if (lhs == symSlba || lhs == symNlb) && isSlbaPlusNlb rhs then lit .endNoOvf true
    else if isSlbaPlusNlb lhs && rhs == symMaxLba then lit .endLeMax true
    else if lhs == .bin .sub symSubmitted symCompleted && rhs == .const 15#64 then lit .hasSpace true
    else if lhs == .const 16#64 && rhs == .bin .sub symSubmitted symCompleted then lit .hasSpace false
    else .tt

/-- Sound recursive translator converting a branch condition `(v != 0#64) = pol` into an implied
`NNFProp` (unrecognized sub-expressions soundly over-approximate to `.tt`!). -/
def symCondToNNF : Nat → Bool → SymVal → NNFProp
  | 0, _, _ => .tt
  | fuel + 1, pol, v =>
    match v with
    | .const c => if (c != 0#64) == pol then .tt else .ff
    | .arg _ => .tt
    | .load0 _ _ =>
      if v == symCqPhase then .lit .cqPhaseIs0 (!pol) else .tt
    | .ite c t e =>
      if t == .const 0#64 then
        if pol then .and (symCondToNNF fuel false c) (symCondToNNF fuel true e)
        else .or (symCondToNNF fuel true c) (symCondToNNF fuel false e)
      else if e == .const 0#64 then
        if pol then .and (symCondToNNF fuel true c) (symCondToNNF fuel true t)
        else .or (symCondToNNF fuel false c) (symCondToNNF fuel false t)
      else if t == .const 1#64 then
        if pol then .or (symCondToNNF fuel true c) (symCondToNNF fuel true e)
        else .and (symCondToNNF fuel false c) (symCondToNNF fuel false e)
      else if e == .const 1#64 then
        if pol then .or (symCondToNNF fuel false c) (symCondToNNF fuel true t)
        else .and (symCondToNNF fuel true c) (symCondToNNF fuel false t)
      else .tt
    | .bin bop l r =>
      match bop with
      | .band =>
        if l == symPrp1 && r == .const 4095#64 then .lit .prpAligned (!pol)
        else if l == symCStat && r == .const 0xFFFE#64 then .lit .sfZero (!pol)
        else if pol then .and (symCondToNNF fuel true l) (symCondToNNF fuel true r)
        else if isBool01 l && isBool01 r then .or (symCondToNNF fuel false l) (symCondToNNF fuel false r)
        else .tt
      | .bor =>
        if pol then .or (symCondToNNF fuel true l) (symCondToNNF fuel true r)
        else .and (symCondToNNF fuel false l) (symCondToNNF fuel false r)
      | .bxor =>
        if r == .const 1#64 && isBool01 l then symCondToNNF fuel (!pol) l
        else if l == .const 1#64 && isBool01 r then symCondToNNF fuel (!pol) r
        else .tt
      | .sub =>
        if l == .const 1#64 && isBool01 r then symCondToNNF fuel (!pol) r
        else .tt
      | .shl =>
        if l == symPrp1 && r == .const 52#64 then .lit .prpAligned (!pol) else .tt
      | .shr =>
        if l == symCStat && r == .const 1#64 then .lit .sfZero (!pol) else .tt
      | .eq =>
        if r == .const 0#64 then
          match matchEqAtom pol l (.const 0#64) with
          | .tt =>
            match l with
            | .bin .bxor x y => matchEqAtom pol x y
            | .bin .sub x y => matchEqAtom pol x y
            | _ => symCondToNNF fuel (!pol) l
          | p => p
        else if l == .const 0#64 then
          match matchEqAtom pol r (.const 0#64) with
          | .tt =>
            match r with
            | .bin .bxor x y => matchEqAtom pol x y
            | .bin .sub x y => matchEqAtom pol x y
            | _ => symCondToNNF fuel (!pol) r
          | p => p
        else if r == .const 1#64 then
          match matchEqAtom pol l (.const 1#64) with
          | .tt => if isBool01 l then symCondToNNF fuel pol l else .tt
          | p => p
        else if l == .const 1#64 then
          match matchEqAtom pol r (.const 1#64) with
          | .tt => if isBool01 r then symCondToNNF fuel pol r else .tt
          | p => p
        else matchEqAtom pol l r
      | .ne =>
        if r == .const 0#64 then
          match matchEqAtom (!pol) l (.const 0#64) with
          | .tt =>
            match l with
            | .bin .bxor x y => matchEqAtom (!pol) x y
            | .bin .sub x y => matchEqAtom (!pol) x y
            | _ => symCondToNNF fuel pol l
          | p => p
        else if l == .const 0#64 then
          match matchEqAtom (!pol) r (.const 0#64) with
          | .tt =>
            match r with
            | .bin .bxor x y => matchEqAtom (!pol) x y
            | .bin .sub x y => matchEqAtom (!pol) x y
            | _ => symCondToNNF fuel pol r
          | p => p
        else if r == .const 1#64 then
          match matchEqAtom (!pol) l (.const 1#64) with
          | .tt => if isBool01 l then symCondToNNF fuel (!pol) l else .tt
          | p => p
        else if l == .const 1#64 then
          match matchEqAtom (!pol) r (.const 1#64) with
          | .tt => if isBool01 r then symCondToNNF fuel (!pol) r else .tt
          | p => p
        else matchEqAtom (!pol) l r
      | .ult => matchUnsignedCmp true pol l r
      | .ule => matchUnsignedCmp false pol l r
      | .add | .mul | .slt | .sle => .tt

private theorem evalSymVal_cStat_eq (m : Mem) (n io op arg : BitVec 64) :
    evalSymVal m n io op arg symCStat =
    BitVec.zeroExtend 64 (readU16 m (n + 1088#64 + 16#64 * (readU64 m (n + 16#64) &&& 15#64) + 14#64)) := by
  simp only [symCStat, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]

private theorem evalSymVal_cCid_eq (m : Mem) (n io op arg : BitVec 64) :
    evalSymVal m n io op arg symCCid =
    BitVec.zeroExtend 64 (readU16 m (n + 1088#64 + 16#64 * (readU64 m (n + 16#64) &&& 15#64) + 12#64)) := by
  simp only [symCCid, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]

private theorem bv64_beq_comm (a b : BitVec 64) : (a == b) = (b == a) :=
  Bool.eq_iff_iff.mpr ⟨fun h => beq_iff_eq.mpr (eq_of_beq h).symm, fun h => beq_iff_eq.mpr (eq_of_beq h).symm⟩

private theorem matchEqAtom_pair_sound (m : Mem) (n io op arg : BitVec 64)
    (isEq : Bool) (x y : SymVal)
    (heq : (evalSymVal m n io op arg x == evalSymVal m n io op arg y) = isEq)
    (p : NNFProp) (hp : matchEqAtomPair isEq x y = some p) :
    evalNNF m n io op p = true := by
  have hlitT : ∀ a : NvmeAtom, evalAtom m n io op a = isEq →
      evalNNF m n io op (.lit a (if isEq then true else false)) = true := by
    intro a ha; cases isEq <;> simp [evalNNF, ha]
  have hlitF : ∀ a : NvmeAtom, evalAtom m n io op a = !isEq →
      evalNNF m n io op (.lit a (if isEq then false else true)) = true := by
    intro a ha; cases isEq <;> simp [evalNNF, ha]
  unfold matchEqAtomPair at hp
  dsimp only at hp
  by_cases h1 : (x == symQsize && y == .const 16#64) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨rfl, rfl⟩
    exact hlitT .qsize16 (by simpa [evalAtom, symQsize, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth, BitVec.add_zero] using heq)
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h2 : (x == symOp && y == .const 1#64) = true
  · simp only [h2, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h2; rcases h2 with ⟨rfl, rfl⟩
    exact hlitT .opEq1 heq
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h3 : (x == symOp && y == .const 2#64) = true
  · simp only [h3, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h3; rcases h3 with ⟨rfl, rfl⟩
    exact hlitT .opEq2 heq
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h4 : (x == symOpcode && y == .const 0#64) = true
  · simp only [h4, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h4; rcases h4 with ⟨rfl, rfl⟩
    exact hlitT .opcodeEq0 (by simpa [evalAtom, symOpcode, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using heq)
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h5 : (x == symOpcode && y == .const 1#64) = true
  · simp only [h5, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h5; rcases h5 with ⟨rfl, rfl⟩
    exact hlitT .opcodeEq1 (by simpa [evalAtom, symOpcode, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using heq)
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h6 : (x == symOpcode && y == .const 2#64) = true
  · simp only [h6, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h6; rcases h6 with ⟨rfl, rfl⟩
    exact hlitT .opcodeEq2 (by simpa [evalAtom, symOpcode, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using heq)
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h7 : (x == symNsid && y == .const 1#64) = true
  · simp only [h7, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h7; rcases h7 with ⟨rfl, rfl⟩
    exact hlitT .nsidEq1 (by simpa [evalAtom, symNsid, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using heq)
  simp only [h7, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h8 : (x == symNlb && y == .const 0#64) = true
  · simp only [h8, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h8; rcases h8 with ⟨rfl, rfl⟩
    apply hlitF .nlbGe1
    rw [evalAtom]
    simp only [symNlb, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] at heq
    have hge1 : ∀ v : BitVec 64, BitVec.ule 1#64 v = !(v == 0#64) := fun v => by
      apply Bool.eq_iff_iff.mpr
      simp only [BitVec.ule, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
        show (1#64 : BitVec 64).toNat = 1 from rfl]
      constructor
      · intro h h0; rw [h0] at h; cases h
      · intro hne
        have : v.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
        omega
    rw [hge1, heq]
  simp only [h8, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h9 : (x == .bin .band symPrp1 (.const 4095#64) && y == .const 0#64) = true
  · simp only [h9, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h9; rcases h9 with ⟨rfl, rfl⟩
    exact hlitT .prpAligned (by simpa [evalAtom, symPrp1, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using heq)
  simp only [h9, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h10 : (x == .bin .shl symPrp1 (.const 52#64) && y == .const 0#64) = true
  · simp only [h10, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h10; rcases h10 with ⟨rfl, rfl⟩
    apply hlitT .prpAligned
    rw [evalAtom, ← bv64_prp_shl52_eq_and4095]
    simpa [symPrp1, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using heq
  simp only [h10, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h11 : (x == .bin .band symCStat (.const 1#64) && y == symCqPhase) = true
  · simp only [h11, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h11; rcases h11 with ⟨rfl, rfl⟩
    apply hlitT .phaseMatch
    rw [evalAtom, nvmeV2PhaseMatchesB]
    simpa [evalSymVal, evalScalarBinOp, evalSymVal_cStat_eq, symCqPhase, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using heq
  simp only [h11, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h12 : (x == .bin .band symCStat (.const 0xFFFE#64) && y == .const 0#64) = true
  · simp only [h12, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h12; rcases h12 with ⟨rfl, rfl⟩
    apply hlitT .sfZero
    rw [evalAtom, nvmeV2SfZeroB]
    simpa [evalSymVal, evalScalarBinOp, evalSymVal_cStat_eq] using heq
  simp only [h12, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h13 : (x == .bin .shr symCStat (.const 1#64) && y == .const 0#64) = true
  · simp only [h13, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h13; rcases h13 with ⟨rfl, rfl⟩
    apply hlitT .sfZero
    rw [evalAtom, nvmeV2SfZeroB, ← bv64_u16_shr1_eq_andFFFE]
    simpa [evalSymVal, evalScalarBinOp, evalSymVal_cStat_eq] using heq
  simp only [h13, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h14 : (x == .bin .band (.bin .add symCqHead (.const 1#64)) (.const 15#64) && y == .const 0#64) = true
  · simp only [h14, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h14; rcases h14 with ⟨rfl, rfl⟩
    exact hlitT .cqWrap (by simpa [evalAtom, symCqHead, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using heq)
  simp only [h14, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h15 : (x == .bin .band symCqHead (.const 15#64) && y == .const 15#64) = true
  · simp only [h15, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h15; rcases h15 with ⟨rfl, rfl⟩
    apply hlitT .cqWrap
    rw [evalAtom, bv64_ring16_wrap_iff]
    simpa [symCqHead, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using heq
  simp only [h15, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h16 : (x == .bin .band (.bin .add symSqTail (.const 1#64)) (.const 15#64) && y == .const 0#64) = true
  · simp only [h16, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h16; rcases h16 with ⟨rfl, rfl⟩
    exact hlitT .sqWrap (by simpa [evalAtom, symSqTail, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using heq)
  simp only [h16, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h17 : (x == .bin .band symSqTail (.const 15#64) && y == .const 15#64) = true
  · simp only [h17, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h17; rcases h17 with ⟨rfl, rfl⟩
    apply hlitT .sqWrap
    rw [evalAtom, bv64_ring16_wrap_iff]
    simpa [symSqTail, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using heq
  simp only [h17, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h18 : (x == symCqPhase && y == .const 0#64) = true
  · simp only [h18, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h18; rcases h18 with ⟨rfl, rfl⟩
    exact hlitT .cqPhaseIs0 (by simpa [evalAtom, symCqPhase, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using heq)
  simp only [h18, Bool.false_eq_true, ↓reduceIte] at hp
  by_cases h19 : (isEq && x == symCqPhase && y == .const 1#64) = true
  · simp only [h19, ↓reduceIte, Option.some.injEq] at hp; subst hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h19; rcases h19 with ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [evalNNF, evalAtom, beq_false]
    simp only [symCqPhase, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth, beq_iff_eq] at heq
    rw [heq]; decide
  simp only [h19, Bool.false_eq_true, ↓reduceIte] at hp
  cases hp

private theorem matchEqAtom_sound (m : Mem) (n io op arg : BitVec 64)
    (isEq : Bool) (lhs rhs : SymVal)
    (heq : (evalSymVal m n io op arg lhs == evalSymVal m n io op arg rhs) = isEq) :
    evalNNF m n io op (matchEqAtom isEq lhs rhs) = true := by
  unfold matchEqAtom
  cases hp1 : matchEqAtomPair isEq lhs rhs with
  | some p => exact matchEqAtom_pair_sound m n io op arg isEq lhs rhs heq p hp1
  | none =>
    cases hp2 : matchEqAtomPair isEq rhs lhs with
    | some p =>
      rw [bv64_beq_comm] at heq
      exact matchEqAtom_pair_sound m n io op arg isEq rhs lhs heq p hp2
    | none => rfl

private theorem bv64_not_ult_eq_ule (a b : BitVec 64) : (!BitVec.ult a b) = BitVec.ule b a := by
  apply Bool.eq_iff_iff.mpr; simp [BitVec.ult, BitVec.ule]

private theorem bv64_not_ule_eq_ult (a b : BitVec 64) : (!BitVec.ule a b) = BitVec.ult b a := by
  apply Bool.eq_iff_iff.mpr; simp [BitVec.ult, BitVec.ule]

private theorem matchUnsignedCmp_sound (m : Mem) (n io op arg : BitVec 64)
    (isLt pol : Bool) (lhs rhs : SymVal)
    (hcmp : (if isLt then BitVec.ult (evalSymVal m n io op arg lhs) (evalSymVal m n io op arg rhs)
             else BitVec.ule (evalSymVal m n io op arg lhs) (evalSymVal m n io op arg rhs)) = pol) :
    evalNNF m n io op (matchUnsignedCmp isLt pol lhs rhs) = true := by
  have hsub1 : ∀ x : BitVec 64, x + 0xffffffffffffffff#64 = x - 1#64 := fun x => by
    rw [BitVec.sub_eq_add_neg]; rfl
  have hlit : ∀ (a : NvmeAtom) (p : Bool), (evalAtom m n io op a == p) = pol →
      evalNNF m n io op (.lit a (if pol then p else !p)) = true := by
    intro a p h; cases pol <;> cases p <;> simp [evalNNF] at h ⊢ <;> exact h
  have hlitNeg : ∀ (a : NvmeAtom), (!evalAtom m n io op a) = pol →
      evalNNF m n io op (.lit a (if pol then false else true)) = true := by
    intro a h; cases pol <;> cases ha : evalAtom m n io op a <;> simp [evalNNF, ha] at h ⊢
  have h_slba_plus : ∀ v : SymVal,
      ((v == .bin .add symSlba symNlb) || (v == .bin .add symNlb symSlba)) = true →
      evalSymVal m n io op arg v = readU64 m (io + 48#64) + readU64 m (io + 56#64) := by
    intro v hv
    simp only [Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with rfl | rfl
    · simp [symSlba, symNlb, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
    · simp only [symSlba, symNlb, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
      exact BitVec.add_comm _ _
  have h_sym_or : ∀ v : SymVal, (v == symSlba || v == symNlb) = true →
      BitVec.ule (evalSymVal m n io op arg v) (readU64 m (io + 48#64) + readU64 m (io + 56#64)) =
      evalAtom m n io op .endNoOvf := by
    intro v hv
    simp only [Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with rfl | rfl
    · simp [evalAtom, symSlba, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
    · simp only [evalAtom, symNlb, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
      exact bv64_add_noovf_symm _ _
  unfold matchUnsignedCmp
  dsimp only
  cases isLt
  · -- ule
    simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
    by_cases c1 : (lhs == symOpcode && rhs == .const 2#64) = true
    · simp only [c1, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c1; rcases c1 with ⟨rfl, rfl⟩
      exact hlit .opcodeLe2 true (by simpa [evalAtom, symOpcode, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using hcmp)
    simp only [c1, Bool.false_eq_true, ↓reduceIte]
    by_cases c2 : (lhs == .const 3#64 && rhs == symOpcode) = true
    · simp only [c2, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c2; rcases c2 with ⟨rfl, rfl⟩
      apply hlitNeg .opcodeLe2
      simp only [evalAtom, symOpcode, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] at hcmp ⊢
      rw [bv64_ule2_eq_ult3, bv64_not_ult_eq_ule]; exact hcmp
    simp only [c2, Bool.false_eq_true, ↓reduceIte]
    by_cases c3 : (lhs == .const 1#64 && rhs == symNlb) = true
    · simp only [c3, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c3; rcases c3 with ⟨rfl, rfl⟩
      exact hlit .nlbGe1 true (by simpa [evalAtom, symNlb, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using hcmp)
    simp only [c3, Bool.false_eq_true, ↓reduceIte]
    by_cases c4 : (lhs == symNlb && rhs == .const 0#64) = true
    · simp only [c4, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c4; rcases c4 with ⟨rfl, rfl⟩
      apply hlitNeg .nlbGe1
      simp only [evalAtom, symNlb, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] at hcmp ⊢
      have heq0 : (!BitVec.ule 1#64 (readU64 m (io + 56#64))) = BitVec.ule (readU64 m (io + 56#64)) 0#64 := by
        apply Bool.eq_iff_iff.mpr; simp [BitVec.ule, show (0#64 : BitVec 64).toNat = 0 from rfl,
          show (1#64 : BitVec 64).toNat = 1 from rfl]
      rw [heq0]; exact hcmp
    simp only [c4, Bool.false_eq_true, ↓reduceIte]
    by_cases c5 : (lhs == symNlb && rhs == .const 8#64) = true
    · simp only [c5, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c5; rcases c5 with ⟨rfl, rfl⟩
      exact hlit .nlbLe8 true (by simpa [evalAtom, symNlb, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using hcmp)
    simp only [c5, Bool.false_eq_true, ↓reduceIte]
    by_cases c6 : (lhs == .const 9#64 && rhs == symNlb) = true
    · simp only [c6, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c6; rcases c6 with ⟨rfl, rfl⟩
      apply hlitNeg .nlbLe8
      simp only [evalAtom, symNlb, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] at hcmp ⊢
      have heq9 : (!BitVec.ule (readU64 m (io + 56#64)) 8#64) = BitVec.ule 9#64 (readU64 m (io + 56#64)) := by
        apply Bool.eq_iff_iff.mpr; simp [BitVec.ule, show (8#64 : BitVec 64).toNat = 8 from rfl,
          show (9#64 : BitVec 64).toNat = 9 from rfl]; omega
      rw [heq9]; exact hcmp
    simp only [c6, Bool.false_eq_true, ↓reduceIte]
    by_cases c7 : (lhs == .bin .add symNlb (.const 0xffffffffffffffff#64) && rhs == .const 7#64) = true
    · simp only [c7, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c7; rcases c7 with ⟨rfl, rfl⟩
      simp only [symNlb, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr,
        readLoadWidth, hsub1, bv64_nlb_sub1_ule7_iff] at hcmp
      cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, evalNNF, evalAtom] <;>
        (cases h1 : BitVec.ule 1#64 (readU64 m (io + 56#64)) <;>
         cases h2 : BitVec.ule (readU64 m (io + 56#64)) 8#64 <;>
         (rw [h1, h2] at hcmp; simp at hcmp ⊢))
    simp only [c7, Bool.false_eq_true, ↓reduceIte]
    by_cases c8 : (lhs == .const 8#64 && rhs == .bin .add symNlb (.const 0xffffffffffffffff#64)) = true
    · simp only [c8, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c8; rcases c8 with ⟨rfl, rfl⟩
      simp only [symNlb, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr,
        readLoadWidth, hsub1] at hcmp
      rw [← bv64_not_ult_eq_ule, bv64_nlb_sub1_ult8_iff] at hcmp
      cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, evalNNF, evalAtom] <;>
        (cases h1 : BitVec.ule 1#64 (readU64 m (io + 56#64)) <;>
         cases h2 : BitVec.ule (readU64 m (io + 56#64)) 8#64 <;>
         (rw [h1, h2] at hcmp; simp at hcmp ⊢))
    simp only [c8, Bool.false_eq_true, ↓reduceIte]
    by_cases c9 : (lhs == .bin .add symOp (.const 0xffffffffffffffff#64) && rhs == .const 1#64) = true
    · simp only [c9, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c9; rcases c9 with ⟨rfl, rfl⟩
      simp only [symOp, evalSymVal, evalScalarBinOp, hsub1] at hcmp
      have h12 : BitVec.ule (op - 1#64) 1#64 = ((op == 1#64) || (op == 2#64)) := by
        rw [← bv64_op_sub1_ult2_iff]
        apply Bool.eq_iff_iff.mpr; simp [BitVec.ule, BitVec.ult,
          show (1#64 : BitVec 64).toNat = 1 from rfl, show (2#64 : BitVec 64).toNat = 2 from rfl]; omega
      rw [h12] at hcmp
      cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, evalNNF, evalAtom] <;>
        (cases h1 : (op == 1#64) <;> cases h2 : (op == 2#64) <;> simp [h1, h2] at hcmp ⊢)
    simp only [c9, Bool.false_eq_true, ↓reduceIte]
    by_cases c10 : (lhs == symSlba && rhs == symMaxLba) = true
    · simp only [c10, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c10; rcases c10 with ⟨rfl, rfl⟩
      exact hlit .slbaLeMax true (by simpa [evalAtom, symSlba, symMaxLba, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using hcmp)
    simp only [c10, Bool.false_eq_true, ↓reduceIte]
    by_cases c11 : (lhs == symNlb && rhs == .bin .sub symMaxLba symSlba) = true
    · simp only [c11, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c11; rcases c11 with ⟨rfl, rfl⟩
      exact hlit .nlbLeRem true (by simpa [evalAtom, symNlb, symMaxLba, symSlba, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using hcmp)
    simp only [c11, Bool.false_eq_true, ↓reduceIte]
    by_cases c12 : ((lhs == symSlba || lhs == symNlb) &&
        (rhs == .bin .add symSlba symNlb || rhs == .bin .add symNlb symSlba)) = true
    · simp only [c12, ↓reduceIte]; simp only [Bool.and_eq_true] at c12
      rw [h_slba_plus rhs c12.2, h_sym_or lhs c12.1] at hcmp
      exact hlit .endNoOvf true (by simpa using hcmp)
    simp only [c12, Bool.false_eq_true, ↓reduceIte]
    by_cases c13 : ((lhs == .bin .add symSlba symNlb || lhs == .bin .add symNlb symSlba) &&
        rhs == symMaxLba) = true
    · simp only [c13, ↓reduceIte]; simp only [Bool.and_eq_true] at c13
      have hrEq : rhs = symMaxLba := eq_of_beq c13.2
      subst hrEq; rw [h_slba_plus lhs c13.1] at hcmp
      exact hlit .endLeMax true (by simpa [evalAtom, symMaxLba, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using hcmp)
    simp only [c13, Bool.false_eq_true, ↓reduceIte]
    by_cases c14 : (lhs == .bin .sub symSubmitted symCompleted && rhs == .const 15#64) = true
    · simp only [c14, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c14; rcases c14 with ⟨rfl, rfl⟩
      exact hlit .hasSpace true (by simpa [evalAtom, symSubmitted, symCompleted, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth, bv64_ult16_eq_ule15] using hcmp)
    simp only [c14, Bool.false_eq_true, ↓reduceIte]
    by_cases c15 : (lhs == .const 16#64 && rhs == .bin .sub symSubmitted symCompleted) = true
    · simp only [c15, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c15; rcases c15 with ⟨rfl, rfl⟩
      apply hlitNeg .hasSpace
      simp only [evalAtom, symSubmitted, symCompleted, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] at hcmp ⊢
      rw [bv64_not_ult_eq_ule]; exact hcmp
    simp only [c15, Bool.false_eq_true, ↓reduceIte]; rfl
  · -- ult
    simp only [↓reduceIte] at hcmp ⊢
    by_cases c1 : (lhs == symOpcode && rhs == .const 3#64) = true
    · simp only [c1, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c1; rcases c1 with ⟨rfl, rfl⟩
      exact hlit .opcodeLe2 true (by simpa [evalAtom, symOpcode, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth, bv64_ule2_eq_ult3] using hcmp)
    simp only [c1, Bool.false_eq_true, ↓reduceIte]
    by_cases c2 : (lhs == .const 2#64 && rhs == symOpcode) = true
    · simp only [c2, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c2; rcases c2 with ⟨rfl, rfl⟩
      apply hlitNeg .opcodeLe2
      simp only [evalAtom, symOpcode, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] at hcmp ⊢
      rw [bv64_not_ule_eq_ult]; exact hcmp
    simp only [c2, Bool.false_eq_true, ↓reduceIte]
    by_cases c3 : (lhs == .const 0#64 && rhs == symNlb) = true
    · simp only [c3, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c3; rcases c3 with ⟨rfl, rfl⟩
      apply hlit .nlbGe1 true
      simp only [evalAtom, symNlb, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] at hcmp ⊢
      have h01 : BitVec.ult 0#64 (readU64 m (io + 56#64)) = BitVec.ule 1#64 (readU64 m (io + 56#64)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq,
          show (0#64 : BitVec 64).toNat = 0 from rfl, show (1#64 : BitVec 64).toNat = 1 from rfl]
        omega
      rw [h01] at hcmp; simpa using hcmp
    simp only [c3, Bool.false_eq_true, ↓reduceIte]
    by_cases c4 : (lhs == symNlb && rhs == .const 1#64) = true
    · simp only [c4, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c4; rcases c4 with ⟨rfl, rfl⟩
      apply hlitNeg .nlbGe1
      simp only [evalAtom, symNlb, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] at hcmp ⊢
      rw [bv64_not_ule_eq_ult]; exact hcmp
    simp only [c4, Bool.false_eq_true, ↓reduceIte]
    by_cases c5 : (lhs == symNlb && rhs == .const 9#64) = true
    · simp only [c5, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c5; rcases c5 with ⟨rfl, rfl⟩
      apply hlit .nlbLe8 true
      simp only [evalAtom, symNlb, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] at hcmp ⊢
      have h89 : BitVec.ult (readU64 m (io + 56#64)) 9#64 = BitVec.ule (readU64 m (io + 56#64)) 8#64 := by
        apply Bool.eq_iff_iff.mpr
        simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq,
          show (8#64 : BitVec 64).toNat = 8 from rfl, show (9#64 : BitVec 64).toNat = 9 from rfl]
        omega
      rw [h89] at hcmp; simpa using hcmp
    simp only [c5, Bool.false_eq_true, ↓reduceIte]
    by_cases c6 : (lhs == .const 8#64 && rhs == symNlb) = true
    · simp only [c6, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c6; rcases c6 with ⟨rfl, rfl⟩
      apply hlitNeg .nlbLe8
      simp only [evalAtom, symNlb, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] at hcmp ⊢
      rw [bv64_not_ule_eq_ult]; exact hcmp
    simp only [c6, Bool.false_eq_true, ↓reduceIte]
    by_cases c7 : (lhs == .bin .add symNlb (.const 0xffffffffffffffff#64) && rhs == .const 8#64) = true
    · simp only [c7, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c7; rcases c7 with ⟨rfl, rfl⟩
      simp only [symNlb, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr,
        readLoadWidth, hsub1, bv64_nlb_sub1_ult8_iff] at hcmp
      cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, evalNNF, evalAtom] <;>
        (cases h1 : BitVec.ule 1#64 (readU64 m (io + 56#64)) <;>
         cases h2 : BitVec.ule (readU64 m (io + 56#64)) 8#64 <;>
         (rw [h1, h2] at hcmp; simp at hcmp ⊢))
    simp only [c7, Bool.false_eq_true, ↓reduceIte]
    by_cases c8 : (lhs == .const 7#64 && rhs == .bin .add symNlb (.const 0xffffffffffffffff#64)) = true
    · simp only [c8, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c8; rcases c8 with ⟨rfl, rfl⟩
      simp only [symNlb, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr,
        readLoadWidth, hsub1] at hcmp
      rw [← bv64_not_ule_eq_ult, bv64_nlb_sub1_ule7_iff] at hcmp
      cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, evalNNF, evalAtom] <;>
        (cases h1 : BitVec.ule 1#64 (readU64 m (io + 56#64)) <;>
         cases h2 : BitVec.ule (readU64 m (io + 56#64)) 8#64 <;>
         (rw [h1, h2] at hcmp; simp at hcmp ⊢))
    simp only [c8, Bool.false_eq_true, ↓reduceIte]
    by_cases c9 : (lhs == .bin .add symOp (.const 0xffffffffffffffff#64) && rhs == .const 2#64) = true
    · simp only [c9, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c9; rcases c9 with ⟨rfl, rfl⟩
      simp only [symOp, evalSymVal, evalScalarBinOp, hsub1, bv64_op_sub1_ult2_iff] at hcmp
      cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, evalNNF, evalAtom] <;>
        (cases h1 : (op == 1#64) <;> cases h2 : (op == 2#64) <;> simp [h1, h2] at hcmp ⊢)
    simp only [c9, Bool.false_eq_true, ↓reduceIte]
    by_cases c10 : (lhs == symMaxLba && rhs == symSlba) = true
    · simp only [c10, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c10; rcases c10 with ⟨rfl, rfl⟩
      apply hlitNeg .slbaLeMax
      simp only [evalAtom, symSlba, symMaxLba, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] at hcmp ⊢
      rw [bv64_not_ule_eq_ult]; exact hcmp
    simp only [c10, Bool.false_eq_true, ↓reduceIte]
    by_cases c11 : (lhs == .bin .sub symMaxLba symSlba && rhs == symNlb) = true
    · simp only [c11, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c11; rcases c11 with ⟨rfl, rfl⟩
      apply hlitNeg .nlbLeRem
      simp only [evalAtom, symNlb, symMaxLba, symSlba, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] at hcmp ⊢
      rw [bv64_not_ule_eq_ult]; exact hcmp
    simp only [c11, Bool.false_eq_true, ↓reduceIte]
    by_cases c12 : ((lhs == .bin .add symSlba symNlb || lhs == .bin .add symNlb symSlba) &&
        (rhs == symSlba || rhs == symNlb)) = true
    · simp only [c12, ↓reduceIte]; simp only [Bool.and_eq_true] at c12
      apply hlitNeg .endNoOvf
      rw [h_slba_plus lhs c12.1] at hcmp
      rw [← h_sym_or rhs c12.2, bv64_not_ule_eq_ult]; exact hcmp
    simp only [c12, Bool.false_eq_true, ↓reduceIte]
    by_cases c13 : (lhs == symMaxLba &&
        (rhs == .bin .add symSlba symNlb || rhs == .bin .add symNlb symSlba)) = true
    · simp only [c13, ↓reduceIte]; simp only [Bool.and_eq_true] at c13
      have hlEq : lhs = symMaxLba := eq_of_beq c13.1
      subst hlEq; rw [h_slba_plus rhs c13.2] at hcmp
      apply hlitNeg .endLeMax
      simp only [evalAtom, symMaxLba, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] at hcmp ⊢
      rw [bv64_not_ule_eq_ult]; exact hcmp
    simp only [c13, Bool.false_eq_true, ↓reduceIte]
    by_cases c14 : (lhs == .bin .sub symSubmitted symCompleted && rhs == .const 16#64) = true
    · simp only [c14, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c14; rcases c14 with ⟨rfl, rfl⟩
      exact hlit .hasSpace true (by simpa [evalAtom, symSubmitted, symCompleted, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] using hcmp)
    simp only [c14, Bool.false_eq_true, ↓reduceIte]
    by_cases c15 : (lhs == .const 15#64 && rhs == .bin .sub symSubmitted symCompleted) = true
    · simp only [c15, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at c15; rcases c15 with ⟨rfl, rfl⟩
      apply hlitNeg .hasSpace
      simp only [evalAtom, symSubmitted, symCompleted, evalSymVal, evalScalarBinOp, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] at hcmp ⊢
      rw [bv64_ult16_eq_ule15, bv64_not_ule_eq_ult]; exact hcmp
    simp only [c15, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem bv64_xor_eq_zero_iff (a b : BitVec 64) : ((a ^^^ b) == 0#64) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    ext i hi
    have hi0 := congrArg (fun x : BitVec 64 => x[i]) h
    simp only [BitVec.getElem_xor, BitVec.getElem_zero] at hi0
    cases ha : a[i] <;> cases hb : b[i] <;> simp [ha, hb] at hi0 ⊢
  · intro h; subst h; exact BitVec.xor_self

private theorem bv64_sub_eq_zero_iff (a b : BitVec 64) : ((a - b) == 0#64) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h; bv_omega
  · intro h; subst h; exact BitVec.sub_self _

theorem symCondToNNF_sound (m : Mem) (n io op arg : BitVec 64) :
    ∀ (fuel : Nat) (pol : Bool) (v : SymVal),
      (evalSymVal m n io op arg v != 0#64) = pol →
      evalNNF m n io op (symCondToNNF fuel pol v) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
    intro pol v hcond
    have h_eq_to_beq : ∀ x y : SymVal,
        (evalSymVal m n io op arg (SymVal.bin .eq x y) != 0#64) = pol →
        (evalSymVal m n io op arg x == evalSymVal m n io op arg y) = pol := by
      intro x y hx
      simp only [evalSymVal, evalScalarBinOp] at hx
      cases he : (evalSymVal m n io op arg x == evalSymVal m n io op arg y) <;>
        simp [he] at hx <;> exact hx.symm
    have h_ne_to_beq : ∀ x y : SymVal,
        (evalSymVal m n io op arg (SymVal.bin .ne x y) != 0#64) = pol →
        (evalSymVal m n io op arg x == evalSymVal m n io op arg y) = !pol := by
      intro x y hx
      simp only [evalSymVal, evalScalarBinOp] at hx
      cases he : (evalSymVal m n io op arg x == evalSymVal m n io op arg y) <;>
        simp [bne, he] at hx <;> (subst hx; rfl)
    have h_bne_to_lit : ∀ (a : NvmeAtom) (x : BitVec 64),
        evalAtom m n io op a = (x == 0#64) →
        (x != 0#64) = pol →
        evalNNF m n io op (.lit a (!pol)) = true := by
      intro a x ha hx
      rw [evalNNF, ha]
      cases h0 : (x == 0#64) <;> simp [bne, h0] at hx <;> (subst hx; rfl)
    cases v with
    | const c =>
      simp only [symCondToNNF, evalSymVal] at hcond ⊢
      rw [hcond, beq_self_eq_true]; rfl
    | arg _ => rfl
    | load0 lw a =>
      simp only [symCondToNNF]
      by_cases hph : (SymVal.load0 lw a == symCqPhase) = true
      · have hphEq : SymVal.load0 lw a = symCqPhase := eq_of_beq hph
        simp only [hph, ↓reduceIte]
        rw [hphEq] at hcond
        exact h_bne_to_lit .cqPhaseIs0 (readU64 m (n + 24#64)) rfl hcond
      · simp [hph, evalNNF]
    | ite c t e =>
      simp only [symCondToNNF]
      simp only [evalSymVal] at hcond
      cases hc : (evalSymVal m n io op arg c != 0#64) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hcond
      · -- c is false, ite evaluates to e
        by_cases ht0 : (t == .const 0#64) = true
        · simp only [ht0, ↓reduceIte]
          cases pol
          · simp only [Bool.false_eq_true, ↓reduceIte, evalNNF, Bool.or_eq_true]; exact Or.inr (ih false e hcond)
          · simp only [↓reduceIte, evalNNF, Bool.and_eq_true]; exact ⟨ih false c hc, ih true e hcond⟩
        simp only [ht0, Bool.false_eq_true, ↓reduceIte]
        by_cases he0 : (e == .const 0#64) = true
        · simp only [he0, ↓reduceIte]
          have heEq : e = .const 0#64 := eq_of_beq he0
          subst heEq; simp [evalSymVal] at hcond; subst hcond
          simp only [Bool.false_eq_true, ↓reduceIte, evalNNF, Bool.or_eq_true]; exact Or.inl (ih false c hc)
        simp only [he0, Bool.false_eq_true, ↓reduceIte]
        by_cases ht1 : (t == .const 1#64) = true
        · simp only [ht1, ↓reduceIte]
          cases pol
          · simp only [Bool.false_eq_true, ↓reduceIte, evalNNF, Bool.and_eq_true]; exact ⟨ih false c hc, ih false e hcond⟩
          · simp only [↓reduceIte, evalNNF, Bool.or_eq_true]; exact Or.inr (ih true e hcond)
        simp only [ht1, Bool.false_eq_true, ↓reduceIte]
        by_cases he1 : (e == .const 1#64) = true
        · simp only [he1, ↓reduceIte]
          have heEq : e = .const 1#64 := eq_of_beq he1
          subst heEq; simp [evalSymVal] at hcond; subst hcond
          simp only [↓reduceIte, evalNNF, Bool.or_eq_true]; exact Or.inl (ih false c hc)
        simp only [he1, Bool.false_eq_true, ↓reduceIte]; rfl
      · -- c is true, ite evaluates to t
        by_cases ht0 : (t == .const 0#64) = true
        · simp only [ht0, ↓reduceIte]
          have htEq : t = .const 0#64 := eq_of_beq ht0
          subst htEq; simp [evalSymVal] at hcond; subst hcond
          simp only [Bool.false_eq_true, ↓reduceIte, evalNNF, Bool.or_eq_true]; exact Or.inl (ih true c hc)
        simp only [ht0, Bool.false_eq_true, ↓reduceIte]
        by_cases he0 : (e == .const 0#64) = true
        · simp only [he0, ↓reduceIte]
          cases pol
          · simp only [Bool.false_eq_true, ↓reduceIte, evalNNF, Bool.or_eq_true]; exact Or.inr (ih false t hcond)
          · simp only [↓reduceIte, evalNNF, Bool.and_eq_true]; exact ⟨ih true c hc, ih true t hcond⟩
        simp only [he0, Bool.false_eq_true, ↓reduceIte]
        by_cases ht1 : (t == .const 1#64) = true
        · simp only [ht1, ↓reduceIte]
          have htEq : t = .const 1#64 := eq_of_beq ht1
          subst htEq; simp [evalSymVal] at hcond; subst hcond
          simp only [↓reduceIte, evalNNF, Bool.or_eq_true]; exact Or.inl (ih true c hc)
        simp only [ht1, Bool.false_eq_true, ↓reduceIte]
        by_cases he1 : (e == .const 1#64) = true
        · simp only [he1, ↓reduceIte]
          cases pol
          · simp only [Bool.false_eq_true, ↓reduceIte, evalNNF, Bool.and_eq_true]; exact ⟨ih true c hc, ih false t hcond⟩
          · simp only [↓reduceIte, evalNNF, Bool.or_eq_true]; exact Or.inr (ih true t hcond)
        simp only [he1, Bool.false_eq_true, ↓reduceIte]; rfl
    | bin bop l r =>
      cases bop with
      | band =>
        simp only [symCondToNNF]
        simp only [evalSymVal, evalScalarBinOp] at hcond
        by_cases hprp : (l == symPrp1 && r == .const 4095#64) = true
        · simp only [hprp, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at hprp; rcases hprp with ⟨rfl, rfl⟩
          simp only [symPrp1, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth] at hcond
          exact h_bne_to_lit .prpAligned _ rfl hcond
        simp only [hprp, Bool.false_eq_true, ↓reduceIte]
        by_cases hsf : (l == symCStat && r == .const 0xFFFE#64) = true
        · simp only [hsf, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at hsf; rcases hsf with ⟨rfl, rfl⟩
          simp only [evalSymVal, evalSymVal_cStat_eq] at hcond
          exact h_bne_to_lit .sfZero _ rfl hcond
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        cases pol
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases h01 : (isBool01 l && isBool01 r) = true
          · simp only [h01, ↓reduceIte, evalNNF, Bool.or_eq_true]
            simp only [Bool.and_eq_true] at h01
            rcases isBool01_sound m n io op arg l h01.1 with hl0 | hl1
            · exact Or.inl (ih false l (by rw [hl0]; decide))
            · rcases isBool01_sound m n io op arg r h01.2 with hr0 | hr1
              · exact Or.inr (ih false r (by rw [hr0]; decide))
              · rw [hl1, hr1] at hcond; exact absurd hcond (by decide)
          · simp only [h01, Bool.false_eq_true, ↓reduceIte, evalNNF]
        · simp only [↓reduceIte, evalNNF, Bool.and_eq_true]
          have hne : (evalSymVal m n io op arg l &&& evalSymVal m n io op arg r) ≠ 0#64 :=
            bne_iff_ne.mp hcond
          have hl : (evalSymVal m n io op arg l != 0#64) = true :=
            bne_iff_ne.mpr (fun h0 => hne (by rw [h0]; exact BitVec.zero_and))
          have hr : (evalSymVal m n io op arg r != 0#64) = true :=
            bne_iff_ne.mpr (fun h0 => hne (by rw [h0]; exact BitVec.and_zero))
          exact ⟨ih true l hl, ih true r hr⟩
      | bor =>
        simp only [symCondToNNF]
        simp only [evalSymVal, evalScalarBinOp] at hcond
        cases pol
        · simp only [Bool.false_eq_true, ↓reduceIte, evalNNF, Bool.and_eq_true]
          have hor0 : (evalSymVal m n io op arg l ||| evalSymVal m n io op arg r) = 0#64 := by
            cases h : (evalSymVal m n io op arg l ||| evalSymVal m n io op arg r == 0#64) with
            | true => exact eq_of_beq h
            | false => simp [bne, h] at hcond
          have hl0 : evalSymVal m n io op arg l = 0#64 := by
            ext i hi
            have := congrArg (fun x : BitVec 64 => x[i]) hor0
            simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at this
            simpa using this.1
          have hr0 : evalSymVal m n io op arg r = 0#64 := by
            ext i hi
            have := congrArg (fun x : BitVec 64 => x[i]) hor0
            simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at this
            simpa using this.2
          exact ⟨ih false l (by rw [hl0]; decide), ih false r (by rw [hr0]; decide)⟩
        · simp only [↓reduceIte, evalNNF, Bool.or_eq_true]
          have hne : (evalSymVal m n io op arg l ||| evalSymVal m n io op arg r) ≠ 0#64 :=
            bne_iff_ne.mp hcond
          by_cases hl0 : evalSymVal m n io op arg l = 0#64
          · have hr : (evalSymVal m n io op arg r != 0#64) = true :=
              bne_iff_ne.mpr (fun hr0 => hne (by rw [hl0, hr0]; decide))
            exact Or.inr (ih true r hr)
          · exact Or.inl (ih true l (bne_iff_ne.mpr hl0))
      | bxor =>
        simp only [symCondToNNF]
        simp only [evalSymVal, evalScalarBinOp] at hcond
        by_cases h1 : (r == .const 1#64 && isBool01 l) = true
        · simp only [h1, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨rfl, h01⟩
          simp only [evalSymVal] at hcond
          rcases isBool01_sound m n io op arg l h01 with hl0 | hl1
          · rw [hl0] at hcond
            have hp : pol = true := by rw [← hcond]; decide
            subst hp; exact ih false l (by rw [hl0]; decide)
          · rw [hl1] at hcond
            have hp : pol = false := by rw [← hcond]; decide
            subst hp; exact ih true l (by rw [hl1]; decide)
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (l == .const 1#64 && isBool01 r) = true
        · simp only [h2, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at h2; rcases h2 with ⟨rfl, h01⟩
          simp only [evalSymVal] at hcond
          rcases isBool01_sound m n io op arg r h01 with hr0 | hr1
          · rw [hr0] at hcond
            have hp : pol = true := by rw [← hcond]; decide
            subst hp; exact ih false r (by rw [hr0]; decide)
          · rw [hr1] at hcond
            have hp : pol = false := by rw [← hcond]; decide
            subst hp; exact ih true r (by rw [hr1]; decide)
        simp only [h2, Bool.false_eq_true, ↓reduceIte]; rfl
      | sub =>
        simp only [symCondToNNF]
        simp only [evalSymVal, evalScalarBinOp] at hcond
        by_cases h1 : (l == .const 1#64 && isBool01 r) = true
        · simp only [h1, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨rfl, h01⟩
          simp only [evalSymVal] at hcond
          rcases isBool01_sound m n io op arg r h01 with hr0 | hr1
          · rw [hr0] at hcond
            have hp : pol = true := by rw [← hcond]; decide
            subst hp; exact ih false r (by rw [hr0]; decide)
          · rw [hr1] at hcond
            have hp : pol = false := by rw [← hcond]; decide
            subst hp; exact ih true r (by rw [hr1]; decide)
        simp only [h1, Bool.false_eq_true, ↓reduceIte]; rfl
      | shl =>
        simp only [symCondToNNF]
        simp only [evalSymVal, evalScalarBinOp] at hcond
        by_cases h1 : (l == symPrp1 && r == .const 52#64) = true
        · simp only [h1, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨rfl, rfl⟩
          have hsh52 : (52#64 : BitVec 64).toNat % 64 = 52 := rfl
          simp only [symPrp1, evalSymVal, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth, hsh52] at hcond
          exact h_bne_to_lit .prpAligned _ (by rw [evalAtom, ← bv64_prp_shl52_eq_and4095]) hcond
        simp only [h1, Bool.false_eq_true, ↓reduceIte]; rfl
      | shr =>
        simp only [symCondToNNF]
        simp only [evalSymVal, evalScalarBinOp] at hcond
        by_cases h1 : (l == symCStat && r == .const 1#64) = true
        · simp only [h1, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with ⟨rfl, rfl⟩
          have hsh1 : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
          simp only [evalSymVal, evalSymVal_cStat_eq, hsh1] at hcond
          exact h_bne_to_lit .sfZero _ (by rw [evalAtom, nvmeV2SfZeroB, ← bv64_u16_shr1_eq_andFFFE]) hcond
        simp only [h1, Bool.false_eq_true, ↓reduceIte]; rfl
      | eq =>
        have hbeq := h_eq_to_beq l r hcond
        have hEqZeroCase : ∀ x : SymVal,
            (evalSymVal m n io op arg x == 0#64) = pol →
            evalNNF m n io op
              (match matchEqAtom pol x (.const 0#64) with
               | .tt =>
                 match x with
                 | .bin .bxor a b => matchEqAtom pol a b
                 | .bin .sub a b => matchEqAtom pol a b
                 | _ => symCondToNNF fuel (!pol) x
               | p => p) = true := by
          intro x hx
          have hme := matchEqAtom_sound m n io op arg pol x (.const 0#64) hx
          cases hm : matchEqAtom pol x (.const 0#64) with
          | ff | lit _ _ | and _ _ | or _ _ => rw [hm] at hme; exact hme
          | tt =>
            cases x with
            | bin op' a b =>
              cases op' with
              | bxor =>
                have hxb : (evalSymVal m n io op arg a == evalSymVal m n io op arg b) = pol := by
                  rw [← bv64_xor_eq_zero_iff]; exact hx
                exact matchEqAtom_sound m n io op arg pol a b hxb
              | sub =>
                have hsb : (evalSymVal m n io op arg a == evalSymVal m n io op arg b) = pol := by
                  rw [← bv64_sub_eq_zero_iff]; exact hx
                exact matchEqAtom_sound m n io op arg pol a b hsb
              | add | mul | band | bor | shl | shr | eq | ne | ult | ule | slt | sle =>
                exact ih (!pol) _ (by rw [bne, hx])
            | const _ | arg _ | load0 _ _ | ite _ _ _ =>
              exact ih (!pol) _ (by rw [bne, hx])
        have hEqOneCase : ∀ x : SymVal,
            (evalSymVal m n io op arg x == 1#64) = pol →
            evalNNF m n io op
              (match matchEqAtom pol x (.const 1#64) with
               | .tt => if isBool01 x then symCondToNNF fuel pol x else .tt
               | p => p) = true := by
          intro x hx
          have hme := matchEqAtom_sound m n io op arg pol x (.const 1#64) hx
          cases hm : matchEqAtom pol x (.const 1#64) with
          | ff | lit _ _ | and _ _ | or _ _ => rw [hm] at hme; exact hme
          | tt =>
            by_cases h01 : isBool01 x = true
            · simp only [h01, ↓reduceIte]
              have hne0 : (evalSymVal m n io op arg x != 0#64) = pol := by
                rcases isBool01_sound m n io op arg x h01 with hx0 | hx1
                · rw [hx0] at hx ⊢; simpa using hx
                · rw [hx1] at hx ⊢; simpa using hx
              exact ih pol x hne0
            · simp [h01, evalNNF]
        simp only [symCondToNNF]
        by_cases hr0 : (r == .const 0#64) = true
        · simp only [hr0, ↓reduceIte]; have hrEq := eq_of_beq hr0; subst hrEq; exact hEqZeroCase l hbeq
        simp only [hr0, Bool.false_eq_true, ↓reduceIte]
        by_cases hl0 : (l == .const 0#64) = true
        · simp only [hl0, ↓reduceIte]; have hlEq := eq_of_beq hl0; subst hlEq
          rw [bv64_beq_comm] at hbeq; exact hEqZeroCase r hbeq
        simp only [hl0, Bool.false_eq_true, ↓reduceIte]
        by_cases hr1 : (r == .const 1#64) = true
        · simp only [hr1, ↓reduceIte]; have hrEq := eq_of_beq hr1; subst hrEq; exact hEqOneCase l hbeq
        simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hl1 : (l == .const 1#64) = true
        · simp only [hl1, ↓reduceIte]; have hlEq := eq_of_beq hl1; subst hlEq
          rw [bv64_beq_comm] at hbeq; exact hEqOneCase r hbeq
        simp only [hl1, Bool.false_eq_true, ↓reduceIte]
        exact matchEqAtom_sound m n io op arg pol l r hbeq
      | ne =>
        have hbeq := h_ne_to_beq l r hcond
        have hNeZeroCase : ∀ x : SymVal,
            (evalSymVal m n io op arg x == 0#64) = !pol →
            evalNNF m n io op
              (match matchEqAtom (!pol) x (.const 0#64) with
               | .tt =>
                 match x with
                 | .bin .bxor a b => matchEqAtom (!pol) a b
                 | .bin .sub a b => matchEqAtom (!pol) a b
                 | _ => symCondToNNF fuel pol x
               | p => p) = true := by
          intro x hx
          have hme := matchEqAtom_sound m n io op arg (!pol) x (.const 0#64) hx
          cases hm : matchEqAtom (!pol) x (.const 0#64) with
          | ff | lit _ _ | and _ _ | or _ _ => rw [hm] at hme; exact hme
          | tt =>
            cases x with
            | bin op' a b =>
              cases op' with
              | bxor =>
                have hxb : (evalSymVal m n io op arg a == evalSymVal m n io op arg b) = !pol := by
                  rw [← bv64_xor_eq_zero_iff]; exact hx
                exact matchEqAtom_sound m n io op arg (!pol) a b hxb
              | sub =>
                have hsb : (evalSymVal m n io op arg a == evalSymVal m n io op arg b) = !pol := by
                  rw [← bv64_sub_eq_zero_iff]; exact hx
                exact matchEqAtom_sound m n io op arg (!pol) a b hsb
              | add | mul | band | bor | shl | shr | eq | ne | ult | ule | slt | sle =>
                exact ih pol _ (by rw [bne, hx, Bool.not_not])
            | const _ | arg _ | load0 _ _ | ite _ _ _ =>
              exact ih pol _ (by rw [bne, hx, Bool.not_not])
        have hNeOneCase : ∀ x : SymVal,
            (evalSymVal m n io op arg x == 1#64) = !pol →
            evalNNF m n io op
              (match matchEqAtom (!pol) x (.const 1#64) with
               | .tt => if isBool01 x then symCondToNNF fuel (!pol) x else .tt
               | p => p) = true := by
          intro x hx
          have hme := matchEqAtom_sound m n io op arg (!pol) x (.const 1#64) hx
          cases hm : matchEqAtom (!pol) x (.const 1#64) with
          | ff | lit _ _ | and _ _ | or _ _ => rw [hm] at hme; exact hme
          | tt =>
            by_cases h01 : isBool01 x = true
            · simp only [h01, ↓reduceIte]
              have hne0 : (evalSymVal m n io op arg x != 0#64) = !pol := by
                rcases isBool01_sound m n io op arg x h01 with hx0 | hx1
                · rw [hx0] at hx ⊢; simpa using hx
                · rw [hx1] at hx ⊢; simpa using hx
              exact ih (!pol) x hne0
            · simp [h01, evalNNF]
        simp only [symCondToNNF]
        by_cases hr0 : (r == .const 0#64) = true
        · simp only [hr0, ↓reduceIte]; have hrEq := eq_of_beq hr0; subst hrEq; exact hNeZeroCase l hbeq
        simp only [hr0, Bool.false_eq_true, ↓reduceIte]
        by_cases hl0 : (l == .const 0#64) = true
        · simp only [hl0, ↓reduceIte]; have hlEq := eq_of_beq hl0; subst hlEq
          rw [bv64_beq_comm] at hbeq; exact hNeZeroCase r hbeq
        simp only [hl0, Bool.false_eq_true, ↓reduceIte]
        by_cases hr1 : (r == .const 1#64) = true
        · simp only [hr1, ↓reduceIte]; have hrEq := eq_of_beq hr1; subst hrEq; exact hNeOneCase l hbeq
        simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hl1 : (l == .const 1#64) = true
        · simp only [hl1, ↓reduceIte]; have hlEq := eq_of_beq hl1; subst hlEq
          rw [bv64_beq_comm] at hbeq; exact hNeOneCase r hbeq
        simp only [hl1, Bool.false_eq_true, ↓reduceIte]
        exact matchEqAtom_sound m n io op arg (!pol) l r hbeq
      | ult =>
        simp only [symCondToNNF]
        apply matchUnsignedCmp_sound m n io op arg true pol l r
        simp only [↓reduceIte]
        simp only [evalSymVal, evalScalarBinOp] at hcond
        cases h : BitVec.ult (evalSymVal m n io op arg l) (evalSymVal m n io op arg r) <;>
          simp [h] at hcond <;> exact hcond.symm
      | ule =>
        simp only [symCondToNNF]
        apply matchUnsignedCmp_sound m n io op arg false pol l r
        simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [evalSymVal, evalScalarBinOp] at hcond
        cases h : BitVec.ule (evalSymVal m n io op arg l) (evalSymVal m n io op arg r) <;>
          simp [h] at hcond <;> exact hcond.symm
      | add | mul | slt | sle => rfl

/-- Translate a path's `List SymCond` into implied `NNFProp` hypotheses. -/
def pathCondsToNNF (cs : List SymCond) : List NNFProp :=
  cs.map fun c => symCondToNNF 24 c.isTrue c.expr

private theorem pathCondsToNNF_sound (m : Mem) (n io op arg : BitVec 64)
    (cs : List SymCond) (hcs : evalSymConds m n io op arg cs = true) :
    ∀ h ∈ pathCondsToNNF cs, evalNNF m n io op h = true := by
  intro h hh
  obtain ⟨c, hcMem, rfl⟩ := List.mem_map.mp hh
  have hcSat : ∀ xs : List SymCond, evalSymConds m n io op arg xs = true → c ∈ xs →
      evalSymCond m n io op arg c = true := by
    intro xs hxs hmem
    induction xs with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [evalSymConds, Bool.and_eq_true] at hxs
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact hxs.1
      · exact ih hxs.2 hrest
  have hcEq := eq_of_beq (hcSat cs hcs hcMem)
  exact symCondToNNF_sound m n io op arg 24 c.isTrue c.expr hcEq

/-! ### Canonical Disjoint Write-Set Normalization & Permutation Soundness -/

/-- A write whose address has been parsed to a canonical `CanonAddr`. -/
structure CanonWrite where
  width : StoreWidth
  addr  : CanonAddr
  val   : SymVal
  deriving DecidableEq, Repr

/-- Chronological evaluation of a `List CanonWrite` on top of initial memory `m`. -/
def evalCanonWrites (m : Mem) (n io op arg : BitVec 64) : List CanonWrite → Mem
  | [] => m
  | w :: ws =>
    evalCanonWrites (writeStoreWidth m (evalCanonAddr m n io w.addr) w.width (evalSymVal m n io op arg w.val))
      n io op arg ws

private def evalCanonWritesBase (m0 : Mem) (n io op arg : BitVec 64) : Mem → List CanonWrite → Mem
  | cur, [] => cur
  | cur, w :: ws =>
    evalCanonWritesBase m0 n io op arg
      (writeStoreWidth cur (evalCanonAddr m0 n io w.addr) w.width (evalSymVal m0 n io op arg w.val)) ws

private theorem evalSymMem_eq_fold (m0 : Mem) (n io op arg : BitVec 64)
    (revWs : List SymWrite) (cws : List CanonWrite)
    (hparse : revWs.reverse.mapM (fun w => (parseCanonAddr w.addr).map fun ca =>
      ({ width := w.width, addr := ca, val := w.val } : CanonWrite)) = some cws) :
    evalSymMem m0 n io op arg revWs = evalCanonWritesBase m0 n io op arg m0 cws := by
  have hfold : ∀ (cur : Mem) (xs ys : List CanonWrite),
      evalCanonWritesBase m0 n io op arg cur (xs ++ ys) =
      evalCanonWritesBase m0 n io op arg (evalCanonWritesBase m0 n io op arg cur xs) ys := by
    intro cur xs ys
    induction xs generalizing cur with
    | nil => rfl
    | cons x xs ih => exact ih _
  have hmapM : ∀ (xs : List SymWrite) (cs : List CanonWrite),
      xs.reverse.mapM (fun w => (parseCanonAddr w.addr).map fun ca =>
        ({ width := w.width, addr := ca, val := w.val } : CanonWrite)) = some cs →
      evalSymMem m0 n io op arg xs = evalCanonWritesBase m0 n io op arg m0 cs := by
    intro xs
    induction xs with
    | nil =>
      intro cs h
      simp only [List.reverse_nil, List.mapM_nil, pure, Option.some.injEq] at h
      subst h; rfl
    | cons w ws ih =>
      intro cs h
      rw [List.reverse_cons] at h
      have hmapApp : ∀ (a b : List SymWrite) (res : List CanonWrite),
          (a ++ b).mapM (fun w => (parseCanonAddr w.addr).map fun ca =>
            ({ width := w.width, addr := ca, val := w.val } : CanonWrite)) = some res →
          ∃ ra rb,
            a.mapM (fun w => (parseCanonAddr w.addr).map fun ca =>
              ({ width := w.width, addr := ca, val := w.val } : CanonWrite)) = some ra ∧
            b.mapM (fun w => (parseCanonAddr w.addr).map fun ca =>
              ({ width := w.width, addr := ca, val := w.val } : CanonWrite)) = some rb ∧
            res = ra ++ rb := by
        intro a b
        induction a with
        | nil =>
          intro res hm
          exact ⟨[], res, rfl, hm, rfl⟩
        | cons x xs iha =>
          intro res hm
          simp only [List.cons_append, List.mapM_cons, Bind.bind, Option.bind, pure] at hm ⊢
          cases hx : (parseCanonAddr x.addr).map (fun ca => ({ width := x.width, addr := ca, val := x.val } : CanonWrite)) with
          | none => rw [hx] at hm; cases hm
          | some cx =>
            rw [hx] at hm
            cases hrest : (xs ++ b).mapM (fun w => (parseCanonAddr w.addr).map fun ca =>
                ({ width := w.width, addr := ca, val := w.val } : CanonWrite)) with
            | none => rw [hrest] at hm; cases hm
            | some rrest =>
              rw [hrest] at hm; simp only [Option.some.injEq] at hm; subst hm
              obtain ⟨ra, rb, hra, hrb, hrEq⟩ := iha rrest hrest
              exact ⟨cx :: ra, rb, by rw [hra], hrb, by rw [hrEq]; rfl⟩
      obtain ⟨ra, rb, hra, hrb, rfl⟩ := hmapApp ws.reverse [w] cs h
      simp only [List.mapM_cons, List.mapM_nil, Bind.bind, Option.bind, pure] at hrb
      cases hp : parseCanonAddr w.addr with
      | none => rw [hp] at hrb; cases hrb
      | some ca =>
        rw [hp] at hrb
        simp only [Option.map_some, Option.some.injEq] at hrb; subst hrb
        rw [hfold, ← ih ra hra]
        simp only [evalSymMem, evalCanonWritesBase, parseCanonAddr_sound m0 n io op arg w.addr ca hp]
  exact hmapM revWs cws hparse

/-- Deduplicate overwritten earlier writes when a later write has the exact same `(width, addr)`
and all intervening writes are provably disjoint via `canonSpanDisjoint`. -/
def isOverwrittenLater (w : CanonWrite) : List CanonWrite → Bool
  | [] => false
  | x :: rest =>
    if x.width == w.width && x.addr == w.addr then true
    else if canonSpanDisjoint w.addr w.width.byteWidth x.addr x.width.byteWidth then
      isOverwrittenLater w rest
    else false

def dedupCanonWrites : List CanonWrite → List CanonWrite
  | [] => []
  | w :: rest =>
    let rest' := dedupCanonWrites rest
    if isOverwrittenLater w rest' then rest' else w :: rest'

private theorem isOverwrittenLater_sound (m0 : Mem) {n io op arg : BitVec 64}
    (hlay : NvmeV2IoLayout n io) (w : CanonWrite) :
    ∀ (cur : Mem) (rest : List CanonWrite),
      isOverwrittenLater w rest = true →
      evalCanonWritesBase m0 n io op arg
        (writeStoreWidth cur (evalCanonAddr m0 n io w.addr) w.width (evalSymVal m0 n io op arg w.val)) rest =
      evalCanonWritesBase m0 n io op arg cur rest := by
  intro cur rest
  induction rest generalizing cur with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    simp only [isOverwrittenLater] at h
    by_cases hsame : (x.width == w.width && x.addr == w.addr) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hsame
      rcases hsame with ⟨hw, ha⟩
      simp only [evalCanonWritesBase, hw, ha, writeStoreWidth_overwrite_same]
    · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hdisj : canonSpanDisjoint w.addr w.width.byteWidth x.addr x.width.byteWidth = true
      · simp only [hdisj, ↓reduceIte] at h
        have hrd := canonSpanDisjoint_sound m0 hlay hdisj
        simp only [evalCanonWritesBase]
        rw [writeStoreWidth_comm_disjoint cur hrd]
        exact ih _ h
      · simp only [hdisj, Bool.false_eq_true, ↓reduceIte] at h

private theorem dedupCanonWrites_sound (m0 : Mem) {n io op arg : BitVec 64}
    (hlay : NvmeV2IoLayout n io) :
    ∀ (ws : List CanonWrite) (cur : Mem),
      evalCanonWritesBase m0 n io op arg cur (dedupCanonWrites ws) =
      evalCanonWritesBase m0 n io op arg cur ws := by
  intro ws
  induction ws with
  | nil => intro _; rfl
  | cons w rest ih =>
    intro cur
    simp only [dedupCanonWrites]
    by_cases hov : isOverwrittenLater w (dedupCanonWrites rest) = true
    · simp only [hov, ↓reduceIte]
      rw [evalCanonWritesBase, ← ih, isOverwrittenLater_sound m0 hlay w cur (dedupCanonWrites rest) hov, ih]
    · simp only [hov, Bool.false_eq_true, ↓reduceIte, evalCanonWritesBase, ih]

/-- Split `u64 0#64` writes on `sqeOff` (for zero-initialized SQEs) and `u64 (nlb - 1)` at `sqeOff 48`
into pairs of `u32` writes so overwrite elimination and field matching work seamlessly! -/
def splitSqeWrite (hyps : List NNFProp) (w : CanonWrite) : List CanonWrite :=
  match w.width, w.addr with
  | .u64, .sqeOff d =>
    if d == 0 || d == 48 then
      if w.val == .const 0#64 then
        [{ width := .u32, addr := .sqeOff d, val := .const 0#64 },
         { width := .u32, addr := .sqeOff (d + 4), val := .const 0#64 }]
      else if d == 48 && w.val == .bin .add symNlb (.const 0xffffffffffffffff#64) &&
              entailsNNF hyps (.and (.lit .nlbGe1 true) (.lit .nlbLe8 true)) then
        [{ width := .u32, addr := .sqeOff 48, val := w.val },
         { width := .u32, addr := .sqeOff 52, val := .const 0#64 }]
      else [w]
    else [w]
  | _, _ => [w]

def splitSqeWrites (hyps : List NNFProp) : List CanonWrite → List CanonWrite
  | [] => []
  | w :: ws => splitSqeWrite hyps w ++ splitSqeWrites hyps ws

private theorem splitSqeWrites_sound (m0 : Mem) (n io op arg : BitVec 64)
    (hyps : List NNFProp) (hhyps : ∀ h ∈ hyps, evalNNF m0 n io op h = true) :
    ∀ (ws : List CanonWrite) (cur : Mem),
      evalCanonWritesBase m0 n io op arg cur (splitSqeWrites hyps ws) =
      evalCanonWritesBase m0 n io op arg cur ws := by
  have hsqe4_bv : ∀ (b : BitVec 64) (d : Nat), d < 60 →
      b + BitVec.ofNat 64 d + 4#64 = b + BitVec.ofNat 64 (d + 4) := by
    intro b d hd
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have h60 : 64 < 2 ^ 64 := by decide
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : d + 4 < 2 ^ 64)]
  have hsqe4 : ∀ d : Nat, d < 60 →
      evalCanonAddr m0 n io (.sqeOff d) + 4#64 = evalCanonAddr m0 n io (.sqeOff (d + 4)) := by
    intro d hd
    exact hsqe4_bv (n + 64#64 + 64#64 * (readU64 m0 (n + 8#64) &&& 15#64)) d hd
  have hhi_bv : ∀ x : BitVec 64, x.toNat < 8 → BitVec.extractLsb' 32 32 x = 0#32 := by
    intro x hx
    unfold BitVec.extractLsb'
    have h232 : 8 < 2 ^ 32 := by decide
    have hshift : x.toNat >>> 32 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (Nat.lt_trans hx h232)
    rw [hshift]
  intro ws
  induction ws with
  | nil => intro _; rfl
  | cons w ws ih =>
    intro cur
    simp only [splitSqeWrites]
    cases hw : w.width with
    | u8 | u16 | u32 =>
      simp only [splitSqeWrite, hw, List.singleton_append, evalCanonWritesBase, ih]
    | u64 =>
      cases ha : w.addr with
      | nvmeOff _ | ioOff _ | cqeOff _ =>
        simp only [splitSqeWrite, hw, ha, List.singleton_append, evalCanonWritesBase, ih]
      | sqeOff d =>
        simp only [splitSqeWrite, hw, ha]
        by_cases hd : (d == 0 || d == 48) = true
        · simp only [hd, ↓reduceIte]
          have hdLt : d < 60 := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hd; rcases hd with rfl | rfl <;> decide
          by_cases hv0 : (w.val == .const 0#64) = true
          · have hvEq : w.val = .const 0#64 := eq_of_beq hv0
            simp only [hv0, ↓reduceIte, List.cons_append, List.nil_append, evalCanonWritesBase]
            rw [ih]
            congr 1
            simp only [hw, ha, hvEq, writeStoreWidth, evalSymVal]
            rw [writeU64_eq_writeU32_pair, hsqe4 d hdLt]; rfl
          · simp only [hv0, Bool.false_eq_true, ↓reduceIte]
            by_cases h48 : (d == 48 && w.val == .bin .add symNlb (.const 0xffffffffffffffff#64) &&
                entailsNNF hyps (.and (.lit .nlbGe1 true) (.lit .nlbLe8 true))) = true
            · simp only [h48, ↓reduceIte, List.cons_append, List.nil_append, evalCanonWritesBase]
              simp only [Bool.and_eq_true, beq_iff_eq] at h48
              rcases h48 with ⟨⟨rfl, hvEq⟩, hent⟩
              have hnlb := entailsNNF_sound m0 n io op hyps _ hent hhyps
              simp only [evalNNF, evalAtom, Bool.and_eq_true, beq_true, BitVec.ule, decide_eq_true_eq,
                show (1#64 : BitVec 64).toNat = 1 from rfl,
                show (8#64 : BitVec 64).toNat = 8 from rfl] at hnlb
              rw [ih]
              congr 1
              simp only [hw, ha, hvEq, writeStoreWidth, evalSymVal, evalScalarBinOp,
                symNlb, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
              rw [writeU64_eq_writeU32_pair]
              have hhi : BitVec.extractLsb' 32 32 (readU64 m0 (io + 56#64) + 0xffffffffffffffff#64) = 0#32 := by
                apply hhi_bv
                have hsub : readU64 m0 (io + 56#64) + 0xffffffffffffffff#64 = readU64 m0 (io + 56#64) - 1#64 := by
                  rw [BitVec.sub_eq_add_neg]; rfl
                rw [hsub, BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 from rfl]
                have hn := (readU64 m0 (io + 56#64)).isLt
                have : 2 ^ 64 - 1 + (readU64 m0 (io + 56#64)).toNat = 2 ^ 64 + ((readU64 m0 (io + 56#64)).toNat - 1) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
              rw [hhi]
              have h52 := hsqe4 48 (by decide)
              simp only [evalCanonAddr] at h52
              rw [h52]; rfl
            · simp only [h48, Bool.false_eq_true, ↓reduceIte, List.singleton_append, evalCanonWritesBase, ih]
        · simp only [hd, Bool.false_eq_true, ↓reduceIte, List.singleton_append, evalCanonWritesBase, ih]

/-- Remove one write matching `(sw, sa)` with value predicate `pred` from `candWs`, ensuring every
skipped preceding write in `candWs` is provably disjoint from `(sa, sw)` so it commutes to the front! -/
def extractMatchingWrite (sw : StoreWidth) (sa : CanonAddr) (pred : SymVal → Bool) :
    List CanonWrite → Option (List CanonWrite)
  | [] => none
  | c :: rest =>
    if c.width == sw && c.addr == sa && pred c.val then
      some rest
    else if canonSpanDisjoint c.addr c.width.byteWidth sa sw.byteWidth then
      (extractMatchingWrite sw sa pred rest).map (c :: ·)
    else none

private theorem writeStoreWidth_congr_val (sw : StoreWidth) (cur : Mem) (addr v1 v2 : BitVec 64)
    (hv : match sw with
          | .u8  => BitVec.extractLsb' 0 8 v1 = BitVec.extractLsb' 0 8 v2
          | .u16 => BitVec.extractLsb' 0 16 v1 = BitVec.extractLsb' 0 16 v2
          | .u32 => BitVec.extractLsb' 0 32 v1 = BitVec.extractLsb' 0 32 v2
          | .u64 => v1 = v2) :
    writeStoreWidth cur addr sw v1 = writeStoreWidth cur addr sw v2 := by
  cases sw <;> simp only [writeStoreWidth] at hv ⊢ <;> rw [hv]

private theorem extractMatchingWrite_sound (m0 : Mem) {n io op arg : BitVec 64}
    (hlay : NvmeV2IoLayout n io)
    (sw : StoreWidth) (sa : CanonAddr) (specVal : BitVec 64)
    (pred : SymVal → Bool)
    (hpred : ∀ v : SymVal, pred v = true →
      match sw with
      | .u8  => BitVec.extractLsb' 0 8 (evalSymVal m0 n io op arg v) = BitVec.extractLsb' 0 8 specVal
      | .u16 => BitVec.extractLsb' 0 16 (evalSymVal m0 n io op arg v) = BitVec.extractLsb' 0 16 specVal
      | .u32 => BitVec.extractLsb' 0 32 (evalSymVal m0 n io op arg v) = BitVec.extractLsb' 0 32 specVal
      | .u64 => evalSymVal m0 n io op arg v = specVal) :
    ∀ (candWs rem : List CanonWrite) (cur : Mem),
      extractMatchingWrite sw sa pred candWs = some rem →
      evalCanonWritesBase m0 n io op arg cur candWs =
      evalCanonWritesBase m0 n io op arg
        (writeStoreWidth cur (evalCanonAddr m0 n io sa) sw specVal) rem := by
  intro candWs
  induction candWs with
  | nil => intro _ _ h; cases h
  | cons c rest ih =>
    intro rem cur h
    simp only [extractMatchingWrite] at h
    by_cases hm : (c.width == sw && c.addr == sa && pred c.val) = true
    · simp only [hm, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      rcases hm with ⟨⟨hw, ha⟩, hp⟩
      simp only [evalCanonWritesBase, hw, ha]
      rw [writeStoreWidth_congr_val sw cur (evalCanonAddr m0 n io sa) (evalSymVal m0 n io op arg c.val) specVal (hpred c.val hp)]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hdisj : canonSpanDisjoint c.addr c.width.byteWidth sa sw.byteWidth = true
      · simp only [hdisj, ↓reduceIte] at h
        cases he : extractMatchingWrite sw sa pred rest with
        | none => rw [he] at h; cases h
        | some r' =>
          rw [he] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hrd := canonSpanDisjoint_sound m0 hlay hdisj
          simp only [evalCanonWritesBase]
          rw [ih r' _ he, writeStoreWidth_comm_disjoint cur hrd]
      · simp only [hdisj, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-! ### Value Equivalence Checkers for `SubmitAccept` & `PollConsume` -/

/-- Check if `v` equals `(base + 1) & 15` (ring-16 increment), allowing conditional wrap
when `wrapAtom` is decided by `hyps`. -/
def isRing16IncVal (hyps : List NNFProp) (baseSym : SymVal) (wrapAtom : NvmeAtom) (v : SymVal) : Bool :=
  let canon := SymVal.bin .band (.bin .add baseSym (.const 1#64)) (.const 15#64)
  let alt1  := SymVal.bin .band (.bin .add (.bin .band baseSym (.const 15#64)) (.const 1#64)) (.const 15#64)
  let nowrap := SymVal.bin .add (.bin .band baseSym (.const 15#64)) (.const 1#64)
  (v == canon) || (v == alt1) ||
  (v == .const 0#64 && entailsNNF hyps (.lit wrapAtom true)) ||
  (v == nowrap && entailsNNF hyps (.lit wrapAtom false))

private theorem isRing16IncVal_sound (m : Mem) (n io op arg : BitVec 64)
    (hyps : List NNFProp) (hhyps : ∀ h ∈ hyps, evalNNF m n io op h = true)
    (baseSym : SymVal) (wrapAtom : NvmeAtom)
    (hwrap : evalAtom m n io op wrapAtom = (((evalSymVal m n io op arg baseSym + 1#64) &&& 15#64) == 0#64))
    (v : SymVal) (hv : isRing16IncVal hyps baseSym wrapAtom v = true) :
    evalSymVal m n io op arg v = (evalSymVal m n io op arg baseSym + 1#64) &&& 15#64 := by
  unfold isRing16IncVal at hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with (((rfl | rfl) | ⟨rfl, hent⟩) | ⟨rfl, hent⟩)
  · rfl
  · simp only [evalSymVal, evalScalarBinOp]; exact bv64_ring16_inc _
  · have hw := entailsNNF_sound m n io op hyps _ hent hhyps
    simp only [evalNNF, hwrap, beq_true] at hw
    exact (eq_of_beq hw).symm
  · have hnw := entailsNNF_sound m n io op hyps _ hent hhyps
    simp only [evalNNF, hwrap, beq_false] at hnw
    have hnot15 : ((evalSymVal m n io op arg baseSym &&& 15#64) == 15#64) = false := by
      rw [← bv64_ring16_wrap_iff]
      cases h0 : (((evalSymVal m n io op arg baseSym + 1#64) &&& 15#64) == 0#64) <;> simp [h0] at hnw ⊢
    have hne15 : (evalSymVal m n io op arg baseSym &&& 15#64) ≠ 15#64 := fun h => by rw [h] at hnot15; cases hnot15
    rw [← bv64_ring16_inc]
    simp only [evalSymVal, evalScalarBinOp]
    apply BitVec.eq_of_toNat_eq
    have hm15 : ∀ y : BitVec 64, (y &&& 15#64).toNat = y.toNat % 16 := by
      intro y; rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hlt15 : (evalSymVal m n io op arg baseSym &&& 15#64).toNat < 15 := by
      have hle : (evalSymVal m n io op arg baseSym &&& 15#64).toNat < 16 := by rw [hm15]; omega
      have hneN : (evalSymVal m n io op arg baseSym &&& 15#64).toNat ≠ 15 :=
        fun h => hne15 (BitVec.eq_of_toNat_eq h)
      omega
    rw [hm15, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Check if `v` equals `cdw0 = ((submitted & 0xFFFF) <<< 16) ||| opcode` in low 32 bits
(accepting commuted `|`, `+` under `opcode ≤ 2`, and unmasked `submitted <<< 16`). -/
def isCdw0Val (v : SymVal) : Bool :=
  let cid := SymVal.bin .band symSubmitted (.const 0xFFFF#64)
  let cidHi1 := SymVal.bin .shl cid (.const 16#64)
  let cidHi2 := SymVal.bin .shl symSubmitted (.const 16#64)
  (v == .bin .bor cidHi1 symOpcode) ||
  (v == .bin .bor symOpcode cidHi1) ||
  (v == .bin .bor cidHi2 symOpcode) ||
  (v == .bin .bor symOpcode cidHi2) ||
  (v == .bin .add cidHi1 symOpcode) ||
  (v == .bin .add symOpcode cidHi1)

private theorem isCdw0Val_sound (m : Mem) (n io op arg : BitVec 64)
    (hop : (readU64 m (io + 32#64)).toNat ≤ 2) (v : SymVal) (hv : isCdw0Val v = true) :
    BitVec.extractLsb' 0 32 (evalSymVal m n io op arg v) =
    BitVec.extractLsb' 0 32 (((readU64 m (n + 40#64) &&& 0xFFFF#64) <<< 16) ||| readU64 m (io + 32#64)) := by
  have hsh16 : (16#64 : BitVec 64).toNat % 64 = 16 := rfl
  unfold isCdw0Val at hv
  simp only [Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · rfl
  · simp only [evalSymVal, evalScalarBinOp, symSubmitted, symOpcode, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth, hsh16]
    rw [BitVec.or_comm]
  · simp only [evalSymVal, evalScalarBinOp, symSubmitted, symOpcode, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth, hsh16]
    exact bv64_cdw0_extract32_nomask _ _
  · simp only [evalSymVal, evalScalarBinOp, symSubmitted, symOpcode, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth, hsh16]
    rw [BitVec.or_comm]; exact bv64_cdw0_extract32_nomask _ _
  · simp only [evalSymVal, evalScalarBinOp, symSubmitted, symOpcode, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth, hsh16]
    rw [bv64_cdw0_add_eq_or _ _ hop]
  · simp only [evalSymVal, evalScalarBinOp, symSubmitted, symOpcode, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth, hsh16]
    rw [BitVec.add_comm, bv64_cdw0_add_eq_or _ _ hop]

/-- Recognizer for any sound encoding of the CQ wrap bit `(new_head == 0) ? 1 : 0`. -/
def isCqWrapBitVal (b : SymVal) : Bool :=
  let newHead1 := SymVal.bin .band (.bin .add symCqHead (.const 1#64)) (.const 15#64)
  let newHead2 := SymVal.bin .band (.bin .add (.bin .band symCqHead (.const 15#64)) (.const 1#64)) (.const 15#64)
  (b == .bin .eq (.const 0#64) newHead1) ||
  (b == .bin .eq newHead1 (.const 0#64)) ||
  (b == .bin .eq (.const 0#64) newHead2) ||
  (b == .bin .eq newHead2 (.const 0#64)) ||
  (b == .bin .eq (.const 15#64) (.bin .band symCqHead (.const 15#64))) ||
  (b == .bin .eq (.bin .band symCqHead (.const 15#64)) (.const 15#64))

private theorem isCqWrapBitVal_sound (m : Mem) (n io op arg : BitVec 64)
    (b : SymVal) (hb : isCqWrapBitVal b = true) :
    evalSymVal m n io op arg b =
    (if ((readU64 m (n + 16#64) + 1#64) &&& 15#64) == 0#64 then 1#64 else 0#64) := by
  unfold isCqWrapBitVal at hb
  simp only [Bool.or_eq_true, beq_iff_eq] at hb
  rcases hb with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · simp only [evalSymVal, evalScalarBinOp, symCqHead, readLoadWidth]; rw [bv64_beq_comm]
  · simp only [evalSymVal, evalScalarBinOp, symCqHead, readLoadWidth]
  · simp only [evalSymVal, evalScalarBinOp, symCqHead, readLoadWidth]; rw [bv64_beq_comm, bv64_ring16_inc]
  · simp only [evalSymVal, evalScalarBinOp, symCqHead, readLoadWidth]; rw [bv64_ring16_inc]
  · simp only [evalSymVal, evalScalarBinOp, symCqHead, readLoadWidth]; rw [bv64_beq_comm, ← bv64_ring16_wrap_iff]
  · simp only [evalSymVal, evalScalarBinOp, symCqHead, readLoadWidth]; rw [← bv64_ring16_wrap_iff]

/-- Recognizer for `cq_phase ^^^ 1#64` (guarded strictly by `h_phase : cq_phase ∈ {0, 1}`). -/
def isFlippedPhaseVal (hyps : List NNFProp) (v : SymVal) : Bool :=
  (v == .bin .bxor (.const 1#64) symCqPhase) ||
  (v == .bin .bxor symCqPhase (.const 1#64)) ||
  (v == .bin .sub (.const 1#64) symCqPhase) ||
  (v == .bin .band (.bin .add symCqPhase (.const 1#64)) (.const 1#64)) ||
  (v == .bin .eq (.const 0#64) symCqPhase) ||
  (v == .bin .eq symCqPhase (.const 0#64)) ||
  (v == .bin .ne (.const 1#64) symCqPhase) ||
  (v == .bin .ne symCqPhase (.const 1#64)) ||
  (v == .const 1#64 && entailsNNF hyps (.lit .cqPhaseIs0 true)) ||
  (v == .const 0#64 && entailsNNF hyps (.lit .cqPhaseIs0 false))

private theorem isFlippedPhaseVal_sound (m : Mem) (n io op arg : BitVec 64)
    (h_phase : readU64 m (n + 24#64) = 0#64 ∨ readU64 m (n + 24#64) = 1#64)
    (hyps : List NNFProp) (hhyps : ∀ h ∈ hyps, evalNNF m n io op h = true)
    (v : SymVal) (hv : isFlippedPhaseVal hyps v = true) :
    evalSymVal m n io op arg v = readU64 m (n + 24#64) ^^^ 1#64 := by
  unfold isFlippedPhaseVal at hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with (((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | ⟨rfl, h0⟩) | ⟨rfl, h1⟩)
  · simp only [evalSymVal, evalScalarBinOp, symCqPhase, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
    exact BitVec.xor_comm _ _
  · rfl
  · simp only [evalSymVal, evalScalarBinOp, symCqPhase, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
    exact (bv64_phase_xor1_eq_sub1 _ h_phase).symm
  · simp only [evalSymVal, evalScalarBinOp, symCqPhase, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
    exact (bv64_phase_xor1_eq_add1_and1 _ h_phase).symm
  · simp only [evalSymVal, evalScalarBinOp, symCqPhase, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
    rcases h_phase with hp0 | hp1
    · rw [hp0]; decide
    · rw [hp1]; decide
  · simp only [evalSymVal, evalScalarBinOp, symCqPhase, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
    exact (bv64_phase_xor1_eq_is0 _ h_phase).symm
  · simp only [evalSymVal, evalScalarBinOp, symCqPhase, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
    rcases h_phase with hp0 | hp1
    · rw [hp0]; decide
    · rw [hp1]; decide
  · simp only [evalSymVal, evalScalarBinOp, symCqPhase, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
    rcases h_phase with hp0 | hp1
    · rw [hp0]; decide
    · rw [hp1]; decide
  · have hp0 := entailsNNF_sound m n io op hyps _ h0 hhyps
    simp only [evalNNF, evalAtom, beq_true] at hp0
    rw [eq_of_beq hp0]; rfl
  · have hp1 := entailsNNF_sound m n io op hyps _ h1 hhyps
    simp only [evalNNF, evalAtom, beq_false] at hp1
    rcases h_phase with h0 | h1e
    · rw [h0] at hp1; cases hp1
    · rw [h1e]; rfl

/-- Recognizer for unchanged `cq_phase` (guarded strictly by `h_phase : cq_phase ∈ {0, 1}`). -/
def isSamePhaseVal (hyps : List NNFProp) (v : SymVal) : Bool :=
  (v == symCqPhase) ||
  (v == .bin .band symCqPhase (.const 1#64)) ||
  (v == .const 0#64 && entailsNNF hyps (.lit .cqPhaseIs0 true)) ||
  (v == .const 1#64 && entailsNNF hyps (.lit .cqPhaseIs0 false))

private theorem isSamePhaseVal_sound (m : Mem) (n io op arg : BitVec 64)
    (h_phase : readU64 m (n + 24#64) = 0#64 ∨ readU64 m (n + 24#64) = 1#64)
    (hyps : List NNFProp) (hhyps : ∀ h ∈ hyps, evalNNF m n io op h = true)
    (v : SymVal) (hv : isSamePhaseVal hyps v = true) :
    evalSymVal m n io op arg v = readU64 m (n + 24#64) := by
  unfold isSamePhaseVal at hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with (((rfl | rfl) | ⟨rfl, h0⟩) | ⟨rfl, h1⟩)
  · rfl
  · simp only [evalSymVal, evalScalarBinOp, symCqPhase, evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
    rcases h_phase with hp0 | hp1
    · rw [hp0]; decide
    · rw [hp1]; decide
  · have hp0 := entailsNNF_sound m n io op hyps _ h0 hhyps
    simp only [evalNNF, evalAtom, beq_true] at hp0
    exact (eq_of_beq hp0).symm
  · have hp1 := entailsNNF_sound m n io op hyps _ h1 hhyps
    simp only [evalNNF, evalAtom, beq_false] at hp1
    rcases h_phase with h0 | h1e
    · rw [h0] at hp1; cases hp1
    · rw [h1e]; rfl

/-- Check if `v` equals `new_phase = cq_phase ^^^ (if new_head == 0 then 1 else 0)`
STRICTLY guarded by `h_phase : cq_phase = 0#64 ∨ cq_phase = 1#64`!
Supports branchless XOR/add-and1, merged `ite (new_head == 0) (1 - cq_phase) cq_phase`, and path-split branches. -/
def isNewPhaseVal (hyps : List NNFProp) (v : SymVal) : Bool :=
  let isBranchless : Bool :=
    match v with
    | .bin .bxor x y => (x == symCqPhase && isCqWrapBitVal y) || (y == symCqPhase && isCqWrapBitVal x)
    | .bin .band (.bin .add x y) (.const c) =>
      c == 1#64 && ((x == symCqPhase && isCqWrapBitVal y) || (y == symCqPhase && isCqWrapBitVal x))
    | .ite c t e =>
      isCqWrapBitVal c && isFlippedPhaseVal hyps t && isSamePhaseVal hyps e
    | _ => false
  isBranchless ||
  (isFlippedPhaseVal hyps v && entailsNNF hyps (.lit .cqWrap true)) ||
  (isSamePhaseVal hyps v && entailsNNF hyps (.lit .cqWrap false))

private theorem isNewPhaseVal_sound (m : Mem) (n io op arg : BitVec 64)
    (h_phase : readU64 m (n + 24#64) = 0#64 ∨ readU64 m (n + 24#64) = 1#64)
    (hyps : List NNFProp) (hhyps : ∀ h ∈ hyps, evalNNF m n io op h = true)
    (v : SymVal) (hv : isNewPhaseVal hyps v = true) :
    evalSymVal m n io op arg v =
    readU64 m (n + 24#64) ^^^ (if ((readU64 m (n + 16#64) + 1#64) &&& 15#64) == 0#64 then 1#64 else 0#64) := by
  unfold isNewPhaseVal at hv
  dsimp only at hv
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hv
  rcases hv with (hbr | ⟨hfl, hentW⟩) | ⟨hsm, hentNW⟩
  · cases v with
    | bin bop x y =>
      cases bop with
      | bxor =>
        rcases Bool.or_eq_true _ _ |>.mp hbr with h1 | h2
        · have ⟨hx, hy⟩ := Bool.and_eq_true _ _ |>.mp h1
          have hxEq : x = symCqPhase := eq_of_beq hx
          subst hxEq
          simp only [evalSymVal, evalScalarBinOp, isCqWrapBitVal_sound m n io op arg y hy, symCqPhase,
            evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
        · have ⟨hy, hx⟩ := Bool.and_eq_true _ _ |>.mp h2
          have hyEq : y = symCqPhase := eq_of_beq hy
          subst hyEq
          simp only [evalSymVal, evalScalarBinOp, isCqWrapBitVal_sound m n io op arg x hx, symCqPhase,
            evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
          exact BitVec.xor_comm _ _
      | band =>
        cases x with
        | bin bop2 a b =>
          cases bop2 with
          | add =>
            cases y with
            | const c =>
              have ⟨hc1, hpair⟩ := Bool.and_eq_true _ _ |>.mp hbr
              have hcEq : c = 1#64 := eq_of_beq hc1
              subst hcEq
              rcases Bool.or_eq_true _ _ |>.mp hpair with h1 | h2
              · have ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp h1
                have haEq : a = symCqPhase := eq_of_beq ha
                subst haEq
                simp only [evalSymVal, evalScalarBinOp, isCqWrapBitVal_sound m n io op arg b hb, symCqPhase,
                  evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
                exact (bv64_phase_xor_bit_eq_add_and1 _ _ h_phase).symm
              · have ⟨hb, ha⟩ := Bool.and_eq_true _ _ |>.mp h2
                have hbEq : b = symCqPhase := eq_of_beq hb
                subst hbEq
                simp only [evalSymVal, evalScalarBinOp, isCqWrapBitVal_sound m n io op arg a ha, symCqPhase,
                  evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
                rw [BitVec.add_comm]
                exact (bv64_phase_xor_bit_eq_add_and1 _ _ h_phase).symm
            | arg _ | bin _ _ _ | load0 _ _ | ite _ _ _ => cases hbr
          | sub | mul | band | bor | bxor | shl | shr | eq | ne | ult | ule | slt | sle => cases hbr
        | const _ | arg _ | load0 _ _ | ite _ _ _ => cases hbr
      | add | sub | mul | bor | shl | shr | eq | ne | ult | ule | slt | sle => cases hbr
    | ite c t e =>
      simp only [Bool.and_eq_true] at hbr
      rcases hbr with ⟨⟨hc, ht⟩, he⟩
      simp only [evalSymVal, isCqWrapBitVal_sound m n io op arg c hc,
        isFlippedPhaseVal_sound m n io op arg h_phase hyps hhyps t ht,
        isSamePhaseVal_sound m n io op arg h_phase hyps hhyps e he]
      cases (((readU64 m (n + 16#64) + 1#64) &&& 15#64) == 0#64)
      · simp only [Bool.false_eq_true, ↓reduceIte, show (0#64 != 0#64) = false by decide, BitVec.xor_zero]
      · simp only [↓reduceIte, show (1#64 != 0#64) = true by decide]
    | const _ | arg _ | load0 _ _ => cases hbr
  · have hw := entailsNNF_sound m n io op hyps _ hentW hhyps
    simp only [evalNNF, evalAtom, beq_true] at hw
    rw [hw]; simp only [↓reduceIte]
    exact isFlippedPhaseVal_sound m n io op arg h_phase hyps hhyps v hfl
  · have hnw := entailsNNF_sound m n io op hyps _ hentNW hhyps
    simp only [evalNNF, evalAtom, beq_false] at hnw
    have hnwF : (((readU64 m (n + 16#64) + 1#64) &&& 15#64) == 0#64) = false := by
      cases h0 : (((readU64 m (n + 16#64) + 1#64) &&& 15#64) == 0#64)
      · rfl
      · rw [h0] at hnw; cases hnw
    rw [hnwF]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
    exact isSamePhaseVal_sound m n io op arg h_phase hyps hhyps v hsm

/-! ### Complete Memory Equivalence Checkers for `SubmitAccept` (14 writes) & `PollConsume` (6 writes) -/

def parseSymWritesToCanon (revWs : List SymWrite) : Option (List CanonWrite) :=
  revWs.reverse.mapM fun w =>
    (parseCanonAddr w.addr).map fun ca => { width := w.width, addr := ca, val := w.val }

private def optionIsNil {α : Type} : Option (List α) → Bool
  | some [] => true
  | _ => false

private theorem optionIsNil_eq_true {α : Type} (x : Option (List α))
    (h : optionIsNil x = true) : x = some [] := by
  cases x with
  | none => cases h
  | some l =>
    cases l with
    | nil => rfl
    | cons _ _ => cases h

def checkSubmitAcceptMem (hyps : List NNFProp) (revWs : SymMem) : Bool :=
  match parseSymWritesToCanon revWs with
  | none => false
  | some cws0 =>
    let cws := dedupCanonWrites (splitSqeWrites hyps cws0)
    let isZero (v : SymVal) : Bool := v == .const 0#64
    let isNsid (v : SymVal) : Bool := (v == symNsid) || (v == .const 1#64)
    let isPrp1 (v : SymVal) : Bool := v == symPrp1
    let isSlba (v : SymVal) : Bool := v == symSlba
    let isCdw12 (v : SymVal) : Bool :=
      (v == .bin .add symNlb (.const 0xffffffffffffffff#64)) || (v == .bin .sub symNlb (.const 1#64))
    let isNewTail := isRing16IncVal hyps symSqTail .sqWrap
    let isSub1 (v : SymVal) : Bool := v == .bin .add symSubmitted (.const 1#64)
    let isCid (v : SymVal) : Bool := v == .bin .band symSubmitted (.const 0xFFFF#64)
    optionIsNil <| do
      let r ← extractMatchingWrite .u32 (.sqeOff 0)  isCdw0Val cws
      let r ← extractMatchingWrite .u32 (.sqeOff 4)  isNsid    r
      let r ← extractMatchingWrite .u64 (.sqeOff 8)  isZero    r
      let r ← extractMatchingWrite .u64 (.sqeOff 16) isZero    r
      let r ← extractMatchingWrite .u64 (.sqeOff 24) isPrp1    r
      let r ← extractMatchingWrite .u64 (.sqeOff 32) isZero    r
      let r ← extractMatchingWrite .u64 (.sqeOff 40) isSlba    r
      let r ← extractMatchingWrite .u32 (.sqeOff 48) isCdw12   r
      let r ← extractMatchingWrite .u32 (.sqeOff 52) isZero    r
      let r ← extractMatchingWrite .u64 (.sqeOff 56) isZero    r
      let r ← extractMatchingWrite .u64 (.nvmeOff 8) isNewTail r
      let r ← extractMatchingWrite .u64 (.nvmeOff 40) isSub1   r
      let r ← extractMatchingWrite .u64 (.ioOff 104) isCid     r
      let r ← extractMatchingWrite .u64 (.ioOff 112) isNewTail r
      some r

private theorem option_bind_eq_some {α β : Type} (x : Option α) (f : α → Option β) (y : β)
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem checkSubmitAcceptMem_sound (m : Mem) {n io op arg : BitVec 64}
    (hlay : NvmeV2IoLayout n io)
    (hyps : List NNFProp) (hhyps : ∀ h ∈ hyps, evalNNF m n io op h = true)
    (hvalid : NvmeV2ValidSubmit m n io)
    (revWs : SymMem) (hchk : checkSubmitAcceptMem hyps revWs = true) :
    evalSymMem m n io op arg revWs = nvmeV2ExpectedSubmitAcceptMem m n io := by
  unfold checkSubmitAcceptMem at hchk
  cases hp : parseSymWritesToCanon revWs with
  | none => rw [hp] at hchk; cases hchk
  | some cws0 =>
    rw [hp] at hchk
    dsimp only at hchk
    have hsome := optionIsNil_eq_true _ hchk
    obtain ⟨r1, h1, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r2, h2, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r3, h3, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r4, h4, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r5, h5, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r6, h6, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r7, h7, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r8, h8, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r9, h9, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r10, h10, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r11, h11, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r12, h12, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r13, h13, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r14, h14, hnil⟩ := option_bind_eq_some _ _ _ hsome
    injection hnil with hnil; subst hnil
    have hmem0 : evalSymMem m n io op arg revWs =
        evalCanonWritesBase m n io op arg m (dedupCanonWrites (splitSqeWrites hyps cws0)) := by
      rw [evalSymMem_eq_fold m n io op arg revWs cws0 hp,
          dedupCanonWrites_sound m hlay, splitSqeWrites_sound m n io op arg hyps hhyps]
    rw [hmem0]
    have hnsid1 : readU64 m (io + 40#64) = 1#64 := hvalid.2.1
    have hsqWrap : evalAtom m n io op .sqWrap =
        (((evalSymVal m n io op arg symSqTail + 1#64) &&& 15#64) == 0#64) := rfl
    rw [extractMatchingWrite_sound m hlay .u32 (.sqeOff 0)
          (((readU64 m (n + 40#64) &&& 0xFFFF#64) <<< 16) ||| readU64 m (io + 32#64))
          isCdw0Val (fun v hv => isCdw0Val_sound m n io op arg hvalid.1 v hv) _ r1 _ h1]
    rw [extractMatchingWrite_sound m hlay .u32 (.sqeOff 4)
          (readU64 m (io + 40#64)) _
          (fun v hv => by
            simp only [Bool.or_eq_true, beq_iff_eq] at hv
            rcases hv with rfl | rfl
            · rfl
            · rw [hnsid1]; rfl) r1 r2 _ h2]
    rw [extractMatchingWrite_sound m hlay .u64 (.sqeOff 8) 0#64 _
          (fun v hv => by rw [eq_of_beq hv]; rfl) r2 r3 _ h3]
    rw [extractMatchingWrite_sound m hlay .u64 (.sqeOff 16) 0#64 _
          (fun v hv => by rw [eq_of_beq hv]; rfl) r3 r4 _ h4]
    rw [extractMatchingWrite_sound m hlay .u64 (.sqeOff 24) (readU64 m (io + 64#64)) _
          (fun v hv => by rw [eq_of_beq hv]; rfl) r4 r5 _ h5]
    rw [extractMatchingWrite_sound m hlay .u64 (.sqeOff 32) 0#64 _
          (fun v hv => by rw [eq_of_beq hv]; rfl) r5 r6 _ h6]
    rw [extractMatchingWrite_sound m hlay .u64 (.sqeOff 40) (readU64 m (io + 48#64)) _
          (fun v hv => by rw [eq_of_beq hv]; rfl) r6 r7 _ h7]
    rw [extractMatchingWrite_sound m hlay .u32 (.sqeOff 48) (readU64 m (io + 56#64) - 1#64) _
          (fun v hv => by
            simp only [Bool.or_eq_true, beq_iff_eq] at hv
            rcases hv with rfl | rfl
            · simp only [evalSymVal, evalScalarBinOp, symNlb,
                evalSymVal_canonAddrToSymVal, evalCanonAddr, readLoadWidth]
              apply congrArg (BitVec.extractLsb' 0 32)
              rw [BitVec.sub_eq_add_neg]; rfl
            · rfl) r7 r8 _ h8]
    rw [extractMatchingWrite_sound m hlay .u32 (.sqeOff 52) 0#64 _
          (fun v hv => by rw [eq_of_beq hv]; rfl) r8 r9 _ h9]
    rw [extractMatchingWrite_sound m hlay .u64 (.sqeOff 56) 0#64 _
          (fun v hv => by rw [eq_of_beq hv]; rfl) r9 r10 _ h10]
    rw [extractMatchingWrite_sound m hlay .u64 (.nvmeOff 8) ((readU64 m (n + 8#64) + 1#64) &&& 15#64) _
          (fun v hv => isRing16IncVal_sound m n io op arg hyps hhyps symSqTail .sqWrap hsqWrap v hv) r10 r11 _ h11]
    rw [extractMatchingWrite_sound m hlay .u64 (.nvmeOff 40) (readU64 m (n + 40#64) + 1#64) _
          (fun v hv => by rw [eq_of_beq hv]; rfl) r11 r12 _ h12]
    rw [extractMatchingWrite_sound m hlay .u64 (.ioOff 104) (readU64 m (n + 40#64) &&& 0xFFFF#64) _
          (fun v hv => by rw [eq_of_beq hv]; rfl) r12 r13 _ h13]
    rw [extractMatchingWrite_sound m hlay .u64 (.ioOff 112) ((readU64 m (n + 8#64) + 1#64) &&& 15#64) _
          (fun v hv => isRing16IncVal_sound m n io op arg hyps hhyps symSqTail .sqWrap hsqWrap v hv) r13 [] _ h14]
    simp only [evalCanonWritesBase, evalCanonAddr, writeStoreWidth,
      nvmeV2ExpectedSubmitAcceptMem, BitVec.add_zero]
    rfl

def checkPollConsumeMem (hyps : List NNFProp) (revWs : SymMem) : Bool :=
  match parseSymWritesToCanon revWs with
  | none => false
  | some cws0 =>
    let cws := dedupCanonWrites cws0
    let isNewHead := isRing16IncVal hyps symCqHead .cqWrap
    let isNewPhase := isNewPhaseVal hyps
    let isCmp1 (v : SymVal) : Bool := v == .bin .add symCompleted (.const 1#64)
    let isCCid (v : SymVal) : Bool := v == symCCid
    optionIsNil <| do
      let r ← extractMatchingWrite .u64 (.nvmeOff 16) isNewHead  cws
      let r ← extractMatchingWrite .u64 (.nvmeOff 24) isNewPhase r
      let r ← extractMatchingWrite .u64 (.nvmeOff 48) isCmp1     r
      let r ← extractMatchingWrite .u64 (.ioOff 96)   isCCid     r
      let r ← extractMatchingWrite .u64 (.ioOff 104)  isNewHead  r
      let r ← extractMatchingWrite .u64 (.ioOff 112)  isNewPhase r
      some r

private theorem checkPollConsumeMem_sound (m : Mem) {n io op arg : BitVec 64}
    (hlay : NvmeV2IoLayout n io)
    (h_phase : readU64 m (n + 24#64) = 0#64 ∨ readU64 m (n + 24#64) = 1#64)
    (hyps : List NNFProp) (hhyps : ∀ h ∈ hyps, evalNNF m n io op h = true)
    (revWs : SymMem) (hchk : checkPollConsumeMem hyps revWs = true) :
    evalSymMem m n io op arg revWs = nvmeV2ExpectedPollConsumeMem m n io := by
  unfold checkPollConsumeMem at hchk
  cases hp : parseSymWritesToCanon revWs with
  | none => rw [hp] at hchk; cases hchk
  | some cws0 =>
    rw [hp] at hchk
    dsimp only at hchk
    have hsome := optionIsNil_eq_true _ hchk
    obtain ⟨r1, h1, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r2, h2, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r3, h3, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r4, h4, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r5, h5, hsome⟩ := option_bind_eq_some _ _ _ hsome
    obtain ⟨r6, h6, hnil⟩ := option_bind_eq_some _ _ _ hsome
    injection hnil with hnil; subst hnil
    have hmem0 : evalSymMem m n io op arg revWs =
        evalCanonWritesBase m n io op arg m (dedupCanonWrites cws0) := by
      rw [evalSymMem_eq_fold m n io op arg revWs cws0 hp, dedupCanonWrites_sound m hlay]
    rw [hmem0]
    have hcqWrap : evalAtom m n io op .cqWrap =
        (((evalSymVal m n io op arg symCqHead + 1#64) &&& 15#64) == 0#64) := rfl
    let newHead := (readU64 m (n + 16#64) + 1#64) &&& 15#64
    let newPhase := readU64 m (n + 24#64) ^^^ (if newHead == 0#64 then 1#64 else 0#64)
    rw [extractMatchingWrite_sound m hlay .u64 (.nvmeOff 16) newHead _
          (fun v hv => isRing16IncVal_sound m n io op arg hyps hhyps symCqHead .cqWrap hcqWrap v hv) _ r1 _ h1]
    rw [extractMatchingWrite_sound m hlay .u64 (.nvmeOff 24) newPhase _
          (fun v hv => isNewPhaseVal_sound m n io op arg h_phase hyps hhyps v hv) r1 r2 _ h2]
    rw [extractMatchingWrite_sound m hlay .u64 (.nvmeOff 48) (readU64 m (n + 48#64) + 1#64) _
          (fun v hv => by rw [eq_of_beq hv]; rfl) r2 r3 _ h3]
    rw [extractMatchingWrite_sound m hlay .u64 (.ioOff 96)
          (BitVec.zeroExtend 64 (readU16 m (n + 1088#64 + 16#64 * (readU64 m (n + 16#64) &&& 15#64) + 12#64))) _
          (fun v hv => by rw [eq_of_beq hv]; exact evalSymVal_cCid_eq m n io op arg) r3 r4 _ h4]
    rw [extractMatchingWrite_sound m hlay .u64 (.ioOff 104) newHead _
          (fun v hv => isRing16IncVal_sound m n io op arg hyps hhyps symCqHead .cqWrap hcqWrap v hv) r4 r5 _ h5]
    rw [extractMatchingWrite_sound m hlay .u64 (.ioOff 112) newPhase _
          (fun v hv => isNewPhaseVal_sound m n io op arg h_phase hyps hhyps v hv) r5 [] _ h6]
    rfl

/-! ### Top-Level Reflective NVMe v2 Contract Checker & Soundness Theorem -/

/-- Target NNF formula for valid submit (`NvmeV2ValidSubmit`). -/
def validSubmitNNF : NNFProp :=
  .and (.lit .opcodeLe2 true)
    (.and (.lit .nsidEq1 true)
      (.and (.lit .prpAligned true)
        (.and (.lit .nlbGe1 true)
          (.and (.lit .nlbLe8 true)
            (.and (.lit .slbaLeMax true) (.lit .nlbLeRem true))))))

private theorem evalNNF_validSubmitNNF (m : Mem) (n io op : BitVec 64) :
    evalNNF m n io op validSubmitNNF = nvmeV2ValidSubmitB m n io := by
  simp only [validSubmitNNF, evalNNF, evalAtom, nvmeV2ValidSubmitB, beq_true, Bool.and_assoc]

/-- Target NNF formula for all `-95` (`0xffffffffffffffa1`) non-mutating outcomes:
`¬ qsize16 ∨ (¬ op1 ∧ ¬ op2) ∨ (op1 ∧ ¬ ValidSubmit)`. -/
def rcBadCmdTargetNNF : NNFProp :=
  .or (.lit .qsize16 false)
    (.or (.and (.lit .opEq1 false) (.lit .opEq2 false))
      (.and (.lit .opEq1 true) (negNNF validSubmitNNF)))

def rcSubmitFullTargetNNF : NNFProp :=
  .and (.lit .qsize16 true)
    (.and (.lit .opEq1 true)
      (.and validSubmitNNF (.lit .hasSpace false)))

def rcSubmitAcceptTargetNNF : NNFProp :=
  .and (.lit .qsize16 true)
    (.and (.lit .opEq1 true)
      (.and validSubmitNNF (.lit .hasSpace true)))

def rcPollStaleTargetNNF : NNFProp :=
  .and (.lit .qsize16 true)
    (.and (.lit .opEq2 true) (.lit .phaseMatch false))

def rcPollErrorTargetNNF : NNFProp :=
  .and (.lit .qsize16 true)
    (.and (.lit .opEq2 true)
      (.and (.lit .phaseMatch true) (.lit .sfZero false)))

def rcPollOkTargetNNF : NNFProp :=
  .and (.lit .qsize16 true)
    (.and (.lit .opEq2 true)
      (.and (.lit .phaseMatch true) (.lit .sfZero true)))

/-- Leaf path checker against the frozen NVMe v2 behavioral contract
(`nvmeV2FrozenSpecRet`, `nvmeV2FrozenSpecMem`, AND exact executed write-footprint `p.writes = []`
on every rejected/full/stale/bad_qsize/bad_op path!). -/
def checkNvmeV2PathLeaf (p : SymPath) : Bool :=
  let hyps := pathCondsToNNF p.conds
  -- (0) Infeasible path (contradictory path conditions)
  if entailsNNF hyps .ff then true
  -- (1) Non-mutating `-95` (`qsize ≠ 16`, invalid `op`, or `submit_bad_cmd`): MUST have `p.writes = []`!
  else if p.ret == .const 0xffffffffffffffa1#64 && p.writes.isEmpty &&
          entailsNNF hyps rcBadCmdTargetNNF then true
  -- (2) Non-mutating `-97` (`submit_full`): MUST have `p.writes = []`!
  else if p.ret == .const 0xffffffffffffff9f#64 && p.writes.isEmpty &&
          entailsNNF hyps rcSubmitFullTargetNNF then true
  -- (3) Mutating `0` (`submit_accept`): exact 14-field SQE + header + IO memory equality!
  else if p.ret == .const 0#64 &&
          entailsNNF hyps rcSubmitAcceptTargetNNF &&
          checkSubmitAcceptMem hyps p.mem then true
  -- (4) Non-mutating `1` (`poll_stale_cqe`): MUST have `p.writes = []`!
  else if p.ret == .const 1#64 && p.writes.isEmpty &&
          entailsNNF hyps rcPollStaleTargetNNF then true
  -- (5) Mutating `-96` (`poll_error_cqe`): exact 6-field CQ + IO memory equality!
  else if p.ret == .const 0xffffffffffffffa0#64 &&
          entailsNNF hyps rcPollErrorTargetNNF &&
          checkPollConsumeMem hyps p.mem then true
  -- (6) Mutating `0` (`poll_ok_cqe`): exact 6-field CQ + IO memory equality!
  else if p.ret == .const 0#64 &&
          entailsNNF hyps rcPollOkTargetNNF &&
          checkPollConsumeMem hyps p.mem then true
  else false

/-- Split any top-level `.ite` in `p.ret` (produced by flat-flag merging `tryMergeFlagIf`, e.g.
`if sf == 0 then 0 else -96`) into sub-paths before invoking `checkNvmeV2PathLeaf`. -/
def checkNvmeV2PathFuel : Nat → SymPath → Bool
  | 0, _ => false
  | fuel + 1, p =>
    match p.ret with
    | .ite c t e =>
      checkNvmeV2PathFuel fuel { p with conds := { expr := c, isTrue := true } :: p.conds, ret := t } &&
      checkNvmeV2PathFuel fuel { p with conds := { expr := c, isTrue := false } :: p.conds, ret := e }
    | _ => checkNvmeV2PathLeaf p

def checkNvmeV2Path (p : SymPath) : Bool :=
  checkNvmeV2PathFuel 8 p

/-- **Consumer-Owned Reflective NVMe v2 Queue Contract Checker (`checkNvmeV2QueueContract`)**:
Symbolically executes ANY unseen candidate `candProg : StoreWorldProg` from `initSymState` and
verifies EVERY path against the frozen NVMe v2 contract (return value, exact byte-addressed memory,
and zero executed `buf.store` statements on every rejected/full/stale path!).
ZERO syntactic matching against `childProg_3`! -/
def checkNvmeV2QueueContract (candProg : StoreWorldProg) : Bool :=
  match symExecSW candProg initSymState with
  | none => false
  | some paths => paths.all checkNvmeV2Path

private theorem bv64_band_one_eq_zero_or_one (x : BitVec 64) :
    (x &&& 1#64) = 0#64 ∨ (x &&& 1#64) = 1#64 := by
  have hlt : (x &&& 1#64).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hcases : (x &&& 1#64).toNat = 0 ∨ (x &&& 1#64).toNat = 1 := by omega
  rcases hcases with h0 | h1
  · left; exact BitVec.eq_of_toNat_eq h0
  · right; exact BitVec.eq_of_toNat_eq h1

private theorem checkNvmeV2PathLeaf_sound (m : Mem) {n io op arg : BitVec 64}
    (hlay : NvmeV2IoLayout n io)
    (p : SymPath) (hchk : checkNvmeV2PathLeaf p = true)
    (hcond : evalSymConds m n io op arg p.conds = true)
    (hmemEq : p.mem = p.writes.reverse) :
    evalSymVal m n io op arg p.ret = nvmeV2FrozenSpecRet m n io op ∧
    evalSymMem m n io op arg p.mem = nvmeV2FrozenSpecMem m n io op ∧
    (nvmeV2IsNonMutating m n io op → p.writes = []) := by
  have hhyps := pathCondsToNNF_sound m n io op arg p.conds hcond
  have hnilMem : p.writes.isEmpty = true → p.writes = [] ∧ evalSymMem m n io op arg p.mem = m := by
    intro he
    cases hw : p.writes with
    | cons _ _ => rw [hw] at he; cases he
    | nil =>
      rw [hmemEq, hw]; exact ⟨rfl, rfl⟩
  unfold checkNvmeV2PathLeaf at hchk
  dsimp only at hchk
  by_cases h0 : entailsNNF (pathCondsToNNF p.conds) .ff = true
  · exfalso
    have hff := entailsNNF_sound m n io op _ .ff h0 hhyps
    cases hff
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases h1 : (p.ret == .const 0xffffffffffffffa1#64 && p.writes.isEmpty &&
      entailsNNF (pathCondsToNNF p.conds) rcBadCmdTargetNNF) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨⟨hret, hwEmpty⟩, hent⟩
    obtain ⟨hwNil, hmemM⟩ := hnilMem hwEmpty
    have ht := entailsNNF_sound m n io op _ rcBadCmdTargetNNF hent hhyps
    simp only [rcBadCmdTargetNNF, evalNNF, evalNNF_negNNF, evalNNF_validSubmitNNF, evalAtom,
      Bool.or_eq_true, Bool.and_eq_true, beq_true, beq_false, Bool.not_eq_true'] at ht
    refine ⟨?_, ?_, fun _ => hwNil⟩
    · rw [hret]; unfold evalSymVal nvmeV2FrozenSpecRet
      rcases ht with hqF | ⟨ho1F, ho2F⟩ | ⟨ho1T, hvF⟩
      · simp only [hqF, Bool.false_eq_true, ↓reduceIte]
      · by_cases hq : (readU64 m n == 16#64) = true <;> simp only [hq, ho1F, ho2F, Bool.false_eq_true, ↓reduceIte]
      · by_cases hq : (readU64 m n == 16#64) = true <;> simp only [hq, ho1T, hvF, Bool.false_eq_true, ↓reduceIte]
    · rw [hmemM]; unfold nvmeV2FrozenSpecMem
      rcases ht with hqF | ⟨ho1F, ho2F⟩ | ⟨ho1T, hvF⟩
      · simp only [hqF, Bool.false_eq_true, ↓reduceIte]
      · by_cases hq : (readU64 m n == 16#64) = true <;> simp only [hq, ho1F, ho2F, Bool.false_eq_true, ↓reduceIte]
      · by_cases hq : (readU64 m n == 16#64) = true <;> simp only [hq, ho1T, hvF, Bool.false_eq_true, ↓reduceIte]
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases h2 : (p.ret == .const 0xffffffffffffff9f#64 && p.writes.isEmpty &&
      entailsNNF (pathCondsToNNF p.conds) rcSubmitFullTargetNNF) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at h2
    rcases h2 with ⟨⟨hret, hwEmpty⟩, hent⟩
    obtain ⟨hwNil, hmemM⟩ := hnilMem hwEmpty
    have ht := entailsNNF_sound m n io op _ rcSubmitFullTargetNNF hent hhyps
    simp only [rcSubmitFullTargetNNF, evalNNF, evalNNF_validSubmitNNF, evalAtom,
      Bool.and_eq_true, beq_true, beq_false, Bool.not_eq_true'] at ht
    rcases ht with ⟨hqT, ho1T, hvT, hfullF⟩
    refine ⟨?_, ?_, fun _ => hwNil⟩
    · rw [hret]; simp only [evalSymVal, nvmeV2FrozenSpecRet, hqT, ho1T, hvT, hfullF, Bool.false_eq_true, ↓reduceIte]
    · rw [hmemM]; simp only [nvmeV2FrozenSpecMem, hqT, ho1T, hvT, hfullF, Bool.false_eq_true, ↓reduceIte]
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases h3 : (p.ret == .const 0#64 &&
      entailsNNF (pathCondsToNNF p.conds) rcSubmitAcceptTargetNNF &&
      checkSubmitAcceptMem (pathCondsToNNF p.conds) p.mem) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at h3
    rcases h3 with ⟨⟨hret, hent⟩, hmemChk⟩
    have ht := entailsNNF_sound m n io op _ rcSubmitAcceptTargetNNF hent hhyps
    simp only [rcSubmitAcceptTargetNNF, evalNNF, evalNNF_validSubmitNNF, evalAtom,
      Bool.and_eq_true, beq_true] at ht
    rcases ht with ⟨hqT, ho1T, hvT, hspaceT⟩
    have hqEq : readU64 m n = 16#64 := eq_of_beq hqT
    have hop1 : op = 1#64 := eq_of_beq ho1T
    have hvalid : NvmeV2ValidSubmit m n io := (nvmeV2ValidSubmitB_iff m n io).mp hvT
    refine ⟨?_, ?_, ?_⟩
    · rw [hret]; simp only [evalSymVal, nvmeV2FrozenSpecRet, hqT, ho1T, hvT, hspaceT, ↓reduceIte]
    · rw [checkSubmitAcceptMem_sound m hlay _ hhyps hvalid p.mem hmemChk]
      simp only [nvmeV2FrozenSpecMem, hqT, ho1T, hvT, hspaceT, ↓reduceIte]
    · intro hnm
      exfalso
      rcases hnm with hnq | ⟨hne1, _⟩ | ⟨_, hnv⟩ | ⟨_, _, hfull⟩ | ⟨hop2, _⟩
      · exact hnq hqEq
      · exact hne1 hop1
      · exact hnv hvalid
      · unfold NvmeV2Full at hfull
        simp only [BitVec.ult, decide_eq_true_eq, show (16#64 : BitVec 64).toNat = 16 from rfl] at hspaceT
        omega
      · rw [hop1] at hop2; cases hop2
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases h4 : (p.ret == .const 1#64 && p.writes.isEmpty &&
      entailsNNF (pathCondsToNNF p.conds) rcPollStaleTargetNNF) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at h4
    rcases h4 with ⟨⟨hret, hwEmpty⟩, hent⟩
    obtain ⟨hwNil, hmemM⟩ := hnilMem hwEmpty
    have ht := entailsNNF_sound m n io op _ rcPollStaleTargetNNF hent hhyps
    simp only [rcPollStaleTargetNNF, evalNNF, evalAtom,
      Bool.and_eq_true, beq_true, beq_false, Bool.not_eq_true'] at ht
    rcases ht with ⟨hqT, ho2T, hpmF⟩
    have hop1F : (op == 1#64) = false := by rw [eq_of_beq ho2T]; rfl
    refine ⟨?_, ?_, fun _ => hwNil⟩
    · rw [hret]; simp only [evalSymVal, nvmeV2FrozenSpecRet, hqT, hop1F, ho2T, hpmF, Bool.false_eq_true, ↓reduceIte]
    · rw [hmemM]; simp only [nvmeV2FrozenSpecMem, hqT, hop1F, ho2T, hpmF, Bool.false_eq_true, ↓reduceIte]
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases h5 : (p.ret == .const 0xffffffffffffffa0#64 &&
      entailsNNF (pathCondsToNNF p.conds) rcPollErrorTargetNNF &&
      checkPollConsumeMem (pathCondsToNNF p.conds) p.mem) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at h5
    rcases h5 with ⟨⟨hret, hent⟩, hmemChk⟩
    have ht := entailsNNF_sound m n io op _ rcPollErrorTargetNNF hent hhyps
    simp only [rcPollErrorTargetNNF, evalNNF, evalAtom,
      Bool.and_eq_true, beq_true, beq_false, Bool.not_eq_true'] at ht
    rcases ht with ⟨hqT, ho2T, hpmT, hsfF⟩
    have hqEq : readU64 m n = 16#64 := eq_of_beq hqT
    have hop2 : op = 2#64 := eq_of_beq ho2T
    have hop1F : (op == 1#64) = false := by rw [hop2]; rfl
    have h_phase : readU64 m (n + 24#64) = 0#64 ∨ readU64 m (n + 24#64) = 1#64 := by
      rw [← eq_of_beq hpmT]; exact bv64_band_one_eq_zero_or_one _
    refine ⟨?_, ?_, ?_⟩
    · rw [hret]; simp only [evalSymVal, nvmeV2FrozenSpecRet, hqT, hop1F, ho2T, hpmT, hsfF, Bool.false_eq_true, ↓reduceIte]
    · rw [checkPollConsumeMem_sound m hlay h_phase _ hhyps p.mem hmemChk]
      simp only [nvmeV2FrozenSpecMem, hqT, hop1F, ho2T, hpmT, Bool.false_eq_true, ↓reduceIte]
    · intro hnm
      exfalso
      rcases hnm with hnq | ⟨_, hne2⟩ | ⟨hop1, _⟩ | ⟨hop1, _, _⟩ | ⟨_, hnpm⟩
      · exact hnq hqEq
      · exact hne2 hop2
      · rw [hop2] at hop1; cases hop1
      · rw [hop2] at hop1; cases hop1
      · exact hnpm (eq_of_beq hpmT)
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases h6 : (p.ret == .const 0#64 &&
      entailsNNF (pathCondsToNNF p.conds) rcPollOkTargetNNF &&
      checkPollConsumeMem (pathCondsToNNF p.conds) p.mem) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at h6
    rcases h6 with ⟨⟨hret, hent⟩, hmemChk⟩
    have ht := entailsNNF_sound m n io op _ rcPollOkTargetNNF hent hhyps
    simp only [rcPollOkTargetNNF, evalNNF, evalAtom, Bool.and_eq_true, beq_true] at ht
    rcases ht with ⟨hqT, ho2T, hpmT, hsfT⟩
    have hqEq : readU64 m n = 16#64 := eq_of_beq hqT
    have hop2 : op = 2#64 := eq_of_beq ho2T
    have hop1F : (op == 1#64) = false := by rw [hop2]; rfl
    have h_phase : readU64 m (n + 24#64) = 0#64 ∨ readU64 m (n + 24#64) = 1#64 := by
      rw [← eq_of_beq hpmT]; exact bv64_band_one_eq_zero_or_one _
    refine ⟨?_, ?_, ?_⟩
    · rw [hret]; simp only [evalSymVal, nvmeV2FrozenSpecRet, hqT, hop1F, ho2T, hpmT, hsfT, Bool.false_eq_true, ↓reduceIte]
    · rw [checkPollConsumeMem_sound m hlay h_phase _ hhyps p.mem hmemChk]
      simp only [nvmeV2FrozenSpecMem, hqT, hop1F, ho2T, hpmT, Bool.false_eq_true, ↓reduceIte]
    · intro hnm
      exfalso
      rcases hnm with hnq | ⟨_, hne2⟩ | ⟨hop1, _⟩ | ⟨hop1, _, _⟩ | ⟨_, hnpm⟩
      · exact hnq hqEq
      · exact hne2 hop2
      · rw [hop2] at hop1; cases hop1
      · rw [hop2] at hop1; cases hop1
      · exact hnpm (eq_of_beq hpmT)
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at hchk

private theorem checkNvmeV2PathFuel_sound (m : Mem) {n io op arg : BitVec 64}
    (hlay : NvmeV2IoLayout n io) :
    ∀ (fuel : Nat) (p : SymPath),
      checkNvmeV2PathFuel fuel p = true →
      evalSymConds m n io op arg p.conds = true →
      p.mem = p.writes.reverse →
      evalSymVal m n io op arg p.ret = nvmeV2FrozenSpecRet m n io op ∧
      evalSymMem m n io op arg p.mem = nvmeV2FrozenSpecMem m n io op ∧
      (nvmeV2IsNonMutating m n io op → p.writes = []) := by
  intro fuel
  induction fuel with
  | zero => intro _ h _ _; cases h
  | succ fuel ih =>
    intro p hchk hcond hmemEq
    cases hret : p.ret with
    | ite c t e =>
      simp only [checkNvmeV2PathFuel, hret, Bool.and_eq_true] at hchk
      cases hc : (evalSymVal m n io op arg c != 0#64)
      · have hc' : evalSymConds m n io op arg ({ expr := c, isTrue := false } :: p.conds) = true := by
          simp only [evalSymConds, evalSymCond, hc, beq_self_eq_true, hcond]; rfl
        have hr := ih { p with conds := { expr := c, isTrue := false } :: p.conds, ret := e } hchk.2 hc' hmemEq
        simpa only [hret, evalSymVal, hc, Bool.false_eq_true, ↓reduceIte] using hr
      · have hc' : evalSymConds m n io op arg ({ expr := c, isTrue := true } :: p.conds) = true := by
          simp only [evalSymConds, evalSymCond, hc, beq_self_eq_true, hcond]; rfl
        have hr := ih { p with conds := { expr := c, isTrue := true } :: p.conds, ret := t } hchk.1 hc' hmemEq
        simpa only [hret, evalSymVal, hc, ↓reduceIte] using hr
    | const _ | arg _ | bin _ _ _ | load0 _ _ =>
      simp only [checkNvmeV2PathFuel, hret] at hchk
      rw [← hret]
      exact checkNvmeV2PathLeaf_sound m hlay p hchk hcond hmemEq

private theorem checkNvmeV2Path_sound (m : Mem) {n io op arg : BitVec 64}
    (hlay : NvmeV2IoLayout n io)
    (p : SymPath) (hchk : checkNvmeV2Path p = true)
    (hcond : evalSymConds m n io op arg p.conds = true)
    (hmemEq : p.mem = p.writes.reverse) :
    evalSymVal m n io op arg p.ret = nvmeV2FrozenSpecRet m n io op ∧
    evalSymMem m n io op arg p.mem = nvmeV2FrozenSpecMem m n io op ∧
    (nvmeV2IsNonMutating m n io op → p.writes = []) :=
  checkNvmeV2PathFuel_sound m hlay 8 p hchk hcond hmemEq

/-- **Master Reusable Soundness Theorem (`checkNvmeV2QueueContract_sound`)**:
For ANY candidate `candProg : StoreWorldProg`, if the purely decidable consumer checker
`checkNvmeV2QueueContract candProg = true`, then for EVERY concrete `(n, io, op, arg, m)`
satisfying `NvmeV2IoLayout n io` (UNCONDITIONAL across ALL 64-bit `cq_phase` values):
1. `evalStoreWorldProg candProg [] n io op arg m = (nvmeV2FrozenSpecRet m n io op, nvmeV2FrozenSpecMem m n io op)`
   (exact return value AND exact byte-addressed memory & frame preservation across ALL 6+ cases!), AND
2. On EVERY non-mutating case (`qsize ≠ 16`, invalid `op ∉ {1, 2}`, `submit_bad_cmd`, `submit_full`,
   `poll_stale_cqe`), `(evalStoreWorldProgWithLog candProg [] n io op arg m).2.2 = []`
   (ZERO `buf.store` statements execute — ruling out transient store-then-restore!). -/
theorem checkNvmeV2QueueContract_sound (candProg : StoreWorldProg)
    (h_chk : checkNvmeV2QueueContract candProg = true)
    (n io op arg : BitVec 64) (m : Mem)
    (h_layout : NvmeV2IoLayout n io) :
    evalStoreWorldProg candProg [] n io op arg m =
      (nvmeV2FrozenSpecRet m n io op, nvmeV2FrozenSpecMem m n io op) ∧
    (nvmeV2IsNonMutating m n io op →
      (evalStoreWorldProgWithLog candProg [] n io op arg m).2.2 = []) := by
  unfold checkNvmeV2QueueContract at h_chk
  cases hsym : symExecSW candProg initSymState with
  | none => rw [hsym] at h_chk; cases h_chk
  | some paths =>
    rw [hsym] at h_chk
    obtain ⟨p, hpMem, hcond, heval, hlog⟩ := symExecSW_sound candProg paths hsym n io op arg m h_layout
    have hpChk : checkNvmeV2Path p = true := List.all_eq_true.mp h_chk p hpMem
    have hmemEq : p.mem = p.writes.reverse := by
      unfold symExecSW at hsym
      cases hst : symExecStmt candProg.body initSymState with
      | none => rw [hst] at hsym; cases hsym
      | some sts =>
        rw [hst] at hsym; simp only [Option.some.injEq] at hsym; subst hsym
        obtain ⟨st, _, rfl⟩ := List.mem_map.mp hpMem
        simp [List.reverse_reverse]
    obtain ⟨hret, hmem, hwrites⟩ := checkNvmeV2Path_sound m h_layout p hpChk hcond hmemEq
    refine ⟨by rw [heval, hret, hmem], fun hnm => ?_⟩
    rw [hlog, hwrites hnm]; rfl

/-- Bonus inductive invariant: `nvmeV2FrozenSpecMem` preserves `cq_phase ∈ {0, 1}` under `NvmeV2IoLayout`. -/
theorem nvmeV2FrozenSpecMem_preserves_phase (m : Mem) {n io op : BitVec 64}
    (hlay : NvmeV2IoLayout n io)
    (h_phase : readU64 m (n + 24#64) = 0#64 ∨ readU64 m (n + 24#64) = 1#64) :
    readU64 (nvmeV2FrozenSpecMem m n io op) (n + 24#64) = 0#64 ∨
    readU64 (nvmeV2FrozenSpecMem m n io op) (n + 24#64) = 1#64 := by
  have hdisjU64 : ∀ (m1 : Mem) (a : CanonAddr) (v : BitVec 64),
      canonSpanDisjoint (.nvmeOff 24) 8 a 8 = true →
      readU64 (writeU64 m1 (evalCanonAddr m n io a) v) (n + 24#64) = readU64 m1 (n + 24#64) := by
    intro m1 a v hd
    exact readLoadWidth_writeStoreWidth_disjoint (lw := .u64) (sw := .u64) m1 (canonSpanDisjoint_sound m hlay hd)
  have hdisjU32 : ∀ (m1 : Mem) (a : CanonAddr) (v : BitVec 64),
      canonSpanDisjoint (.nvmeOff 24) 8 a 4 = true →
      readU64 (writeU32 m1 (evalCanonAddr m n io a) (BitVec.extractLsb' 0 32 v)) (n + 24#64) = readU64 m1 (n + 24#64) := by
    intro m1 a v hd
    exact readLoadWidth_writeStoreWidth_disjoint (lw := .u64) (sw := .u32) m1 (canonSpanDisjoint_sound m hlay hd)
  unfold nvmeV2FrozenSpecMem
  split
  · split
    · split
      · split
        · have hsubEq : readU64 (nvmeV2ExpectedSubmitAcceptMem m n io) (n + 24#64) = readU64 m (n + 24#64) := by
            unfold nvmeV2ExpectedSubmitAcceptMem
            dsimp only
            refine (hdisjU64 _ (.ioOff 112) _ (by decide)).trans <|
                   (hdisjU64 _ (.ioOff 104) _ (by decide)).trans <|
                   (hdisjU64 _ (.nvmeOff 40) _ (by decide)).trans <|
                   (hdisjU64 _ (.nvmeOff 8) _ (by decide)).trans <|
                   (hdisjU64 _ (.sqeOff 56) _ (by decide)).trans <|
                   (hdisjU32 _ (.sqeOff 52) 0#64 (by decide)).trans <|
                   (hdisjU32 _ (.sqeOff 48) _ (by decide)).trans <|
                   (hdisjU64 _ (.sqeOff 40) _ (by decide)).trans <|
                   (hdisjU64 _ (.sqeOff 32) _ (by decide)).trans <|
                   (hdisjU64 _ (.sqeOff 24) _ (by decide)).trans <|
                   (hdisjU64 _ (.sqeOff 16) _ (by decide)).trans <|
                   (hdisjU64 _ (.sqeOff 8) _ (by decide)).trans <|
                   (hdisjU32 _ (.sqeOff 4) _ (by decide)).trans ?_
            have h0 := hdisjU32 m (.sqeOff 0)
              (((readU64 m (n + 40#64) &&& 0xFFFF#64) <<< 16) ||| readU64 m (io + 32#64)) (by decide)
            simp only [evalCanonAddr, BitVec.add_zero] at h0
            exact h0
          rw [hsubEq]; exact h_phase
        · exact h_phase
      · exact h_phase
    · split
      · split
        · have hpolEq : readU64 (nvmeV2ExpectedPollConsumeMem m n io) (n + 24#64) =
              readU64 m (n + 24#64) ^^^ (if ((readU64 m (n + 16#64) + 1#64) &&& 15#64) == 0#64 then 1#64 else 0#64) := by
            unfold nvmeV2ExpectedPollConsumeMem
            dsimp only
            refine (hdisjU64 _ (.ioOff 112) _ (by decide)).trans <|
                   (hdisjU64 _ (.ioOff 104) _ (by decide)).trans <|
                   (hdisjU64 _ (.ioOff 96) _ (by decide)).trans <|
                   (hdisjU64 _ (.nvmeOff 48) _ (by decide)).trans ?_
            exact readLoadWidth_writeStoreWidth_same _ (n + 24#64) _ .u64 .u64 rfl
          rw [hpolEq]
          cases (((readU64 m (n + 16#64) + 1#64) &&& 15#64) == 0#64)
          · rcases h_phase with hp0 | hp1
            · rw [hp0]; decide
            · rw [hp1]; decide
          · rcases h_phase with hp0 | hp1
            · rw [hp0]; decide
            · rw [hp1]; decide
        · exact h_phase
      · exact h_phase
  · exact h_phase

/-! ============================================================================
    SECTION 5: In-Module Positive & Negative Controls (ZERO Syntactic Matching!)
               - `check_childProg3_ok` (Candidate A passes by `rfl`)
               - `altQueueDemoProg` & `check_altQueueDemo_ok` (structurally rewritten)
               - ALL 6 Buggy Mutants Rejected (`= false` by `rfl`), including
                 transient store-then-restore on `submit_full`!
    ============================================================================ -/

/-- Positive Proof 1: Shipping Candidate A (`childProg_3`) passes `checkNvmeV2QueueContract` by `rfl`! -/
theorem check_childProg3_ok : checkNvmeV2QueueContract childProg_3 = true := rfl

/-- Structurally rewritten NVMe v2 queue implementation (`altQueueDemoProg`), genuinely different
from `childProg_3`:
- Reversed dispatch (`op == 2` POLL before `op == 1` SUBMIT, checking `qsize != 16` via early guard!),
- Flat-flag (`let mut ok = 1; if !cond { ok = 0 }`) + reordered validation guards,
- `(nlb - 1) < 8` instead of `1 <= nlb && nlb <= 8`,
- `opcode < 3` instead of `opcode <= 2`,
- Overflow-checked `slba <= slba + nlb && slba + nlb <= max_lba` instead of `nlb <= max_lba - slba`,
- `mul 64` and `mul 16` instead of `shl 6` / `shl 4` + mask,
- `(sq_tail & 15) + 1` masked by `15`,
- Reordered SQE + header + IO stores (`io[112]`, `io[104]`, `nvme[40]`, `nvme[8]`, then SQE backwards!),
- `if new_head == 0 then 1 - cq_phase else cq_phase` (exercising precondition-guarded `h_phase`!),
- `c_stat >> 1 == 0` instead of `c_stat & 0xFFFE == 0`,
- Extra dead temporary computations! -/
def altQueueDemoProg : StoreWorldProg where
  numSlots := 75
  frameBytes := 608
  retSlot := 50
  body := X86_64StoreWorldSem.seqSWStmts [
    -- Constants
    .setConst 4 0#64,    -- c0
    .setConst 5 1#64,    -- c1
    .setConst 6 2#64,    -- c2
    .setConst 7 3#64,    -- c3
    .setConst 8 4#64,    -- c4
    .setConst 9 8#64,    -- c8
    .setConst 10 12#64,  -- c12
    .setConst 11 14#64,  -- c14
    .setConst 12 15#64,  -- c15
    .setConst 13 16#64,  -- c16
    .setConst 14 24#64,  -- c24
    .setConst 15 32#64,  -- c32
    .setConst 16 40#64,  -- c40
    .setConst 17 48#64,  -- c48
    .setConst 18 52#64,  -- c52
    .setConst 19 56#64,  -- c56
    .setConst 20 64#64,  -- c64
    .setConst 21 96#64,  -- c96
    .setConst 22 104#64, -- c104
    .setConst 23 112#64, -- c112
    .setConst 24 1088#64,-- c1088
    .setConst 25 4095#64,-- c4095
    .setConst 26 0xFFFF#64,
    .setConst 27 0xffffffffffffffa1#64, -- -95
    .setConst 28 0xffffffffffffffa0#64, -- -96
    .setConst 29 0xffffffffffffff9f#64, -- -97
    -- Dead temp computation (must be ignored cleanly!)
    .binOp .bxor 70 3 5,
    .binOp .add 71 70 13,
    -- Default rc = -95
    .copy 50 27,
    -- Check qsize != 16 first (reversed polarity!)
    .load .ram .u64 30 0 4,
    .binOp .ne 31 30 13,
    .ifNz 31
      (.copy 50 27)
      (X86_64StoreWorldSem.seqSWStmts [
        -- Reversed dispatch: POLL (op == 2) FIRST!
        .binOp .eq 32 2 6,
        .ifNz 32
          (X86_64StoreWorldSem.seqSWStmts [
            .load .ram .u64 33 0 13, -- cq_head
            .load .ram .u64 34 0 14, -- cq_phase
            .binOp .band 35 33 12,   -- cslot = cq_head & 15
            .binOp .mul 36 35 13,    -- cslot * 16 (mul instead of shl!)
            .binOp .add 37 0 24,     -- n + 1088
            .binOp .add 38 37 36,    -- cqe_base = n + 1088 + cslot * 16
            .load .ram .u16 39 38 10,-- c_cid = cqe_base[12]
            .load .ram .u16 40 38 11,-- c_stat = cqe_base[14]
            .binOp .band 41 40 5,    -- phase_bit = c_stat & 1
            .binOp .ne 42 41 34,     -- reversed polarity: phase_bit != cq_phase!
            .ifNz 42
              (.copy 50 5)           -- stale -> 1
              (X86_64StoreWorldSem.seqSWStmts [
                .binOp .add 43 35 5,      -- cslot + 1
                .binOp .band 44 43 12,    -- new_head = ((cq_head & 15) + 1) & 15
                .binOp .eq 45 44 4,       -- new_head == 0
                .copy 46 34,              -- new_phase = cq_phase
                .ifNz 45
                  (.binOp .sub 46 5 34)   -- 1 - cq_phase (guarded by h_phase!)
                  (.nop),
                .load .ram .u64 47 0 17,  -- cmp0
                .binOp .add 48 47 5,      -- cmp1
                -- Reordered stores: IO first, then NVMe header!
                .store .ram .u64 1 23 46, -- io[112] = new_phase
                .store .ram .u64 1 22 44, -- io[104] = new_head
                .store .ram .u64 1 21 39, -- io[96]  = c_cid
                .store .ram .u64 0 17 48, -- n[48]   = cmp1
                .store .ram .u64 0 14 46, -- n[24]   = new_phase
                .store .ram .u64 0 13 44, -- n[16]   = new_head
                -- Check SF via right-shift `c_stat >> 1 == 0`!
                .binOp .shr 49 40 5,
                .ifNz 49
                  (.copy 50 28)           -- SF != 0 -> -96
                  (.copy 50 4)            -- SF == 0 -> 0
              ])
          ])
          (X86_64StoreWorldSem.seqSWStmts [
            -- SUBMIT (op == 1)
            .binOp .eq 51 2 5,
            .ifNz 51
              (X86_64StoreWorldSem.seqSWStmts [
                .load .ram .u64 52 1 15, -- opcode
                .load .ram .u64 53 1 16, -- nsid
                .load .ram .u64 54 1 17, -- slba
                .load .ram .u64 55 1 19, -- nlb
                .load .ram .u64 56 1 20, -- prp1
                .load .ram .u64 57 0 15, -- max_lba
                -- Flat-flag reordered validation guards!
                .copy 58 5,              -- let mut ok = 1
                .binOp .ne 59 53 5,      -- nsid != 1
                .ifNz 59 (.copy 58 4) (.nop),
                .binOp .sub 60 55 5,     -- nlb - 1
                .binOp .ule 61 9 60,     -- 8 <= nlb - 1 (i.e. !(nlb - 1 < 8))
                .ifNz 61 (.copy 58 4) (.nop),
                .binOp .band 62 56 25,   -- prp1 & 4095
                .ifNz 62 (.copy 58 4) (.nop),
                .binOp .ule 63 7 52,     -- 3 <= opcode (i.e. !(opcode < 3))
                .ifNz 63 (.copy 58 4) (.nop),
                .binOp .add 64 54 55,    -- end_lba = slba + nlb
                .binOp .ult 65 64 54,    -- end_lba < slba (overflow!)
                .ifNz 65 (.copy 58 4) (.nop),
                .binOp .ult 66 57 64,    -- max_lba < end_lba
                .ifNz 66 (.copy 58 4) (.nop),
                .ifNz 58
                  (X86_64StoreWorldSem.seqSWStmts [
                    .load .ram .u64 67 0 16, -- sub0
                    .load .ram .u64 68 0 17, -- cmp0
                    .binOp .sub 69 67 68,    -- inflight
                    .binOp .ule 72 69 12,    -- inflight <= 15 (equivalent to < 16!)
                    .ifNz 72
                      (X86_64StoreWorldSem.seqSWStmts [
                        .load .ram .u64 33 0 9,   -- sq_tail
                        .binOp .band 35 33 12,    -- slot = sq_tail & 15
                        .binOp .mul 36 35 20,     -- sq_off = slot * 64 (mul instead of shl!)
                        .binOp .add 37 0 20,      -- n + 64
                        .binOp .add 38 37 36,     -- sqe_base = n + 64 + slot * 64
                        .binOp .band 39 67 26,    -- cid = sub0 & 0xFFFF
                        .binOp .shl 40 39 13,     -- cid << 16
                        .binOp .add 41 40 52,     -- cdw0 = (cid << 16) + opcode!
                        .binOp .add 42 35 5,      -- slot + 1
                        .binOp .band 43 42 12,    -- new_tail
                        .binOp .add 44 67 5,      -- sub1
                        -- Reordered stores: IO & header first, then SQE in reverse order!
                        .store .ram .u64 1 23 43, -- io[112] = new_tail
                        .store .ram .u64 1 22 39, -- io[104] = cid
                        .store .ram .u64 0 16 44, -- n[40]   = sub1
                        .store .ram .u64 0 9  43, -- n[8]    = new_tail
                        .store .ram .u64 38 19 4, -- sqe[56] = 0
                        .store .ram .u32 38 18 4, -- sqe[52] = 0
                        .store .ram .u32 38 17 60,-- sqe[48] = nlb - 1
                        .store .ram .u64 38 16 54,-- sqe[40] = slba
                        .store .ram .u64 38 15 4, -- sqe[32] = 0
                        .store .ram .u64 38 14 56,-- sqe[24] = prp1
                        .store .ram .u64 38 13 4, -- sqe[16] = 0
                        .store .ram .u64 38 9  4, -- sqe[8]  = 0
                        .store .ram .u32 38 8  5, -- sqe[4]  = 1 (literal nsid!)
                        .store .ram .u32 38 4  41,-- sqe[0]  = cdw0
                        .copy 50 4                -- rc = 0
                      ])
                      (.copy 50 29) -- full -> -97
                  ])
                  (.copy 50 27) -- bad_cmd -> -95
              ])
              (.copy 50 27) -- invalid op -> -95
          ])
      ])
  ]

/-- Positive Proof 2: Structurally rewritten `altQueueDemoProg` passes `checkNvmeV2QueueContract` by `rfl`! -/
theorem check_altQueueDemo_ok : checkNvmeV2QueueContract altQueueDemoProg = true := rfl

/-- Positive Proof 3: Blind cross-family AI Implementation B (`kernels/os/os_nvme_queue_v2_ai_b.nssa`),
faithfully exercising all its distinct idioms:
- default `rc = -95` before dispatch,
- `opcode <=u 2`, `(nlb - 1) <u 8`, `slba <=u max_lba && nlb <=u max_lba - slba` combined via `band`,
- `16 <=u (submitted - completed)` full check (`i64.uge inflight, 16`),
- `cslot_off = (cq_head & 15) << 4`, `cq12 = cslot_off + 1100`, `cq14 = cslot_off + 1102`,
- `(cqe_status & 1) != cq_phase` stale check, `new_phase = cq_phase ^ (new_head == 0)`,
- `(cqe_status & 0xFFFE) == 0` status-field check. -/
def aiBQueueDemoProg : StoreWorldProg where
  numSlots := 85
  frameBytes := 688
  retSlot := 50
  body := X86_64StoreWorldSem.seqSWStmts [
    -- Constants
    .setConst 4 0#64,      -- c0
    .setConst 5 1#64,      -- c1
    .setConst 6 2#64,      -- c2
    .setConst 7 4#64,      -- c4
    .setConst 8 6#64,      -- c6
    .setConst 9 8#64,      -- c8
    .setConst 10 15#64,    -- c15
    .setConst 11 16#64,    -- c16
    .setConst 12 24#64,    -- c24
    .setConst 13 32#64,    -- c32
    .setConst 14 40#64,    -- c40
    .setConst 15 48#64,    -- c48
    .setConst 16 56#64,    -- c56
    .setConst 17 64#64,    -- c64
    .setConst 18 68#64,    -- c68
    .setConst 19 72#64,    -- c72
    .setConst 20 80#64,    -- c80
    .setConst 21 88#64,    -- c88
    .setConst 22 96#64,    -- c96
    .setConst 23 104#64,   -- c104
    .setConst 24 112#64,   -- c112
    .setConst 25 116#64,   -- c116
    .setConst 26 120#64,   -- c120
    .setConst 27 1100#64,  -- c1100
    .setConst 28 1102#64,  -- c1102
    .setConst 29 4095#64,  -- c4095
    .setConst 30 0xFFFF#64,
    .setConst 31 0xFFFE#64,
    .setConst 32 0xffffffffffffffa1#64, -- -95
    .setConst 33 0xffffffffffffffa0#64, -- -96
    .setConst 34 0xffffffffffffff9f#64, -- -97
    -- Default rc = -95
    .copy 50 32,
    .load .ram .u64 35 0 4,       -- qsize = nvme[0]
    .binOp .eq 36 35 11,          -- q_ok = (qsize == 16)
    .ifNz 36
      (X86_64StoreWorldSem.seqSWStmts [
        .binOp .eq 37 2 5,        -- is_submit = (op == 1)
        .ifNz 37
          (X86_64StoreWorldSem.seqSWStmts [
            .load .ram .u64 38 1 13, -- opcode = io[32]
            .load .ram .u64 39 1 14, -- nsid   = io[40]
            .load .ram .u64 40 1 15, -- slba   = io[48]
            .load .ram .u64 41 1 16, -- nlb    = io[56]
            .load .ram .u64 42 1 17, -- prp1   = io[64]
            .load .ram .u64 43 0 13, -- max_lba = nvme[32]
            .binOp .ule 44 38 6,     -- v_opc = opcode <= 2
            .binOp .eq 45 39 5,      -- v_ns  = nsid == 1
            .binOp .band 46 42 29,   -- prp_lo = prp1 & 4095
            .binOp .eq 47 46 4,      -- v_prp = prp_lo == 0
            .binOp .sub 48 41 5,     -- nlb_m1 = nlb - 1
            .binOp .ult 49 48 9,     -- v_nlb = nlb_m1 <u 8
            .binOp .ule 51 40 43,    -- v_slba = slba <= max_lba
            .binOp .sub 52 43 40,    -- room = max_lba - slba
            .binOp .ule 53 41 52,    -- v_room = nlb <= room
            .binOp .band 54 44 45,   -- v1
            .binOp .band 55 47 49,   -- v2
            .binOp .band 56 51 53,   -- v3
            .binOp .band 57 54 55,   -- v4
            .binOp .band 58 57 56,   -- valid
            .ifNz 58
              (X86_64StoreWorldSem.seqSWStmts [
                .load .ram .u64 59 0 14, -- submitted = nvme[40]
                .load .ram .u64 60 0 15, -- completed = nvme[48]
                .binOp .sub 61 59 60,    -- inflight = submitted - completed
                .binOp .ule 62 11 61,    -- full = 16 <=u inflight
                .ifNz 62
                  (.copy 50 34)          -- -97
                  (X86_64StoreWorldSem.seqSWStmts [
                    .load .ram .u64 63 0 9,   -- sq_tail = nvme[8]
                    .binOp .band 64 63 10,    -- slot = sq_tail & 15
                    .binOp .shl 65 64 8,      -- slot_off = slot << 6
                    .binOp .add 66 65 17,     -- sq0  = slot_off + 64
                    .binOp .add 67 65 18,     -- sq4  = slot_off + 68
                    .binOp .add 68 65 19,     -- sq8  = slot_off + 72
                    .binOp .add 69 65 20,     -- sq16 = slot_off + 80
                    .binOp .add 70 65 21,     -- sq24 = slot_off + 88
                    .binOp .add 71 65 22,     -- sq32 = slot_off + 96
                    .binOp .add 72 65 23,     -- sq40 = slot_off + 104
                    .binOp .add 73 65 24,     -- sq48 = slot_off + 112
                    .binOp .add 74 65 25,     -- sq52 = slot_off + 116
                    .binOp .add 75 65 26,     -- sq56 = slot_off + 120
                    .binOp .band 76 59 30,    -- cid = submitted & 0xFFFF
                    .binOp .shl 77 76 11,     -- cid_hi = cid << 16
                    .binOp .bor 78 77 38,     -- cdw0 = cid_hi | opcode
                    .binOp .add 79 63 5,      -- tail_p1 = sq_tail + 1
                    .binOp .band 80 79 10,    -- new_tail = tail_p1 & 15
                    .binOp .add 81 59 5,      -- new_submitted = submitted + 1
                    .store .ram .u32 0 66 78,
                    .store .ram .u32 0 67 39,
                    .store .ram .u64 0 68 4,
                    .store .ram .u64 0 69 4,
                    .store .ram .u64 0 70 42,
                    .store .ram .u64 0 71 4,
                    .store .ram .u64 0 72 40,
                    .store .ram .u32 0 73 48,
                    .store .ram .u32 0 74 4,
                    .store .ram .u64 0 75 4,
                    .store .ram .u64 0 9 80,
                    .store .ram .u64 0 14 81,
                    .store .ram .u64 1 23 76,
                    .store .ram .u64 1 24 80,
                    .copy 50 4
                  ])
              ])
              (.copy 50 32)
          ])
          (X86_64StoreWorldSem.seqSWStmts [
            .binOp .eq 38 2 6,           -- is_poll = (op == 2)
            .ifNz 38
              (X86_64StoreWorldSem.seqSWStmts [
                .load .ram .u64 39 0 11, -- cq_head  = nvme[16]
                .load .ram .u64 40 0 12, -- cq_phase = nvme[24]
                .binOp .band 41 39 10,   -- cslot = cq_head & 15
                .binOp .shl 42 41 7,     -- cslot_off = cslot << 4
                .binOp .add 43 42 27,    -- cq12 = cslot_off + 1100
                .binOp .add 44 42 28,    -- cq14 = cslot_off + 1102
                .load .ram .u16 45 0 43, -- cqe_cid
                .load .ram .u16 46 0 44, -- cqe_status
                .binOp .band 47 46 5,    -- p = cqe_status & 1
                .binOp .ne 48 47 40,     -- stale = p != cq_phase
                .ifNz 48
                  (.copy 50 5)           -- stale -> 1
                  (X86_64StoreWorldSem.seqSWStmts [
                    .binOp .add 49 39 5,     -- head_p1
                    .binOp .band 51 49 10,   -- new_head
                    .binOp .eq 52 51 4,      -- wrapped
                    .binOp .bxor 53 40 52,   -- new_phase = cq_phase ^ wrapped
                    .load .ram .u64 54 0 15, -- completed
                    .binOp .add 55 54 5,     -- new_completed
                    .store .ram .u64 0 11 51,
                    .store .ram .u64 0 12 53,
                    .store .ram .u64 0 15 55,
                    .store .ram .u64 1 22 45,
                    .store .ram .u64 1 23 51,
                    .store .ram .u64 1 24 53,
                    .binOp .band 56 46 31,   -- sf = cqe_status & 0xFFFE
                    .binOp .eq 57 56 4,      -- sf_zero = sf == 0
                    .ifNz 57
                      (.copy 50 4)           -- 0
                      (.copy 50 33)          -- -96
                  ])
              ])
              (.nop)
          ])
      ])
      (.nop)
  ]

theorem check_aiBQueueDemo_ok : checkNvmeV2QueueContract aiBQueueDemoProg = true := rfl

/-! ### 7 Buggy Mutant Programs (ALL Rejected `= false` by `rfl`!) -/

/-- Helper to patch a single `StoreWorldStmt` node by predicate. -/
private def mapSWStmt (f : StoreWorldStmt → StoreWorldStmt) : StoreWorldStmt → StoreWorldStmt
  | .ifNz c t e => f (.ifNz c (mapSWStmt f t) (mapSWStmt f e))
  | .forLoop cnt it b => f (.forLoop cnt it (mapSWStmt f b))
  | .pair s1 s2 => f (.pair (mapSWStmt f s1) (mapSWStmt f s2))
  | s => f s

/-- Mutant 1: Missing `nsid == 1` validation check (replaces `ns_ok` with constant `1`). -/
def mutant1_missing_nsid : StoreWorldProg :=
  { childProg_3 with
    body := mapSWStmt (fun s => match s with
      | .binOp .eq 64 58 5 => .setConst 64 1#64
      | other => other) childProg_3.body }

theorem neg_mutant1_missing_nsid : checkNvmeV2QueueContract mutant1_missing_nsid = false := rfl

/-- Mutant 2: Signed `<` (`slt`) instead of unsigned `<` (`ult`) on `inflight < 16`. -/
def mutant2_signed_inflight : StoreWorldProg :=
  { childProg_3 with
    body := mapSWStmt (fun s => match s with
      | .binOp .ult 81 80 11 => .binOp .slt 81 80 11
      | other => other) childProg_3.body }

theorem neg_mutant2_signed_inflight : checkNvmeV2QueueContract mutant2_signed_inflight = false := rfl

/-- Mutant 3: Missing `cq_phase` flip on CQ wrap (writes unchanged `cq_phase` instead of `cq_phase ^ wrapped`). -/
def mutant3_missing_phase_flip : StoreWorldProg :=
  { childProg_3 with
    body := mapSWStmt (fun s => match s with
      | .binOp .bxor 106 95 105 => .copy 106 95
      | other => other) childProg_3.body }

theorem neg_mutant3_missing_phase_flip : checkNvmeV2QueueContract mutant3_missing_phase_flip = false := rfl

/-- Mutant 4: Missing `cq_head` advance on `-96` error CQE (reverts `nvme[16]` to old `cq_head` on error CQE). -/
def mutant4_missing_cqhead_err : StoreWorldProg :=
  { childProg_3 with
    body := mapSWStmt (fun s => match s with
      | .copy 55 27 => .pair (.store .ram .u64 0 11 94) (.copy 55 27)
      | other => other) childProg_3.body }

theorem neg_mutant4_missing_cqhead_err : checkNvmeV2QueueContract mutant4_missing_cqhead_err = false := rfl

/-- Mutant 5: Mutating `sq_tail` on `-97` `submit_full`. -/
def mutant5_mutate_sqtail_full : StoreWorldProg :=
  { childProg_3 with
    body := mapSWStmt (fun s => match s with
      | .copy 55 28 => .pair (.store .ram .u64 0 9 5) (.copy 55 28)
      | other => other) childProg_3.body }

theorem neg_mutant5_mutate_sqtail_full : checkNvmeV2QueueContract mutant5_mutate_sqtail_full = false := rfl

/-- Mutant 6: **Transient store-then-restore on `submit_full`** (writes `1` to `nvme[8]`,
then restores original `nvme[8]` — final memory equals initial memory `m`, yet 2 `buf.store`
statements executed so the executed write-footprint check MUST reject it fail-closed!). -/
def mutant6_transient_store_restore_full : StoreWorldProg :=
  { childProg_3 with
    body := mapSWStmt (fun s => match s with
      | .copy 55 28 =>
        X86_64StoreWorldSem.seqSWStmts [
          .load .ram .u64 82 0 9,
          .store .ram .u64 0 9 5,
          .store .ram .u64 0 9 82,
          .copy 55 28
        ]
      | other => other) childProg_3.body }

theorem neg_mutant6_transient_store_restore_full :
    checkNvmeV2QueueContract mutant6_transient_store_restore_full = false := rfl

/-- Mutant 7 (Fable 5.2 Audit `P1-2` regression): **Malicious `cq_phase ∉ {0, 1}` trapdoor** —
guards an unauthorized in-footprint write (`nvme[8] := 1`) behind `cq_phase != 0 && cq_phase != 1`.
Before closing `P1-2`, `matchEqAtomPair` marked `cq_phase != 0 ∧ cq_phase != 1` contradictory and
accepted this trapdoor unconditionally; now `checkNvmeV2QueueContract` MUST reject it (`= false` by `rfl`)! -/
def mutant7_cq_phase_trapdoor : StoreWorldProg :=
  let base := childProg_3.numSlots
  { childProg_3 with
    numSlots := base + 7
    body := X86_64StoreWorldSem.seqSWStmts [
      .setConst (base + 0) 24#64,   -- off 24 (cq_phase)
      .setConst (base + 1) 0#64,    -- c0
      .setConst (base + 2) 1#64,    -- c1
      .setConst (base + 3) 8#64,    -- off 8 (sq_tail)
      .load .ram .u64 (base + 4) 0 (base + 0),          -- cq_phase = nvme[24]
      .binOp .ne (base + 5) (base + 4) (base + 1),      -- cq_phase != 0
      .binOp .ne (base + 6) (base + 4) (base + 2),      -- cq_phase != 1
      .ifNz (base + 5)
        (.ifNz (base + 6)
          (X86_64StoreWorldSem.seqSWStmts [
            .store .ram .u64 0 (base + 3) (base + 2),   -- unauthorized write: nvme[8] := 1
            .copy childProg_3.retSlot (base + 1)
          ])
          childProg_3.body)
        childProg_3.body
    ] }

theorem neg_mutant7_cq_phase_trapdoor :
    checkNvmeV2QueueContract mutant7_cq_phase_trapdoor = false := rfl

/-! ============================================================================
    SECTION 6: Candidate-Parametric Closed Composed E2E Theorem
               (`composed_nvme_auth_e2e_parametric_certified`)
               & Wave 2 Monomorphic Consumer Wrapper
    ============================================================================ -/

/-! ### Part 6A: Parametric Root Structure & Child-3 Hash Rebinding -/

/-- Replace ONLY the `SwImportId` hash string on Child-3 (`calleeIdx == 3`) `callSW` sites,
preserving all 14 call sites, indices, operands, control flow, and children `0..2` identically. -/
def replaceChild3HashStmt (candNvmeHash : String) : StoreWorldStmt → StoreWorldStmt
  | .callSW dst 3 _ args => .callSW dst 3 candNvmeHash args
  | .ifNz cond t e       => .ifNz cond (replaceChild3HashStmt candNvmeHash t)
                              (replaceChild3HashStmt candNvmeHash e)
  | .forLoop c it b      => .forLoop c it (replaceChild3HashStmt candNvmeHash b)
  | .pair s1 s2          => .pair (replaceChild3HashStmt candNvmeHash s1)
                              (replaceChild3HashStmt candNvmeHash s2)
  | s                    => s

/-- Pinned composed root program with ONLY Child 3's `SwImportId` hash bound to `candNvmeHash`. -/
def mkParametricRootProg (candNvmeHash : String) : StoreWorldProg :=
  { osStepRootNvmeAuthProg with
    body := replaceChild3HashStmt candNvmeHash osStepRootNvmeAuthProg.body }

/-- Executable structural checker verifying that `candRootProg` equals the pinned composed root
with ONLY Child 3's `SwImportId` hash rebound to `candNvmeHash` (checking all 14 call sites,
indices, operands, and metadata). -/
def checkParametricRootStructure (candRootProg : StoreWorldProg) (candNvmeHash : String) : Bool :=
  decide (candRootProg = mkParametricRootProg candNvmeHash)

theorem checkParametricRootStructure_eq {candRootProg : StoreWorldProg} {candNvmeHash : String}
    (h : checkParametricRootStructure candRootProg candNvmeHash = true) :
    candRootProg = mkParametricRootProg candNvmeHash :=
  of_decide_eq_true h

theorem checkParametricRootStructure_candA :
    checkParametricRootStructure osStepRootNvmeAuthProg hashNvmeQueueV2 = true := rfl

private theorem evalStoreWorldStmtWithEvents_replaceChild3Hash
    (cfg : ProtectedEventConfig) (lt : List LinkEntry) (candNvmeHash : String) :
    ∀ (stmt : StoreWorldStmt) (env : SlotEnv) (w : World),
      evalStoreWorldStmtWithEvents cfg lt (replaceChild3HashStmt candNvmeHash stmt) env w =
      evalStoreWorldStmtWithEvents cfg lt stmt env w := by
  intro stmt
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _
  | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _
  | call _ _ _ _ => intro _ _; rfl
  | callSW dst idx h args =>
    intro env w
    cases idx with
    | zero => rfl
    | succ k1 =>
      cases k1 with
      | zero => rfl
      | succ k2 =>
        cases k2 with
        | zero => rfl
        | succ k3 =>
          cases k3 with
          | zero => rfl
          | succ _ => rfl
  | ifNz cond t e iht ihe =>
    intro env w
    simp only [replaceChild3HashStmt, evalStoreWorldStmtWithEvents]
    split
    · exact iht env w
    · exact ihe env w
  | forLoop cnt it body ihb =>
    intro env w
    simp only [replaceChild3HashStmt, evalStoreWorldStmtWithEvents]
    have hiter : ∀ (base k : Nat) (e0 : SlotEnv) (w0 : World),
        NobleAuthorityInterfaceSem.evalSWForIterWithEvents
          (fun i e1 w1 =>
            let r := evalStoreWorldStmtWithEvents cfg lt (replaceChild3HashStmt candNvmeHash body) e1 w1
            (updateSlot r.1 it (i + 1#64), r.2.1, r.2.2)) base k e0 w0 =
        NobleAuthorityInterfaceSem.evalSWForIterWithEvents
          (fun i e1 w1 =>
            let r := evalStoreWorldStmtWithEvents cfg lt body e1 w1
            (updateSlot r.1 it (i + 1#64), r.2.1, r.2.2)) base k e0 w0 := by
      intro base k
      induction k generalizing base with
      | zero => intro _ _; rfl
      | succ k ihk =>
        intro e0 w0
        simp only [NobleAuthorityInterfaceSem.evalSWForIterWithEvents]
        rw [ihb e0 w0, ihk (base + 1)]
    exact hiter 0 (env cnt).toNat (updateSlot env it 0#64) w
  | pair s1 s2 ih1 ih2 =>
    intro env w
    simp only [replaceChild3HashStmt, evalStoreWorldStmtWithEvents]
    rw [ih1 env w]
    cases evalStoreWorldStmtWithEvents cfg lt s1 env w with
    | mk e1 wl1 =>
      rcases wl1 with ⟨w1, ev1⟩
      dsimp only
      rw [ih2 e1 w1]

private theorem swSlotNotWritten_replaceChild3Hash (candNvmeHash : String) (s : Nat) :
    ∀ (stmt : StoreWorldStmt),
      X86_64StoreWorldSem.swSlotNotWritten s (replaceChild3HashStmt candNvmeHash stmt) =
      X86_64StoreWorldSem.swSlotNotWritten s stmt := by
  intro stmt
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _
  | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _
  | call _ _ _ _ => rfl
  | callSW dst idx h args =>
    cases idx with
    | zero => rfl
    | succ k1 =>
      cases k1 with
      | zero => rfl
      | succ k2 =>
        cases k2 with
        | zero => rfl
        | succ k3 =>
          cases k3 with
          | zero => rfl
          | succ _ => rfl
  | ifNz _ _ _ iht ihe =>
    simp only [replaceChild3HashStmt, X86_64StoreWorldSem.swSlotNotWritten, iht, ihe]
  | forLoop _ _ _ ihb =>
    simp only [replaceChild3HashStmt, X86_64StoreWorldSem.swSlotNotWritten, ihb]
  | pair _ _ ih1 ih2 =>
    simp only [replaceChild3HashStmt, X86_64StoreWorldSem.swSlotNotWritten, ih1, ih2]

private theorem dropModifiedSWSlots_replaceChild3Hash (candNvmeHash : String)
    (st : X86_64StoreWorldSem.SWAbsState) (stmt : StoreWorldStmt) (numSlots : Nat) :
    X86_64StoreWorldSem.dropModifiedSWSlots st (replaceChild3HashStmt candNvmeHash stmt) numSlots =
    X86_64StoreWorldSem.dropModifiedSWSlots st stmt numSlots := by
  unfold X86_64StoreWorldSem.dropModifiedSWSlots
  have hfn : (fun acc s => if X86_64StoreWorldSem.swSlotNotWritten s (replaceChild3HashStmt candNvmeHash stmt) = true
                            then acc else X86_64StoreWorldSem.invalidateSWSlot acc s) =
             (fun acc s => if X86_64StoreWorldSem.swSlotNotWritten s stmt = true
                            then acc else X86_64StoreWorldSem.invalidateSWSlot acc s) := by
    funext acc s
    rw [swSlotNotWritten_replaceChild3Hash]
  rw [hfn]

private theorem checkSWStmtSafe_replaceChild3Hash
    (numSlots : Nat) (lt : List LinkEntry) (pre : StoreWorldEntryPre)
    (swPreMap : List (Nat × StoreWorldEntryPre)) (candNvmeHash : String) :
    ∀ (stmt : StoreWorldStmt) (st : X86_64StoreWorldSem.SWAbsState),
      X86_64StoreWorldSem.checkSWStmtSafe numSlots lt pre
        (replaceChild3HashStmt candNvmeHash stmt) st swPreMap =
      X86_64StoreWorldSem.checkSWStmtSafe numSlots lt pre stmt st swPreMap := by
  intro stmt
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _
  | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _
  | call _ _ _ _ => intro _; rfl
  | callSW dst idx h args =>
    intro st
    cases idx with
    | zero => rfl
    | succ k1 =>
      cases k1 with
      | zero => rfl
      | succ k2 =>
        cases k2 with
        | zero => rfl
        | succ k3 =>
          cases k3 with
          | zero => rfl
          | succ _ => rfl
  | ifNz cond t e iht ihe =>
    intro st
    simp only [replaceChild3HashStmt, X86_64StoreWorldSem.checkSWStmtSafe]
    split
    · rw [iht, ihe]
    · rfl
  | forLoop cnt it body ihb =>
    intro st
    simp only [replaceChild3HashStmt, X86_64StoreWorldSem.checkSWStmtSafe,
      swSlotNotWritten_replaceChild3Hash, dropModifiedSWSlots_replaceChild3Hash]
    split
    · cases X86_64StoreWorldSem.getSWUpperBound st cnt with
      | none => rfl
      | some _ =>
        dsimp only
        split
        · rfl
        · rw [ihb]
    · rfl
  | pair s1 s2 ih1 ih2 =>
    intro st
    simp only [replaceChild3HashStmt, X86_64StoreWorldSem.checkSWStmtSafe]
    rw [ih1]
    cases X86_64StoreWorldSem.checkSWStmtSafe numSlots lt pre s1 st swPreMap with
    | none => rfl
    | some st1 => exact ih2 st1

/-! ### Part 6B: Parametric Candidate Callee Construction, Interface Proof & Meta-Congruence -/

theorem candNvmeStack_lt_2_20 {candNvmeProg : StoreWorldProg} {candNvmeStack : Nat}
    (h_stack : swStaticStackBound candNvmeProg [] = candNvmeStack)
    (h_le : candNvmeStack ≤ 1376) :
    swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20 := by
  simp only [List.map_nil, h_stack]
  omega

/-- Construct the concrete `StoreWorldCallee` for ANY candidate NVMe queue program & machine code
at fixed Child-3 link offset `10368`, using REAL `execSWLinkedCalleeInclusiveFn` and
`peakStackSWLinkedCalleeInclusiveFn` (ZERO mock executor!). -/
noncomputable def mkCandNvmeSWCallee
    (candNvmeHash : String)
    (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8))
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20) :
    StoreWorldCallee :=
  store_world_to_callee_contract candNvmeHash 4 10368 candNvmeProg []
    candNvmeBytesChunks candNvmeBytesChunks childPre_3 []
    h_arity h_val h_safe (SWPreMapSound.nil [])
    (fun _ h => by cases h) (fun _ h => by cases h) child3_nonvac h_stack_lt

noncomputable def mkCandNvmeCallee
    (candNvmeHash : String)
    (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8))
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20) :
    RALinkedCallee :=
  RALinkedCallee.ofLinkedCallee
    (mkCandNvmeSWCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt).linked

/-- Concrete 4-callee table `[realBootInitCallee, realCapArenaCallee, realGpuAuthCallee, candCallee]`. -/
noncomputable def mkParametricCallees (candCallee : RALinkedCallee) : List RALinkedCallee :=
  [realBootInitCallee, realCapArenaCallee, realGpuAuthCallee, candCallee]

/-- Computable metadata-only callee entry enabling `rfl` execution of `validateRALinked` and
`raStaticStackBound`, transferred to real `mkParametricCallees candCallee` by exact metadata congruence. -/
def mkParamMetaCallee (targetOff stackBytes : Nat) (fnHash : String)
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

def mkParametricMetaCallees (candNvmeHash : String) (candNvmeStack : Nat)
    (candNvmeBytesChunks : List (List UInt8)) : List RALinkedCallee :=
  [ mkParamMetaCallee 2976  136           hashBootInit childBytesChunks_0,
    mkParamMetaCallee 3552  632           hashCapArena childBytesChunks_1,
    mkParamMetaCallee 6288  952           hashGpuAuth  childBytesChunks_2,
    mkParamMetaCallee 10368 candNvmeStack candNvmeHash candNvmeBytesChunks ]

private theorem candNvmeCallee_satisfies_interface
    (candNvmeHash : String)
    (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8))
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20) :
    CalleeInterfaceHolds
      (mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt) := by
  unfold mkCandNvmeCallee mkCandNvmeSWCallee
  apply storeWorldCallee_satisfies_interface
  · intro init writable f1 f2 p1 p2 h1 h2
    simp only [store_world_to_callee_contract, execSWLinkedCalleeInclusiveFn] at h1 h2
    cases hr1 : X86_64StoreWorldSem.runSWLinkedConcreteDetInclusiveState _ _ _ _ f1 _ with
    | none => rw [hr1] at h1; cases h1
    | some s1 =>
      rw [hr1] at h1; injection h1 with hp1; subst hp1
      cases hr2 : X86_64StoreWorldSem.runSWLinkedConcreteDetInclusiveState _ _ _ _ f2 _ with
      | none => rw [hr2] at h2; cases h2
      | some s2 =>
        rw [hr2] at h2; injection h2 with hp2; subst hp2
        rw [runSWLinkedConcreteDetInclusiveState_fuel_det _ _ _ _ f1 f2 _ s1 s2 hr1 hr2]
  · intro init writable f1 f2 pk1 pk2 h1 h2
    simp only [store_world_to_callee_contract, peakStackSWLinkedCalleeInclusiveFn] at h1 h2
    cases hr1 : X86_64StoreWorldSem.runSWLinkedConcreteDetInclusiveState _ _ _ _ f1 _ with
    | none => rw [hr1] at h1; cases h1
    | some s1 =>
      rw [hr1] at h1; injection h1 with hp1; subst hp1
      cases hr2 : X86_64StoreWorldSem.runSWLinkedConcreteDetInclusiveState _ _ _ _ f2 _ with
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
    have hsafeStmt := checkStoreWorldSafeWithCallees_sound candNvmeProg [] childPre_3 []
      h_safe (SWPreMapSound.nil []) initTmp writable hpre
    obtain ⟨_, henvEq, hmemEq⟩ := evalStoreWorldStmt_local_rw [] readable writable
      (fun _ h => by cases h) candNvmeProg.body (initSlotEnv a0 a1 a2 a3) m1 m2 hag hsafeStmt.2
    refine ⟨hpre, ?_, ?_⟩
    · simp only [store_world_to_callee_contract, storeWorldToCalleeContract, evalStoreWorldProg, List.map_nil]
      rw [henvEq]
    · intro a ⟨r, hr, hin⟩
      simp only [store_world_to_callee_contract, storeWorldToCalleeContract, evalStoreWorldProg, List.map_nil]
      exact hmemEq a ⟨r, List.mem_append.mpr (Or.inr hr), hin⟩

private theorem p_realBootInit_stack_eq : realBootInitCallee.contract.calleeStackBytes = 136 := by
  simp only [realBootInitCallee, realBootInitSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, List.map_nil]
  exact child0_stack_eq

private theorem p_realCapArena_stack_eq : realCapArenaCallee.contract.calleeStackBytes = 632 := by
  simp only [realCapArenaCallee, realCapArenaSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, List.map_nil]
  exact child1_stack_eq

private theorem p_realGpuAuth_stack_eq : realGpuAuthCallee.contract.calleeStackBytes = 952 := by
  simp only [realGpuAuthCallee, realGpuAuthSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, List.map_nil]
  exact child2_stack_eq

private theorem p_realCapArena_specRet_eq (a0 a1 a2 a3 : BitVec 64) (m : Mem) :
    realCapArenaCallee.contract.specRet a0 a1 a2 a3 m =
    (evalStoreWorldProg childProg_1 [] a0 a1 a2 a3 m).1 := by
  simp only [realCapArenaCallee, realCapArenaSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, List.map_nil]

private theorem p_realCapArena_specMem_eq (a0 a1 a2 a3 : BitVec 64) (m : Mem) :
    realCapArenaCallee.contract.specMem a0 a1 a2 a3 m =
    (evalStoreWorldProg childProg_1 [] a0 a1 a2 a3 m).2 := by
  simp only [realCapArenaCallee, realCapArenaSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, List.map_nil]

private theorem p_realBootInit_precond_eq (a0 a1 a2 a3 : BitVec 64) (m : Mem) (r w : List MemRange) :
    realBootInitCallee.contract.precond a0 a1 a2 a3 m r w = SWEntryPreSatRaw childPre_0 a0 a1 a2 a3 r w := by
  simp only [realBootInitCallee, realBootInitSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract]

private theorem p_realCapArena_precond_eq (a0 a1 a2 a3 : BitVec 64) (m : Mem) (r w : List MemRange) :
    realCapArenaCallee.contract.precond a0 a1 a2 a3 m r w = SWEntryPreSatRaw childPre_1 a0 a1 a2 a3 r w := by
  simp only [realCapArenaCallee, realCapArenaSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract]

private theorem p_realGpuAuth_precond_eq (a0 a1 a2 a3 : BitVec 64) (m : Mem) (r w : List MemRange) :
    realGpuAuthCallee.contract.precond a0 a1 a2 a3 m r w = SWEntryPreSatRaw childPre_2 a0 a1 a2 a3 r w := by
  simp only [realGpuAuthCallee, realGpuAuthSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract]

private theorem p_candNvme_precond_eq
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg) (candNvmeBytesChunks : List (List UInt8))
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20)
    (a0 a1 a2 a3 : BitVec 64) (m : Mem) (r w : List MemRange) :
    (mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt).contract.precond
      a0 a1 a2 a3 m r w = SWEntryPreSatRaw childPre_3 a0 a1 a2 a3 r w := by
  simp only [mkCandNvmeCallee, mkCandNvmeSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract]

private theorem p_candNvme_specRet_eq
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg) (candNvmeBytesChunks : List (List UInt8))
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20)
    (a0 a1 a2 a3 : BitVec 64) (m : Mem) :
    (mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt).contract.specRet
      a0 a1 a2 a3 m = (evalStoreWorldProg candNvmeProg [] a0 a1 a2 a3 m).1 := by
  simp only [mkCandNvmeCallee, mkCandNvmeSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, List.map_nil]

private theorem p_candNvme_specMem_eq
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg) (candNvmeBytesChunks : List (List UInt8))
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20)
    (a0 a1 a2 a3 : BitVec 64) (m : Mem) :
    (mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt).contract.specMem
      a0 a1 a2 a3 m = (evalStoreWorldProg candNvmeProg [] a0 a1 a2 a3 m).2 := by
  simp only [mkCandNvmeCallee, mkCandNvmeSWCallee, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, List.map_nil]

private theorem param_swPreMap_sound
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg) (candNvmeBytesChunks : List (List UInt8))
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20) :
    let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    SWPreMapSound ((mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry) osStepRootNvmeAuthSWPreMap := by
  dsimp only
  unfold osStepRootNvmeAuthSWPreMap
  refine SWPreMapSound.cons (idx := 0) (cpre := childPre_0) (e := realBootInitCallee.toLinkEntry)
    rfl (fun a0 a1 a2 a3 m r w h => by rw [RALinkedCallee.toLinkEntry, p_realBootInit_precond_eq]; exact h) ?_
  refine SWPreMapSound.cons (idx := 1) (cpre := childPre_1) (e := realCapArenaCallee.toLinkEntry)
    rfl (fun a0 a1 a2 a3 m r w h => by rw [RALinkedCallee.toLinkEntry, p_realCapArena_precond_eq]; exact h) ?_
  refine SWPreMapSound.cons (idx := 2) (cpre := childPre_2) (e := realGpuAuthCallee.toLinkEntry)
    rfl (fun a0 a1 a2 a3 m r w h => by rw [RALinkedCallee.toLinkEntry, p_realGpuAuth_precond_eq]; exact h) ?_
  refine SWPreMapSound.cons (idx := 3) (cpre := childPre_3)
    (e := (mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt).toLinkEntry)
    rfl (fun a0 a1 a2 a3 m r w h => by rw [RALinkedCallee.toLinkEntry, p_candNvme_precond_eq]; exact h) ?_
  exact SWPreMapSound.nil _

private theorem param_callees_iface
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg) (candNvmeBytesChunks : List (List UInt8))
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20) :
    let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    ∀ lc ∈ mkParametricCallees candCallee, CalleeInterfaceHolds lc := by
  dsimp only
  intro lc hlc
  simp only [mkParametricCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc
  rcases hlc with rfl | rfl | rfl | rfl
  · exact realBootInit_iface
  · exact realCapArena_iface
  · exact realGpuAuth_iface
  · exact candNvmeCallee_satisfies_interface candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt

private def ParamLinkEntryMetaEq (e1 e2 : LinkEntry) : Prop :=
  e1.targetOff = e2.targetOff ∧
  e1.contract.fnHash = e2.contract.fnHash ∧
  e1.contract.arity = e2.contract.arity ∧
  e1.contract.calleeStackBytes = e2.contract.calleeStackBytes ∧
  e1.contract.entryPre = e2.contract.entryPre

private def ParamLinkTableMetaEq (lt1 lt2 : List LinkEntry) : Prop :=
  ∀ i : Nat,
    match lt1[i]?, lt2[i]? with
    | some e1, some e2 => ParamLinkEntryMetaEq e1 e2
    | none, none => True
    | _, _ => False

private def ParamLinkTableSafeEq (lt1 lt2 : List LinkEntry) : Prop :=
  ∀ i : Nat,
    match lt1[i]?, lt2[i]? with
    | some e1, some e2 => e1.contract.arity = e2.contract.arity ∧ e1.contract.entryPre = e2.contract.entryPre
    | none, none => True
    | _, _ => False

private theorem param_linkTargetsDistinctAux_congr :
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
    rw [param_linkTargetsDistinctAux_congr as bs (b.targetOff :: seen) hrest]
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h

private theorem param_validatePlacedCallees_congr :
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
          exact param_validatePlacedCallees_congr as bs c2 r2 pc2 hrest
    · rfl
  | _ :: _, [], _, _, _, h => by simp at h
  | [], _ :: _, _, _, _, h => by simp at h

private theorem param_validateRALinkedStmt_congr_meta (plan : RALinkedPlan)
    {lt1 lt2 : List LinkEntry} (hmeta : ParamLinkTableMetaEq lt1 lt2) :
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
      | some _ => rw [h1, h2] at hm; exact False.elim hm
    | some e1 =>
      cases h2 : lt2[cIdx]? with
      | none => rw [h1, h2] at hm; exact False.elim hm
      | some e2 =>
        rw [h1, h2] at hm
        rcases hm with ⟨ht, hh, ha, _, _⟩
        cases plan.loc? dst with
        | none => rfl
        | some _ => dsimp only; rw [ht, hh, ha]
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

private theorem param_checkSWStmtSafe_congr_safe (numSlots : Nat) (pre : StoreWorldEntryPre)
    (swPreMap : List (Nat × StoreWorldEntryPre))
    {lt1 lt2 : List LinkEntry} (hsafeEq : ParamLinkTableSafeEq lt1 lt2) :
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
    have hm := hsafeEq cIdx
    simp only [X86_64StoreWorldSem.checkSWStmtSafe]
    split
    · cases h1 : lt1[cIdx]? with
      | none =>
        cases h2 : lt2[cIdx]? with
        | none => rfl
        | some _ => rw [h1, h2] at hm; exact False.elim hm
      | some e1 =>
        cases h2 : lt2[cIdx]? with
        | none => rw [h1, h2] at hm; exact False.elim hm
        | some e2 =>
          rw [h1, h2] at hm
          rcases hm with ⟨ha, hep⟩
          dsimp only; rw [hep, ha]
    · rfl
  | callSW dst cIdx cHash args =>
    intro st
    have hm := hsafeEq cIdx
    simp only [X86_64StoreWorldSem.checkSWStmtSafe]
    split
    · cases h1 : lt1[cIdx]? with
      | none =>
        cases h2 : lt2[cIdx]? with
        | none => rfl
        | some _ => rw [h1, h2] at hm; exact False.elim hm
      | some e1 =>
        cases h2 : lt2[cIdx]? with
        | none => rw [h1, h2] at hm; exact False.elim hm
        | some e2 =>
          rw [h1, h2] at hm
          rcases hm with ⟨ha, _⟩
          cases swPreMap.lookup cIdx with
          | none => rfl
          | some _ => dsimp only; rw [ha]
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
      | some _ =>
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
    | some st1 => exact ih2 st1

private theorem param_raMaxCalleeCallStack_congr_meta
    {lt1 lt2 : List LinkEntry} (hmeta : ParamLinkTableMetaEq lt1 lt2) :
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
      | some _ => rw [h1, h2] at hm; exact False.elim hm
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

private theorem param_validateRALinked_congr_meta
    (prog : StoreWorldProg) (plan : RALinkedPlan)
    {cs1 cs2 : List RALinkedCallee} (imageChunks : List (List UInt8))
    (hmeta : ParamLinkTableMetaEq (cs1.map RALinkedCallee.toLinkEntry) (cs2.map RALinkedCallee.toLinkEntry))
    (htgtAr : (cs1.map RALinkedCallee.toLinkEntry).map (fun e => (e.targetOff, e.contract.arity)) =
              (cs2.map RALinkedCallee.toLinkEntry).map (fun e => (e.targetOff, e.contract.arity)))
    (hbytes : cs1.map (fun lc => (lc.targetOff, lc.calleeBytes)) =
              cs2.map (fun lc => (lc.targetOff, lc.calleeBytes))) :
    validateRALinked prog plan cs1 imageChunks = validateRALinked prog plan cs2 imageChunks := by
  unfold validateRALinked
  dsimp only
  have hltWf : linkTableWellFormed (cs1.map RALinkedCallee.toLinkEntry) =
      linkTableWellFormed (cs2.map RALinkedCallee.toLinkEntry) :=
    param_linkTargetsDistinctAux_congr _ _ [] htgtAr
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
        rw [param_validateRALinkedStmt_congr_meta plan hmeta prog.body c2 r2 pc2 valid0]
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
                exact param_validatePlacedCallees_congr cs1 cs2 c4 r4 pc4 hbytes
          · rfl
  · rfl

private theorem param_callees_metaEq
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8)) (candNvmeStack : Nat)
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack : swStaticStackBound candNvmeProg [] = candNvmeStack)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20) :
    let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    ParamLinkTableMetaEq
      ((mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry)
      ((mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks).map RALinkedCallee.toLinkEntry) := by
  dsimp only
  intro i
  rcases i with _ | _ | _ | _ | k
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [mkParamMetaCallee,
        realBootInitCallee, realBootInitSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract]
    · simp only [mkParamMetaCallee,
        realBootInitCallee, realBootInitSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract, storeWorldToCalleeContract]
    · simp only [mkParamMetaCallee,
        realBootInitCallee, realBootInitSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract, storeWorldToCalleeContract]
    · exact p_realBootInit_stack_eq
    · simp only [mkParamMetaCallee,
        realBootInitCallee, realBootInitSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract, storeWorldToCalleeContract]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [mkParamMetaCallee,
        realCapArenaCallee, realCapArenaSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract]
    · simp only [mkParamMetaCallee,
        realCapArenaCallee, realCapArenaSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract, storeWorldToCalleeContract]
    · simp only [mkParamMetaCallee,
        realCapArenaCallee, realCapArenaSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract, storeWorldToCalleeContract]
    · exact p_realCapArena_stack_eq
    · simp only [mkParamMetaCallee,
        realCapArenaCallee, realCapArenaSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract, storeWorldToCalleeContract]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [mkParamMetaCallee,
        realGpuAuthCallee, realGpuAuthSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract]
    · simp only [mkParamMetaCallee,
        realGpuAuthCallee, realGpuAuthSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract, storeWorldToCalleeContract]
    · simp only [mkParamMetaCallee,
        realGpuAuthCallee, realGpuAuthSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract, storeWorldToCalleeContract]
    · exact p_realGpuAuth_stack_eq
    · simp only [mkParamMetaCallee,
        realGpuAuthCallee, realGpuAuthSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract, storeWorldToCalleeContract]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [mkParamMetaCallee,
        mkCandNvmeCallee, mkCandNvmeSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract]
    · simp only [mkParamMetaCallee,
        mkCandNvmeCallee, mkCandNvmeSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract, storeWorldToCalleeContract]
    · simp only [mkParamMetaCallee,
        mkCandNvmeCallee, mkCandNvmeSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract, storeWorldToCalleeContract]
    · simp only [mkParamMetaCallee,
        mkCandNvmeCallee, mkCandNvmeSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract, storeWorldToCalleeContract, List.map_nil]
      exact h_stack
    · simp only [mkParamMetaCallee,
        mkCandNvmeCallee, mkCandNvmeSWCallee, RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
        store_world_to_callee_contract, storeWorldToCalleeContract]
  · trivial

private theorem param_callees_tgtAr_eq
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8)) (candNvmeStack : Nat)
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20) :
    let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    ((mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry).map (fun e => (e.targetOff, e.contract.arity)) =
    ((mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks).map RALinkedCallee.toLinkEntry).map
      (fun e => (e.targetOff, e.contract.arity)) := by
  simp only [mkParametricCallees, mkParametricMetaCallees, mkParamMetaCallee,
    realBootInitCallee, realCapArenaCallee, realGpuAuthCallee, mkCandNvmeCallee,
    realBootInitSWCallee, realCapArenaSWCallee, realGpuAuthSWCallee, mkCandNvmeSWCallee,
    RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract,
    List.map_cons, List.map_nil]

private theorem param_callees_bytes_eq
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8)) (candNvmeStack : Nat)
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20) :
    let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    (mkParametricCallees candCallee).map (fun lc => (lc.targetOff, lc.calleeBytes)) =
    (mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks).map
      (fun lc => (lc.targetOff, lc.calleeBytes)) := by
  simp only [mkParametricCallees, mkParametricMetaCallees, mkParamMetaCallee,
    realBootInitCallee, realCapArenaCallee, realGpuAuthCallee, mkCandNvmeCallee,
    realBootInitSWCallee, realCapArenaSWCallee, realGpuAuthSWCallee, mkCandNvmeSWCallee,
    RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract,
    List.map_cons, List.map_nil]

private theorem param_callees_safeEq_real
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8))
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20) :
    let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    ParamLinkTableSafeEq
      ((mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry)
      (realComposedCallees.map RALinkedCallee.toLinkEntry) := by
  dsimp only
  intro i
  rcases i with _ | _ | _ | _ | k
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨by simp only [mkCandNvmeCallee, mkCandNvmeSWCallee, realNvmeQueueCallee, realNvmeQueueSWCallee,
                RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
                store_world_to_callee_contract, storeWorldToCalleeContract],
           by simp only [mkCandNvmeCallee, mkCandNvmeSWCallee, realNvmeQueueCallee, realNvmeQueueSWCallee,
                RALinkedCallee.toLinkEntry, RALinkedCallee.ofLinkedCallee,
                store_world_to_callee_contract, storeWorldToCalleeContract]⟩
  · trivial

private theorem parametric_root_validated
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8)) (candNvmeStack : Nat)
    (candRootProg : StoreWorldProg) (candRootPlan : RALinkedPlan)
    (candLinkedImageChunks : List (List UInt8))
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack : swStaticStackBound candNvmeProg [] = candNvmeStack)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20)
    (h_root_val : validateRALinked candRootProg candRootPlan
        (mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks)
        candLinkedImageChunks = true) :
    let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    validateRALinked candRootProg candRootPlan (mkParametricCallees candCallee) candLinkedImageChunks = true := by
  dsimp only
  rw [param_validateRALinked_congr_meta candRootProg candRootPlan candLinkedImageChunks
        (param_callees_metaEq candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack h_arity h_val h_safe h_stack h_stack_lt)
        (param_callees_tgtAr_eq candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack h_arity h_val h_safe h_stack_lt)
        (param_callees_bytes_eq candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack h_arity h_val h_safe h_stack_lt)]
  exact h_root_val

private theorem parametric_root_safe
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8)) (candRootProg : StoreWorldProg)
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20)
    (h_root_struct : checkParametricRootStructure candRootProg candNvmeHash = true) :
    let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    checkStoreWorldSafeWithCallees candRootProg
      ((mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry)
      osStepRootNvmeAuthEntryPre osStepRootNvmeAuthSWPreMap = true := by
  have hrEq := checkParametricRootStructure_eq h_root_struct
  rw [hrEq]
  unfold checkStoreWorldSafeWithCallees mkParametricRootProg
  dsimp only
  rw [checkSWStmtSafe_replaceChild3Hash,
      param_checkSWStmtSafe_congr_safe _ _ _ (param_callees_safeEq_real candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt)]
  exact osStepRootNvmeAuth_safe

private theorem parametric_root_static_stack
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8)) (candNvmeStack : Nat)
    (candRootProg : StoreWorldProg) (candRootPlan : RALinkedPlan) (candRootStack : Nat)
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack : swStaticStackBound candNvmeProg [] = candNvmeStack)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20)
    (h_root_stack : raStaticStackBound candRootPlan candRootProg
        ((mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks).map RALinkedCallee.toLinkEntry) =
        candRootStack) :
    let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    raStaticStackBound candRootPlan candRootProg
      ((mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry) = candRootStack := by
  dsimp only
  unfold raStaticStackBound
  rw [param_raMaxCalleeCallStack_congr_meta
        (param_callees_metaEq candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack h_arity h_val h_safe h_stack h_stack_lt)]
  exact h_root_stack

private theorem parametric_entryOK
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8)) (candNvmeStack : Nat)
    (candRootProg : StoreWorldProg) (candRootPlan : RALinkedPlan) (candRootStack : Nat)
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack : swStaticStackBound candNvmeProg [] = candNvmeStack)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20)
    (h_root_struct : checkParametricRootStructure candRootProg candNvmeHash = true)
    (h_root_stack : raStaticStackBound candRootPlan candRootProg
        ((mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks).map RALinkedCallee.toLinkEntry) =
        candRootStack)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : candRootStack ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable) :
    let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    EntryOK candRootProg candRootPlan (mkParametricCallees candCallee) init writable stackLimit := by
  dsimp only
  have hRootSafe := parametric_root_safe candNvmeHash candNvmeProg candNvmeBytesChunks candRootProg
    h_arity h_val h_safe h_stack_lt h_root_struct
  have hPreSound := param_swPreMap_sound candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
  have hsafeStmt := checkStoreWorldSafeWithCallees_sound candRootProg
    ((mkParametricCallees (mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt)).map RALinkedCallee.toLinkEntry)
    osStepRootNvmeAuthEntryPre osStepRootNvmeAuthSWPreMap hRootSafe hPreSound init writable hpre
  have hStackEq := parametric_root_static_stack candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack
    candRootProg candRootPlan candRootStack h_arity h_val h_safe h_stack h_stack_lt h_root_stack
  exact ⟨halign, by rw [hStackEq]; exact hstack, hdisj, hsafeStmt.2,
    param_callees_iface candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt⟩

/-! ### Part 6C: Parametric Shipping Image Layout Checker -/

def chunksByteLen (xs : List (List UInt8)) : Nat :=
  xs.foldl (fun acc c => acc + c.length) 0

private theorem chunksByteLen_eq_flatten_length (xs : List (List UInt8)) :
    chunksByteLen xs = xs.flatten.length := by
  unfold chunksByteLen
  have haux : ∀ (acc : Nat) (ys : List (List UInt8)),
      ys.foldl (fun a c => a + c.length) acc = acc + ys.flatten.length := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, List.flatten_cons, List.length_append]
      rw [ih (acc + y.length)]; omega
  simpa using haux 0 xs

private def skipFromListP : Nat → List UInt8 → Option (List UInt8)
  | 0, xs => some xs
  | _ + 1, [] => none
  | k + 1, _ :: xs => skipFromListP k xs

private theorem skipFromListP_sound :
    ∀ (n : Nat) (xs tail : List UInt8),
      skipFromListP n xs = some tail →
      ∃ skipped : List UInt8, skipped.length = n ∧ xs = skipped ++ tail := by
  intro n
  induction n with
  | zero =>
    intro xs tail h
    simp only [skipFromListP, Option.some.injEq] at h
    exact ⟨[], rfl, by simp [h]⟩
  | succ k ih =>
    intro xs tail h
    cases xs with
    | nil => simp [skipFromListP] at h
    | cons y ys =>
      simp only [skipFromListP] at h
      obtain ⟨sk, hlen, heq⟩ := ih ys tail h
      exact ⟨y :: sk, by simp [hlen], by rw [heq]; rfl⟩

private def skipNChunksP : Nat → List (List UInt8) → Option (List UInt8 × List (List UInt8))
  | 0, rest => some ([], rest)
  | _, [] => none
  | n, ch :: rs =>
    if ch.length ≤ n then skipNChunksP (n - ch.length) rs
    else match skipFromListP n ch with
      | none => none
      | some tail => some (tail, rs)

private theorem skipNChunksP_sound :
    ∀ (rest : List (List UInt8)) (n : Nat) (cur' : List UInt8) (rest' : List (List UInt8)),
      skipNChunksP n rest = some (cur', rest') →
      ∃ skipped : List UInt8, skipped.length = n ∧ rest.flatten = skipped ++ (cur' ++ rest'.flatten) := by
  intro rest
  induction rest with
  | nil =>
    intro n cur' rest' h
    cases n with
    | zero =>
      simp only [skipNChunksP, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], rfl, rfl⟩
    | succ _ => simp [skipNChunksP] at h
  | cons ch rs ih =>
    intro n cur' rest' h
    cases n with
    | zero =>
      simp only [skipNChunksP, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], rfl, rfl⟩
    | succ k =>
      simp only [skipNChunksP] at h
      split at h
      · rename_i hle
        obtain ⟨sk, hlen, heq⟩ := ih (k + 1 - ch.length) cur' rest' h
        refine ⟨ch ++ sk, by simp [hlen]; omega, ?_⟩
        rw [List.flatten_cons, heq, List.append_assoc]
      · cases hs : skipFromListP (k + 1) ch with
        | none => rw [hs] at h; cases h
        | some tail =>
          rw [hs] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨sk, hlen, heq⟩ := skipFromListP_sound (k + 1) ch tail hs
          refine ⟨sk, hlen, ?_⟩
          rw [List.flatten_cons, heq, List.append_assoc]

private theorem popFromRestP_eq_flatten :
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

private def matchExactBytesP : List UInt8 → List UInt8 → List (List UInt8) → Option (List UInt8 × List (List UInt8))
  | [], cur, rest => some (cur, rest)
  | e :: es, b :: bs, rest => if b == e then matchExactBytesP es bs rest else none
  | e :: es, [], rest =>
    match X86_64CallLinkSem.popFromRest rest with
    | .none => none
    | .some b bs rs => if b == e then matchExactBytesP es bs rs else none

private theorem matchExactBytesP_sound :
    ∀ (exp cur : List UInt8) (rest : List (List UInt8)) (cur' : List UInt8) (rest' : List (List UInt8)),
      matchExactBytesP exp cur rest = some (cur', rest') →
      cur ++ rest.flatten = exp ++ (cur' ++ rest'.flatten) := by
  intro exp
  induction exp with
  | nil =>
    intro cur rest cur' rest' h
    simp only [matchExactBytesP, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | cons e es ih =>
    intro cur rest cur' rest' h
    cases cur with
    | cons b bs =>
      simp only [matchExactBytesP] at h
      split at h
      · rename_i heq
        have hb : b = e := eq_of_beq heq
        subst hb
        simpa [List.cons_append] using ih bs rest cur' rest' h
      · cases h
    | nil =>
      simp only [matchExactBytesP] at h
      cases hp : X86_64CallLinkSem.popFromRest rest with
      | none => rw [hp] at h; cases h
      | some b bs rs =>
        rw [hp] at h
        dsimp only at h
        split at h
        · rename_i heq
          have hb : b = e := eq_of_beq heq
          subst hb
          have hfl := popFromRestP_eq_flatten rest b bs rs hp
          simpa [hfl, List.cons_append] using ih bs rs cur' rest' h
        · cases h

private def matchCCBytesP : Nat → List UInt8 → List (List UInt8) → Option (List UInt8 × List (List UInt8))
  | 0, cur, rest => some (cur, rest)
  | k + 1, b :: bs, rest => if b == (0xcc : UInt8) then matchCCBytesP k bs rest else none
  | k + 1, [], rest =>
    match X86_64CallLinkSem.popFromRest rest with
    | .none => none
    | .some b bs rs => if b == (0xcc : UInt8) then matchCCBytesP k bs rs else none

private theorem matchCCBytesP_sound :
    ∀ (n : Nat) (cur : List UInt8) (rest : List (List UInt8)) (cur' : List UInt8) (rest' : List (List UInt8)),
      matchCCBytesP n cur rest = some (cur', rest') →
      cur ++ rest.flatten = List.replicate n (0xcc : UInt8) ++ (cur' ++ rest'.flatten) := by
  intro n
  induction n with
  | zero =>
    intro cur rest cur' rest' h
    simp only [matchCCBytesP, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | succ k ih =>
    intro cur rest cur' rest' h
    cases cur with
    | cons b bs =>
      simp only [matchCCBytesP] at h
      split at h
      · rename_i heq
        have hb : b = (0xcc : UInt8) := eq_of_beq heq
        subst hb
        simpa [List.replicate_succ, List.cons_append] using ih bs rest cur' rest' h
      · cases h
    | nil =>
      simp only [matchCCBytesP] at h
      cases hp : X86_64CallLinkSem.popFromRest rest with
      | none => rw [hp] at h; cases h
      | some b bs rs =>
        rw [hp] at h
        dsimp only at h
        split at h
        · rename_i heq
          have hb : b = (0xcc : UInt8) := eq_of_beq heq
          have hfl := popFromRestP_eq_flatten rest b bs rs hp
          subst hb
          simpa [hfl, List.replicate_succ, List.cons_append] using ih bs rs cur' rest' h
        · cases h

private def matchExactChunksP : List (List UInt8) → List UInt8 → List (List UInt8) → Option (List UInt8 × List (List UInt8))
  | [], cur, rest => some (cur, rest)
  | ch :: chs, cur, rest =>
    match matchExactBytesP ch cur rest with
    | none => none
    | some (c1, r1) => matchExactChunksP chs c1 r1

private theorem matchExactChunksP_sound :
    ∀ (chs : List (List UInt8)) (cur : List UInt8) (rest : List (List UInt8))
      (cur' : List UInt8) (rest' : List (List UInt8)),
      matchExactChunksP chs cur rest = some (cur', rest') →
      cur ++ rest.flatten = chs.flatten ++ (cur' ++ rest'.flatten) := by
  intro chs
  induction chs with
  | nil =>
    intro cur rest cur' rest' h
    simp only [matchExactChunksP, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | cons ch restCh ih =>
    intro cur rest cur' rest' h
    simp only [matchExactChunksP] at h
    cases hm : matchExactBytesP ch cur rest with
    | none => rw [hm] at h; cases h
    | some cr =>
      rw [hm] at h
      have h1 := matchExactBytesP_sound ch cur rest cr.1 cr.2 hm
      have h2 := ih cr.1 cr.2 cur' rest' h
      rw [h1, h2, List.flatten_cons, List.append_assoc]

private def checkImageEndP (cur : List UInt8) (rest : List (List UInt8)) : Bool :=
  cur.isEmpty && rest.all List.isEmpty

private theorem checkImageEndP_sound (cur : List UInt8) (rest : List (List UInt8))
    (h : checkImageEndP cur rest = true) :
    cur ++ rest.flatten = [] := by
  unfold checkImageEndP at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  rcases h with ⟨rfl, hrest⟩
  have hfl : rest.flatten = [] := by
    induction rest with
    | nil => rfl
    | cons x xs ih =>
      have hx : x = [] := hrest x (List.mem_cons_self ..)
      have hxs : xs.flatten = [] := ih (fun y hy => hrest y (List.mem_cons_of_mem _ hy))
      simp [hx, hxs]
  simp [hfl]

/-- Executable shipping-image layout checker for ANY candidate NVMe queue child placed at fixed
offset `10368` (`≤ 4096 B`), verifying all `0xCC` inter-child pads and exact placements of
children `0..2` + `candNvmeBytesChunks` with zero trailing bytes! -/
def checkParametricShippingLayout
    (candCallerLen : Nat)
    (candNvmeBytesChunks candLinkedImageChunks : List (List UInt8)) : Bool :=
  if !(candCallerLen ≤ 2976 && chunksByteLen candNvmeBytesChunks ≤ 4096) then false
  else
    match skipNChunksP candCallerLen candLinkedImageChunks with
    | none => false
    | some (c0, r0) =>
      match matchCCBytesP (2976 - candCallerLen) c0 r0 with
      | none => false
      | some (c1, r1) =>
        match matchExactChunksP childBytesChunks_0 c1 r1 with
        | none => false
        | some (c2, r2) =>
          match matchCCBytesP 7 c2 r2 with
          | none => false
          | some (c3, r3) =>
            match matchExactChunksP childBytesChunks_1 c3 r3 with
            | none => false
            | some (c4, r4) =>
              match matchCCBytesP 9 c4 r4 with
              | none => false
              | some (c5, r5) =>
                match matchExactChunksP childBytesChunks_2 c5 r5 with
                | none => false
                | some (c6, r6) =>
                  match matchCCBytesP 8 c6 r6 with
                  | none => false
                  | some (c7, r7) =>
                    match matchExactChunksP candNvmeBytesChunks c7 r7 with
                    | none => false
                    | some (c8, r8) => checkImageEndP c8 r8

theorem checkParametricShippingLayout_candA :
    checkParametricShippingLayout 2966 childBytesChunks_3 osStepRootNvmeAuthImageChunks = true := rfl

private theorem p_child0_bytes_len : childBytesChunks_0.flatten.length = 569 := by
  rw [← chunksByteLen_eq_flatten_length]; rfl
private theorem p_child1_bytes_len : childBytesChunks_1.flatten.length = 2727 := by
  rw [← chunksByteLen_eq_flatten_length]; rfl
private theorem p_child2_bytes_len : childBytesChunks_2.flatten.length = 4072 := by
  rw [← chunksByteLen_eq_flatten_length]; rfl

private theorem p_hasBytesAt_of_prefix_mid {code : List UInt8} (pre mid suf : List UInt8) {off : Nat}
    (hcode : code = pre ++ (mid ++ suf)) (hoff : pre.length = off) :
    hasBytesAt code off mid := by
  unfold hasBytesAt
  rw [hcode, ← hoff]
  have hd1 : (pre ++ (mid ++ suf)).drop pre.length = mid ++ suf := List.drop_left
  have hd2 : (pre ++ (mid ++ suf)).drop (pre.length + mid.length) = suf := by
    rw [← List.drop_drop, hd1, List.drop_left]
  rw [hd1, hd2]

private theorem checkParametricShippingLayout_sound
    {candCallerLen : Nat} {candNvmeBytesChunks candLinkedImageChunks : List (List UInt8)}
    (h : checkParametricShippingLayout candCallerLen candNvmeBytesChunks candLinkedImageChunks = true) :
    let linkedBytes := candLinkedImageChunks.flatten
    let candNvmeBytes := candNvmeBytesChunks.flatten
    candNvmeBytes.length ≤ 4096 ∧
    linkedBytes.length = 10368 + candNvmeBytes.length ∧
    hasBytesAt linkedBytes candCallerLen (List.replicate (2976 - candCallerLen) (0xcc : UInt8)) ∧
    hasBytesAt linkedBytes 2976 childBytesChunks_0.flatten ∧
    hasBytesAt linkedBytes 3545 (List.replicate 7 (0xcc : UInt8)) ∧
    hasBytesAt linkedBytes 3552 childBytesChunks_1.flatten ∧
    hasBytesAt linkedBytes 6279 (List.replicate 9 (0xcc : UInt8)) ∧
    hasBytesAt linkedBytes 6288 childBytesChunks_2.flatten ∧
    hasBytesAt linkedBytes 10360 (List.replicate 8 (0xcc : UInt8)) ∧
    hasBytesAt linkedBytes 10368 candNvmeBytes := by
  unfold checkParametricShippingLayout at h
  by_cases hbounds : (candCallerLen ≤ 2976 && chunksByteLen candNvmeBytesChunks ≤ 4096) = true
  · simp only [hbounds, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
    rcases hbounds with ⟨hcallerLe, hnvmeLenLe⟩
    rw [chunksByteLen_eq_flatten_length] at hnvmeLenLe
    cases h0 : skipNChunksP candCallerLen candLinkedImageChunks with
    | none => rw [h0] at h; cases h
    | some p0 =>
      rcases p0 with ⟨c0, r0⟩
      rw [h0] at h; dsimp only at h
      cases h1 : matchCCBytesP (2976 - candCallerLen) c0 r0 with
      | none => rw [h1] at h; cases h
      | some p1 =>
        rcases p1 with ⟨c1, r1⟩
        rw [h1] at h; dsimp only at h
        cases h2 : matchExactChunksP childBytesChunks_0 c1 r1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨c2, r2⟩
          rw [h2] at h; dsimp only at h
          cases h3 : matchCCBytesP 7 c2 r2 with
          | none => rw [h3] at h; cases h
          | some p3 =>
            rcases p3 with ⟨c3, r3⟩
            rw [h3] at h; dsimp only at h
            cases h4 : matchExactChunksP childBytesChunks_1 c3 r3 with
            | none => rw [h4] at h; cases h
            | some p4 =>
              rcases p4 with ⟨c4, r4⟩
              rw [h4] at h; dsimp only at h
              cases h5 : matchCCBytesP 9 c4 r4 with
              | none => rw [h5] at h; cases h
              | some p5 =>
                rcases p5 with ⟨c5, r5⟩
                rw [h5] at h; dsimp only at h
                cases h6 : matchExactChunksP childBytesChunks_2 c5 r5 with
                | none => rw [h6] at h; cases h
                | some p6 =>
                  rcases p6 with ⟨c6, r6⟩
                  rw [h6] at h; dsimp only at h
                  cases h7 : matchCCBytesP 8 c6 r6 with
                  | none => rw [h7] at h; cases h
                  | some p7 =>
                    rcases p7 with ⟨c7, r7⟩
                    rw [h7] at h; dsimp only at h
                    cases h8 : matchExactChunksP candNvmeBytesChunks c7 r7 with
                    | none => rw [h8] at h; cases h
                    | some p8 =>
                      rcases p8 with ⟨c8, r8⟩
                      rw [h8] at h; dsimp only at h
                      obtain ⟨sk, hskLen, he0⟩ := skipNChunksP_sound candLinkedImageChunks candCallerLen c0 r0 h0
                      have he1 := matchCCBytesP_sound (2976 - candCallerLen) c0 r0 c1 r1 h1
                      have he2 := matchExactChunksP_sound childBytesChunks_0 c1 r1 c2 r2 h2
                      have he3 := matchCCBytesP_sound 7 c2 r2 c3 r3 h3
                      have he4 := matchExactChunksP_sound childBytesChunks_1 c3 r3 c4 r4 h4
                      have he5 := matchCCBytesP_sound 9 c4 r4 c5 r5 h5
                      have he6 := matchExactChunksP_sound childBytesChunks_2 c5 r5 c6 r6 h6
                      have he7 := matchCCBytesP_sound 8 c6 r6 c7 r7 h7
                      have he8 := matchExactChunksP_sound candNvmeBytesChunks c7 r7 c8 r8 h8
                      have he9 := checkImageEndP_sound c8 r8 h
                      let pad0 := List.replicate (2976 - candCallerLen) (0xcc : UInt8)
                      let b0 := childBytesChunks_0.flatten
                      let pad1 := List.replicate 7 (0xcc : UInt8)
                      let b1 := childBytesChunks_1.flatten
                      let pad2 := List.replicate 9 (0xcc : UInt8)
                      let b2 := childBytesChunks_2.flatten
                      let pad3 := List.replicate 8 (0xcc : UInt8)
                      let b3 := candNvmeBytesChunks.flatten
                      have hfull : candLinkedImageChunks.flatten =
                          sk ++ (pad0 ++ (b0 ++ (pad1 ++ (b1 ++ (pad2 ++ (b2 ++ (pad3 ++ (b3 ++ [])))))))) := by
                        rw [he0, he1, he2, he3, he4, he5, he6, he7, he8, he9]
                      have hlen : candLinkedImageChunks.flatten.length = 10368 + b3.length := by
                        rw [hfull]
                        simp only [List.length_append, List.length_replicate, List.length_nil,
                          hskLen, p_child0_bytes_len, p_child1_bytes_len, p_child2_bytes_len,
                          pad0, b0, pad1, b1, pad2, b2, pad3]
                        omega
                      refine ⟨hnvmeLenLe, hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                      · exact p_hasBytesAt_of_prefix_mid sk pad0 _ hfull hskLen
                      · exact p_hasBytesAt_of_prefix_mid (sk ++ pad0) b0 _
                          (by rw [hfull, List.append_assoc])
                          (by simp only [List.length_append, List.length_replicate, hskLen, pad0]; omega)
                      · exact p_hasBytesAt_of_prefix_mid (sk ++ pad0 ++ b0) pad1 (b1 ++ (pad2 ++ (b2 ++ (pad3 ++ (b3 ++ [])))))
                          (by rw [hfull]; simp only [List.append_assoc])
                          (by simp only [List.length_append, List.length_replicate, hskLen, p_child0_bytes_len, pad0, b0]; omega)
                      · exact p_hasBytesAt_of_prefix_mid (sk ++ pad0 ++ b0 ++ pad1) b1 (pad2 ++ (b2 ++ (pad3 ++ (b3 ++ []))))
                          (by rw [hfull]; simp only [List.append_assoc])
                          (by simp only [List.length_append, List.length_replicate, hskLen, p_child0_bytes_len, pad0, b0, pad1]; omega)
                      · exact p_hasBytesAt_of_prefix_mid (sk ++ pad0 ++ b0 ++ pad1 ++ b1) pad2 (b2 ++ (pad3 ++ (b3 ++ [])))
                          (by rw [hfull]; simp only [List.append_assoc])
                          (by simp only [List.length_append, List.length_replicate, hskLen, p_child0_bytes_len, p_child1_bytes_len, pad0, b0, pad1, b1]; omega)
                      · exact p_hasBytesAt_of_prefix_mid (sk ++ pad0 ++ b0 ++ pad1 ++ b1 ++ pad2) b2 (pad3 ++ (b3 ++ []))
                          (by rw [hfull]; simp only [List.append_assoc])
                          (by simp only [List.length_append, List.length_replicate, hskLen, p_child0_bytes_len, p_child1_bytes_len, pad0, b0, pad1, b1, pad2]; omega)
                      · exact p_hasBytesAt_of_prefix_mid (sk ++ pad0 ++ b0 ++ pad1 ++ b1 ++ pad2 ++ b2) pad3 (b3 ++ [])
                          (by rw [hfull]; simp only [List.append_assoc])
                          (by simp only [List.length_append, List.length_replicate, hskLen, p_child0_bytes_len, p_child1_bytes_len, p_child2_bytes_len, pad0, b0, pad1, b1, pad2, b2]; omega)
                      · exact p_hasBytesAt_of_prefix_mid (sk ++ pad0 ++ b0 ++ pad1 ++ b1 ++ pad2 ++ b2 ++ pad3) b3 []
                          (by rw [hfull]; simp only [List.append_assoc])
                          (by simp only [List.length_append, List.length_replicate, hskLen, p_child0_bytes_len, p_child1_bytes_len, p_child2_bytes_len, pad0, b0, pad1, b1, pad2, b2, pad3]; omega)
  · have hbf : (candCallerLen ≤ 2976 && chunksByteLen candNvmeBytesChunks ≤ 4096) = false :=
      Bool.eq_false_iff.mpr hbounds
    simp only [hbf, Bool.not_false, ↓reduceIte] at h
    cases h

/-! ### Part 6D: `RAConfigOK` & Parametric Event-3 Trace and Behavioral Reduction -/

private theorem p_inAnyRangeSpanB_1_implies_exists_inRange {addr : BitVec 64} {ranges : List MemRange}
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

private theorem p_readU64_congr_of_spanInRanges {a1 : BitVec 64} {len : Nat}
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
  obtain ⟨r, hr, hin⟩ := p_inAnyRangeSpanB_1_implies_exists_inRange hsub
  have haddr : a1 + BitVec.ofNat 64 off + BitVec.ofNat 64 k = a1 + BitVec.ofNat 64 (off + k) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [haddr]
  exact hmem _ ⟨r, List.mem_append_left writable hr, hin⟩

private theorem p_nvmeStateRange_subset_writable {world : BitVec 64} {writable : List MemRange}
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
  obtain ⟨r, hr, hin⟩ := p_inAnyRangeSpanB_1_implies_exists_inRange hsub
  have haEq : world + BitVec.ofNat 64 (8192 + d) = a := by
    have hsum : BitVec.ofNat 64 (8192 + d) = 8192#64 + (a - (world + 8192#64)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h8k : (8192 : Nat) % 2 ^ 64 = 8192 := rfl
      rw [h8k]
    rw [hsum, ← BitVec.add_assoc, BitVec.add_comm (world + 8192#64), BitVec.sub_add_cancel]
  rw [← haEq]
  exact ⟨r, hr, hin⟩

private theorem p_ioSubRange_subset_writable {io : BitVec 64} {writable : List MemRange}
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
  obtain ⟨r, hr, hin⟩ := p_inAnyRangeSpanB_1_implies_exists_inRange hsub
  have haEq : io + BitVec.ofNat 64 (off + d) = a := by
    have hsum : BitVec.ofNat 64 (off + d) = BitVec.ofNat 64 off + (a - (io + BitVec.ofNat 64 off)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hsum, ← BitVec.add_assoc, BitVec.add_comm (io + BitVec.ofNat 64 off), BitVec.sub_add_cancel]
  rw [← haEq]
  exact ⟨r, hr, hin⟩

private theorem parametric_realNvmeAuthCfg_ok
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8))
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)
    (hworldWrap : init.rdi.toNat + 16384 < 2 ^ 64) :
    let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    RAConfigOK (realNvmeAuthCfg init.rdi) (mkParametricCallees candCallee) init writable stackLimit where
  arityOk := by
    intro idx e hget a0 a1 a2 a3 b0 b1 b2 b3 mem h0 h1 h2 h3
    have harity : e.contract.arity = 4 := by
      rcases idx with _ | _ | _ | _ | k
      · simp only [mkParametricCallees, List.map_cons, List.map_nil, List.getElem?_cons_zero,
          Option.some.injEq] at hget; subst hget
        simp only [realBootInitCallee, realBootInitSWCallee, RALinkedCallee.toLinkEntry,
          RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract, storeWorldToCalleeContract]
      · simp only [mkParametricCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        simp only [realCapArenaCallee, realCapArenaSWCallee, RALinkedCallee.toLinkEntry,
          RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract, storeWorldToCalleeContract]
      · simp only [mkParametricCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        simp only [realGpuAuthCallee, realGpuAuthSWCallee, RALinkedCallee.toLinkEntry,
          RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract, storeWorldToCalleeContract]
      · simp only [mkParametricCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        simp only [mkCandNvmeCallee, mkCandNvmeSWCallee, RALinkedCallee.toLinkEntry,
          RALinkedCallee.ofLinkedCallee, store_world_to_callee_contract, storeWorldToCalleeContract]
      · simp only [mkParametricCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
          List.getElem?_nil] at hget; cases hget
    rw [harity] at h0 h1 h2 h3
    rw [h0 (by decide), h1 (by decide), h2 (by decide), h3 (by decide)]
  memLocal := by
    intro idx e hget a0 a1 a2 a3 m1 m2 hmem hpreE
    rcases idx with _ | _ | _ | _ | k
    · rfl
    · simp only [mkParametricCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      unfold realNvmeAuthCfg
      simp only [show (0 + 1 == 0) = false by decide, show (0 + 1 == 1) = true by decide,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hop : (a2 == 2#64) = true
      · simp only [hop, ↓reduceIte]
        have hpreRaw : SWEntryPreSatRaw childPre_1 a0 a1 a2 a3 init.readable writable := by
          rw [RALinkedCallee.toLinkEntry, p_realCapArena_precond_eq] at hpreE; exact hpreE
        have hioSpan : spanInRanges a1 64#64 init.readable := by
          have h := hpreRaw.2.1 (1, 64) (by simp [childPre_1])
          simpa [argAt4] using h.2.1
        have h0 := p_readU64_congr_of_spanInRanges (len := 64) (off := 0) hioSpan (by decide) (by omega) hmem
        have h8 := p_readU64_congr_of_spanInRanges (len := 64) (off := 8) hioSpan (by decide) (by omega) hmem
        have h16 := p_readU64_congr_of_spanInRanges (len := 64) (off := 16) hioSpan (by decide) (by omega) hmem
        have h24 := p_readU64_congr_of_spanInRanges (len := 64) (off := 24) hioSpan (by decide) (by omega) hmem
        have hrc := (realCapArena_iface.2.2 a0 a1 a2 a3 m1 m2 init.readable writable hmem hpreE).2.1
        rw [p_realCapArena_specRet_eq, p_realCapArena_specRet_eq] at hrc
        rw [h0, h8, h16, h24, hrc]
      · simp only [hop, Bool.false_eq_true, ↓reduceIte]
    · rfl
    · simp only [mkParametricCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      unfold realNvmeAuthCfg
      simp only [show (0 + 1 + 1 + 1 == 0) = false by decide, show (0 + 1 + 1 + 1 == 1) = false by decide,
        show (0 + 1 + 1 + 1 == 2) = false by decide, show (0 + 1 + 1 + 1 == 3) = true by decide,
        Bool.false_eq_true, ↓reduceIte]
      have hpreRaw : SWEntryPreSatRaw childPre_3 a0 a1 a2 a3 init.readable writable := by
        rw [RALinkedCallee.toLinkEntry, p_candNvme_precond_eq] at hpreE; exact hpreE
      have hioSpan : spanInRanges a1 128#64 init.readable := by
        have h := hpreRaw.2.1 (1, 128) (by simp [childPre_3])
        simpa [argAt4] using h.2.1
      have h0 := p_readU64_congr_of_spanInRanges (len := 128) (off := 0) hioSpan (by decide) (by omega) hmem
      have h8 := p_readU64_congr_of_spanInRanges (len := 128) (off := 8) hioSpan (by decide) (by omega) hmem
      have h24 := p_readU64_congr_of_spanInRanges (len := 128) (off := 24) hioSpan (by decide) (by omega) hmem
      rw [h0, h8, h24]
    · simp only [mkParametricCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
        List.getElem?_nil] at hget; cases hget
  stackDisj := by
    apply protectedRegionsDisjointFromStack_of_subranges_writable hdisj
    intro p hp a ha
    simp only [realNvmeAuthCfg, List.mem_singleton] at hp
    subst hp
    have hworldW : spanInRanges init.rdi 16384#64 writable := by
      have h := hpre.2.1 (0, 16384) (by simp [osStepRootNvmeAuthEntryPre])
      simpa [argAt4] using h.2.2
    exact p_nvmeStateRange_subset_writable hworldWrap hworldW a ha

/-! #### General Transfer for Non-NVMe-Sink Executions & Authorized Branch Reduction -/

private theorem evalStoreWorldStmtWithEvents_eq_of_no_nvmeSink
    (world : BitVec 64) {lt1 lt2 : List LinkEntry}
    (hagree : ∀ i : Nat, i ≠ 3 → lt1[i]? = lt2[i]?)
    (h3both : lt1[3]?.isSome = true ∧ lt2[3]?.isSome = true) :
    ∀ (stmt : StoreWorldStmt) (env : SlotEnv) (w : World),
      (evalStoreWorldStmtWithEvents (realNvmeAuthCfg world) lt1 stmt env w).2.2.countP isNvmeSinkEvent = 0 →
      evalStoreWorldStmtWithEvents (realNvmeAuthCfg world) lt2 stmt env w =
      evalStoreWorldStmtWithEvents (realNvmeAuthCfg world) lt1 stmt env w := by
  intro stmt
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _
  | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _ =>
    intro _ _ _; rfl
  | call dst idx h args | callSW dst idx h args =>
    intro env w hzero
    by_cases h3 : idx = 3
    · subst h3
      simp only [evalStoreWorldStmtWithEvents] at hzero
      cases hg : lt1[3]? with
      | none => rw [hg] at h3both; cases h3both.1
      | some e =>
        rw [hg] at hzero
        simp only [realNvmeAuthCfg, show (3 == 0) = false by decide, show (3 == 1) = false by decide,
          show (3 == 2) = false by decide, show (3 == 3) = true by decide, Bool.false_eq_true, ↓reduceIte,
          List.countP_cons, List.countP_nil, isNvmeSinkEvent, beq_self_eq_true, ↓reduceIte] at hzero
        omega
    · simp only [evalStoreWorldStmtWithEvents, ← hagree idx h3]
  | ifNz cond t e iht ihe =>
    intro env w hzero
    simp only [evalStoreWorldStmtWithEvents] at hzero ⊢
    split at hzero
    · rename_i hc; simp only [hc, ↓reduceIte]; exact iht env w hzero
    · rename_i hc; simp only [hc]; exact ihe env w hzero
  | forLoop cnt it body ihb =>
    intro env w hzero
    simp only [evalStoreWorldStmtWithEvents] at hzero ⊢
    have hiter : ∀ (base k : Nat) (e0 : SlotEnv) (w0 : World),
        (NobleAuthorityInterfaceSem.evalSWForIterWithEvents
          (fun i e1 w1 =>
            let r := evalStoreWorldStmtWithEvents (realNvmeAuthCfg world) lt1 body e1 w1
            (updateSlot r.1 it (i + 1#64), r.2.1, r.2.2)) base k e0 w0).2.2.countP isNvmeSinkEvent = 0 →
        NobleAuthorityInterfaceSem.evalSWForIterWithEvents
          (fun i e1 w1 =>
            let r := evalStoreWorldStmtWithEvents (realNvmeAuthCfg world) lt2 body e1 w1
            (updateSlot r.1 it (i + 1#64), r.2.1, r.2.2)) base k e0 w0 =
        NobleAuthorityInterfaceSem.evalSWForIterWithEvents
          (fun i e1 w1 =>
            let r := evalStoreWorldStmtWithEvents (realNvmeAuthCfg world) lt1 body e1 w1
            (updateSlot r.1 it (i + 1#64), r.2.1, r.2.2)) base k e0 w0 := by
      intro base k
      induction k generalizing base with
      | zero => intro _ _ _; rfl
      | succ k ihk =>
        intro e0 w0 hz
        simp only [NobleAuthorityInterfaceSem.evalSWForIterWithEvents] at hz ⊢
        cases hb : evalStoreWorldStmtWithEvents (realNvmeAuthCfg world) lt1 body e0 w0 with
        | mk eb wlb =>
          rcases wlb with ⟨wb, lb⟩
          rw [hb] at hz
          cases htail : NobleAuthorityInterfaceSem.evalSWForIterWithEvents
              (fun i e1 w1 =>
                let r := evalStoreWorldStmtWithEvents (realNvmeAuthCfg world) lt1 body e1 w1
                (updateSlot r.1 it (i + 1#64), r.2.1, r.2.2))
              (base + 1) k (updateSlot eb it (BitVec.ofNat 64 base + 1#64)) wb with
          | mk et wlt =>
            rcases wlt with ⟨wt, lt_ev⟩
            rw [htail] at hz
            dsimp only at hz
            rw [List.countP_append] at hz
            have hz1 : (evalStoreWorldStmtWithEvents (realNvmeAuthCfg world) lt1 body e0 w0).2.2.countP isNvmeSinkEvent = 0 := by
              rw [hb]; dsimp only; omega
            have hz2 : (NobleAuthorityInterfaceSem.evalSWForIterWithEvents
                (fun i e1 w1 =>
                  let r := evalStoreWorldStmtWithEvents (realNvmeAuthCfg world) lt1 body e1 w1
                  (updateSlot r.1 it (i + 1#64), r.2.1, r.2.2))
                (base + 1) k (updateSlot eb it (BitVec.ofNat 64 base + 1#64)) wb).2.2.countP isNvmeSinkEvent = 0 := by
              rw [htail]; dsimp only; omega
            rw [ihb e0 w0 hz1, hb]
            dsimp only
            rw [ihk (base + 1) (updateSlot eb it (BitVec.ofNat 64 base + 1#64)) wb hz2, htail]
    exact hiter 0 (env cnt).toNat (updateSlot env it 0#64) w hzero
  | pair s1 s2 ih1 ih2 =>
    intro env w hzero
    simp only [evalStoreWorldStmtWithEvents] at hzero ⊢
    cases h1 : evalStoreWorldStmtWithEvents (realNvmeAuthCfg world) lt1 s1 env w with
    | mk e1 wl1 =>
      rcases wl1 with ⟨w1, ev1⟩
      rw [h1] at hzero
      cases h2 : evalStoreWorldStmtWithEvents (realNvmeAuthCfg world) lt1 s2 e1 w1 with
      | mk e2 wl2 =>
        rcases wl2 with ⟨w2, ev2⟩
        rw [h2] at hzero
        dsimp only at hzero
        rw [List.countP_append] at hzero
        have heq1 := ih1 env w (by rw [h1]; dsimp only; omega)
        rw [heq1, h1]
        dsimp only
        have heq2 := ih2 e1 w1 (by rw [h2]; dsimp only; omega)
        rw [heq2, h2]

private theorem p_spanOverlapsRangeAux_false_of_all_outside
    {addr : BitVec 64} {rng : MemRange} :
    ∀ (off rem : Nat),
      (∀ k : Nat, off ≤ k → k < off + rem → inRangeB (addr + BitVec.ofNat 64 k) rng = false) →
      spanOverlapsRangeAux addr rng off rem = false
  | _, 0, _ => rfl
  | off, rem + 1, h => by
    simp only [spanOverlapsRangeAux, h off (Nat.le_refl _) (by omega), Bool.false_or]
    exact p_spanOverlapsRangeAux_false_of_all_outside (off + 1) rem (fun k hk1 hk2 => h k (by omega) (by omega))

private theorem p_inRangeB_nvme_false_of_nat {world a : BitVec 64}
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

private theorem p_spanOverlaps_nvme_false_io {world io : BitVec 64} {off : Nat}
    (hdisj : RootArenaDisjoint world io) (hoff : off + 8 ≤ 128) :
    spanOverlapsRangeB (io + BitVec.ofNat 64 off) 8 (nvmeStateRange world) = false := by
  have hio := hdisj.2.1
  unfold spanOverlapsRangeB
  apply p_spanOverlapsRangeAux_false_of_all_outside
  intro k _ hk
  apply p_inRangeB_nvme_false_of_nat hdisj.1
  have hnat : (io + BitVec.ofNat 64 off + BitVec.ofNat 64 k).toNat = io.toNat + off + k := by
    have h1 : (io + BitVec.ofNat 64 off).toNat = io.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hnat]
  rcases hdisj.2.2 with hle | hge <;> omega

private theorem p_spanOverlaps_nvme_false_rootHdr {world : BitVec 64} {off : Nat}
    (hworld : world.toNat + 16384 < 2 ^ 64) (hoff : off + 8 ≤ 64) :
    spanOverlapsRangeB ((world + 0x8c0#64) + BitVec.ofNat 64 off) 8 (nvmeStateRange world) = false := by
  unfold spanOverlapsRangeB
  apply p_spanOverlapsRangeAux_false_of_all_outside
  intro k _ hk
  apply p_inRangeB_nvme_false_of_nat hworld
  have h0x : (0x8c0#64 : BitVec 64).toNat = 2240 := rfl
  have h1 : (world + 0x8c0#64).toNat = world.toNat + 2240 := by
    rw [BitVec.toNat_add, h0x, Nat.mod_eq_of_lt (by omega)]
  have h2 : ((world + 0x8c0#64) + BitVec.ofNat 64 off).toNat = world.toNat + 2240 + off := by
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h3 : ((world + 0x8c0#64) + BitVec.ofNat 64 off + BitVec.ofNat 64 k).toNat = world.toNat + 2240 + off + k := by
    rw [BitVec.toNat_add, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h3]; left; omega

private theorem p_protectedRead_nvme_io_nil {world io : BitVec 64} {off : Nat}
    (hdisj : RootArenaDisjoint world io) (hoff : off + 8 ≤ 128) :
    protectedReadEvents [(nvmeStateRegionId, nvmeStateRange world)] (io + BitVec.ofNat 64 off) 8 = [] := by
  simp [protectedReadEvents, p_spanOverlaps_nvme_false_io hdisj hoff]

private theorem p_protectedWrite_nvme_io_nil {world io val : BitVec 64} {off : Nat}
    (hdisj : RootArenaDisjoint world io) (hoff : off + 8 ≤ 128) :
    protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)] (io + BitVec.ofNat 64 off) 8 val = [] := by
  simp [protectedWriteEvents, p_spanOverlaps_nvme_false_io hdisj hoff]

private theorem p_protectedRead_nvme_rootHdr_nil {world : BitVec 64} {off : Nat}
    (hworld : world.toNat + 16384 < 2 ^ 64) (hoff : off + 8 ≤ 64) :
    protectedReadEvents [(nvmeStateRegionId, nvmeStateRange world)] ((world + 0x8c0#64) + BitVec.ofNat 64 off) 8 = [] := by
  simp [protectedReadEvents, p_spanOverlaps_nvme_false_rootHdr hworld hoff]

private theorem p_protectedWrite_nvme_rootHdr_nil {world val : BitVec 64} {off : Nat}
    (hworld : world.toNat + 16384 < 2 ^ 64) (hoff : off + 8 ≤ 64) :
    protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)] ((world + 0x8c0#64) + BitVec.ofNat 64 off) 8 val = [] := by
  simp [protectedWriteEvents, p_spanOverlaps_nvme_false_rootHdr hworld hoff]

private theorem p_writeU64_outside_of_span_false {m : Mem} {addr val a : BitVec 64} {rng : MemRange}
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

private theorem p_writeU64_outside_nat {m : Mem} {addr a v : BitVec 64}
    (haddr : addr.toNat + 8 < 2 ^ 64)
    (hout : a.toNat < addr.toNat ∨ addr.toNat + 8 ≤ a.toNat) :
    writeU64 m addr v a = m a := by
  rw [← writeMem64Le_eq_writeU64]
  apply writeMem64Le_outside
  intro k hk heq
  have hn := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
  omega

private theorem p_readU64_congr_bytes {m1 m2 : Mem} {addr : BitVec 64}
    (h : ∀ k : Nat, k < 8 → m1 (addr + BitVec.ofNat 64 k) = m2 (addr + BitVec.ofNat 64 k)) :
    readU64 m1 addr = readU64 m2 addr := by
  rw [← readMem64Le_eq_readU64 m1, ← readMem64Le_eq_readU64 m2]
  exact readMem64Le_congr h

private theorem p_readU64_writeU64_eq (m : Mem) (addr v : BitVec 64) :
    readU64 (writeU64 m addr v) addr = v := by
  rw [← readMem64Le_eq_readU64, ← writeMem64Le_eq_writeU64]
  exact readMem64Le_writeMem64Le_eq m addr v

private theorem p_readU64_writeU64_of_nat_disj (m : Mem) {a1 a2 v : BitVec 64}
    (h1 : a1.toNat + 8 < 2 ^ 64) (h2 : a2.toNat + 8 < 2 ^ 64)
    (hsep : a1.toNat + 8 ≤ a2.toNat ∨ a2.toNat + 8 ≤ a1.toNat) :
    readU64 (writeU64 m a2 v) a1 = readU64 m a1 := by
  apply p_readU64_congr_bytes
  intro k hk
  apply p_writeU64_outside_nat h2
  have hnat : (a1 + BitVec.ofNat 64 k).toNat = a1.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hnat]; rcases hsep with h | h <;> omega

private theorem p_readU64_memPreCheck_slots {mem : Mem} {io : BitVec 64}
    (hio : io.toNat + 128 < 2 ^ 64) :
    let mPre := memPreCheckEvent3 mem io
    readU64 mPre (io + 0#64) = readU64 mem (io + 0#64) ∧
    readU64 mPre (io + 8#64) = readU64 mem (io + 8#64) ∧
    readU64 mPre (io + 16#64) = schemeBlk ∧
    readU64 mPre (io + 24#64) = requiredNvmeRight (readU64 mem (io + 24#64)) (readU64 mem (io + 32#64)) := by
  have hioOff : ∀ d : Nat, d ≤ 32 → (io + BitVec.ofNat 64 d).toNat = io.toNat + d := by
    intro d hd; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold memPreCheckEvent3; dsimp only
  refine ⟨?_, ?_, ?_, p_readU64_writeU64_eq _ _ _⟩
  · rw [p_readU64_writeU64_of_nat_disj _ (by rw [hioOff 0 (by omega)]; omega) (by rw [hioOff 24 (by omega)]; omega)
          (by rw [hioOff 0 (by omega), hioOff 24 (by omega)]; left; omega),
        p_readU64_writeU64_of_nat_disj _ (by rw [hioOff 0 (by omega)]; omega) (by rw [hioOff 16 (by omega)]; omega)
          (by rw [hioOff 0 (by omega), hioOff 16 (by omega)]; left; omega)]
  · rw [p_readU64_writeU64_of_nat_disj _ (by rw [hioOff 8 (by omega)]; omega) (by rw [hioOff 24 (by omega)]; omega)
          (by rw [hioOff 8 (by omega), hioOff 24 (by omega)]; left; omega),
        p_readU64_writeU64_of_nat_disj _ (by rw [hioOff 8 (by omega)]; omega) (by rw [hioOff 16 (by omega)]; omega)
          (by rw [hioOff 8 (by omega), hioOff 16 (by omega)]; left; omega)]
  · rw [p_readU64_writeU64_of_nat_disj _ (by rw [hioOff 16 (by omega)]; omega) (by rw [hioOff 24 (by omega)]; omega)
          (by rw [hioOff 16 (by omega), hioOff 24 (by omega)]; left; omega),
        p_readU64_writeU64_eq]

private theorem p_requiredNvmeRight_bit_eq (subOp opcode : BitVec 64) :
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

private theorem p_evalSW_nop (cfg lt env w) :
    evalStoreWorldStmtWithEvents cfg lt .nop env w = (env, w, []) := rfl
private theorem p_evalSW_copy (cfg lt dst src env w) :
    evalStoreWorldStmtWithEvents cfg lt (.copy dst src) env w = (updateSlot env dst (env src), w, []) := rfl
private theorem p_evalSW_binOp (cfg lt op dst lhs rhs env w) :
    evalStoreWorldStmtWithEvents cfg lt (.binOp op dst lhs rhs) env w =
    (updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs)), w, []) := rfl
private theorem p_evalSW_load (cfg lt rc lw dst base idx env w) :
    evalStoreWorldStmtWithEvents cfg lt (.load rc lw dst base idx) env w =
    (updateSlot env dst (readLoadWidth w.mem (env base + env idx) lw), w,
     protectedReadEvents cfg.protectedRegions (env base + env idx) lw.byteWidth) := rfl
private theorem p_evalSW_store (cfg lt rc sw base idx val env w) :
    evalStoreWorldStmtWithEvents cfg lt (.store rc sw base idx val) env w =
    (env, { mem := writeStoreWidth w.mem (env base + env idx) sw (env val) },
     protectedWriteEvents cfg.protectedRegions (env base + env idx) sw.byteWidth (env val)) := rfl
private theorem p_evalSW_callSW (cfg lt dst idx h args env w) :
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
private theorem p_evalSW_pair (cfg lt s1 s2 env w) :
    evalStoreWorldStmtWithEvents cfg lt (.pair s1 s2) env w =
    match evalStoreWorldStmtWithEvents cfg lt s1 env w with
    | (env1, w1, ev1) =>
      match evalStoreWorldStmtWithEvents cfg lt s2 env1 w1 with
      | (env2, w2, ev2) => (env2, w2, ev1 ++ ev2) := rfl
private theorem p_evalSW_ifNz_false (cfg lt cond t e env w) (h : (env cond != 0#64) = false) :
    evalStoreWorldStmtWithEvents cfg lt (.ifNz cond t e) env w =
    evalStoreWorldStmtWithEvents cfg lt e env w := by
  simp only [evalStoreWorldStmtWithEvents, h, Bool.false_eq_true, ↓reduceIte]
private theorem p_evalSW_ifNz_true (cfg lt cond t e env w) (h : (env cond != 0#64) = true) :
    evalStoreWorldStmtWithEvents cfg lt (.ifNz cond t e) env w =
    evalStoreWorldStmtWithEvents cfg lt t env w := by
  simp only [evalStoreWorldStmtWithEvents, h, ↓reduceIte]

private def pStmtLeft : StoreWorldStmt → StoreWorldStmt
  | .pair s1 _ => s1
  | s => s
private def pStmtRight : StoreWorldStmt → StoreWorldStmt
  | .pair _ s2 => s2
  | s => s
private def pStmtIfThen : StoreWorldStmt → StoreWorldStmt
  | .ifNz _ t _ => t
  | s => s
private def pStmtIfElse : StoreWorldStmt → StoreWorldStmt
  | .ifNz _ _ e => e
  | s => s

private def pSreamble1 : StoreWorldStmt := pStmtLeft osStepRootNvmeAuthProg.body
private def pSreamble2 : StoreWorldStmt := pStmtLeft (pStmtRight osStepRootNvmeAuthProg.body)
private def pSreamble3 : StoreWorldStmt := pStmtLeft (pStmtRight (pStmtRight osStepRootNvmeAuthProg.body))
private def pRestBody  : StoreWorldStmt := pStmtRight (pStmtRight (pStmtRight osStepRootNvmeAuthProg.body))
private def pEv0If     : StoreWorldStmt := pStmtLeft (pStmtRight (pStmtLeft pRestBody))
private def pEv0Branch : StoreWorldStmt := pStmtIfThen pEv0If
private def pAfter0    : StoreWorldStmt := pStmtIfElse pEv0If
private def pEv1Branch : StoreWorldStmt := pStmtIfThen (pStmtRight pAfter0)
private def pAfter1    : StoreWorldStmt := pStmtIfElse (pStmtRight pAfter0)
private def pEv2Branch : StoreWorldStmt := pStmtIfThen (pStmtRight pAfter1)
private def pAfter2    : StoreWorldStmt := pStmtIfElse (pStmtRight pAfter1)
private def pEv3Branch : StoreWorldStmt := pStmtIfThen (pStmtRight pAfter2)
private def pEpiTail   : StoreWorldStmt := pStmtRight pRestBody

private theorem p_body_decomp :
    osStepRootNvmeAuthProg.body =
    .pair pSreamble1 (.pair pSreamble2 (.pair pSreamble3 pRestBody)) := rfl

private theorem p_restBody_eq :
    pRestBody =
    .pair
      (.pair
        (.binOp .eq 43 2 4)
        (.pair
          (.ifNz 43 pEv0Branch
            (.pair (.binOp .eq 59 2 5)
              (.ifNz 59 pEv1Branch
                (.pair (.binOp .eq 87 2 6)
                  (.ifNz 87 pEv2Branch
                    (.pair (.binOp .eq 106 2 7)
                      (.ifNz 106 pEv3Branch (.copy 42 26))))))))
          (.load .ram .u64 119 35 10)))
      pEpiTail := rfl

private theorem p_epiTail_eq :
    pEpiTail =
    .pair (.binOp .add 120 119 5)
      (.pair (.store .ram .u64 35 10 120)
             (.store .ram .u64 1 24 42)) := rfl

private theorem p_eval_preamble_event3 (lt : List LinkEntry) (world io arg3 : BitVec 64) (mem : Mem)
    (hdisj : RootArenaDisjoint world io) :
    let cfg := realNvmeAuthCfg world
    let r1  := evalStoreWorldStmtWithEvents cfg lt pSreamble1 (initSlotEnv world io 3#64 arg3) { mem := mem }
    let r2  := evalStoreWorldStmtWithEvents cfg lt pSreamble2 r1.1 r1.2.1
    let r3  := evalStoreWorldStmtWithEvents cfg lt pSreamble3 r2.1 r2.2.1
    r1.2.2 = [] ∧ r2.2.2 = [] ∧ r3.2.2 = [] ∧ r3.2.1 = { mem := mem } ∧
    r3.1 1 = io ∧ r3.1 2 = 3#64 ∧
    r3.1 4 = 0#64 ∧ r3.1 5 = 1#64 ∧ r3.1 6 = 2#64 ∧ r3.1 7 = 3#64 ∧ r3.1 9 = 5#64 ∧
    r3.1 10 = 8#64 ∧ r3.1 11 = 16#64 ∧ r3.1 12 = 24#64 ∧ r3.1 14 = 32#64 ∧ r3.1 24 = 120#64 ∧
    r3.1 26 = 0xfffffffffffffffe#64 ∧ r3.1 27 = 0xffffffffffffffe2#64 ∧
    r3.1 29 = world + 0#64 ∧ r3.1 35 = world + 0x8c0#64 ∧ r3.1 39 = world + 0x2000#64 ∧
    r3.1 40 = readU64 mem (io + 24#64) ∧
    r3.1 41 = readU64 mem (world + 0x8c0#64 + 0#64) ∧
    r3.1 42 = 0xfffffffffffffffe#64 := by
  have hio24R := p_protectedRead_nvme_io_nil hdisj (off := 24) (by omega)
  have hhdr0R := p_protectedRead_nvme_rootHdr_nil hdisj.1 (off := 0) (by omega)
  dsimp only
  refine ⟨rfl, rfl, ?_, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩
  change [] ++ ([] ++ []) ++ (protectedReadEvents [(nvmeStateRegionId, nvmeStateRange world)] (io + 0x18#64) 8 ++
    (protectedReadEvents [(nvmeStateRegionId, nvmeStateRange world)] ((world + 0x8c0#64) + 0#64) 8 ++ [])) = []
  rw [hio24R, hhdr0R]; rfl

private theorem p_updateSlot_four_ne (e : SlotEnv) (s : Nat)
    (h43 : s ≠ 43) (h59 : s ≠ 59) (h87 : s ≠ 87) (h106 : s ≠ 106) :
    updateSlot (updateSlot (updateSlot (updateSlot e 43 0#64) 59 0#64) 87 0#64) 106 1#64 s = e s := by
  simp only [updateSlot, beq_false_of_ne h43, beq_false_of_ne h59, beq_false_of_ne h87,
    beq_false_of_ne h106, Bool.false_eq_true, ↓reduceIte]

private theorem p_eval_sEv3Branch_auth_generic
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
    (h29 : env 29 = world + 0#64) (h35 : env 35 = world + 0x8c0#64) (h39 : env 39 = world + 0x2000#64)
    (h40 : env 40 = readU64 mem (io + 24#64)) (h41 : env 41 = readU64 mem (world + 0x8c0#64 + 0#64))
    (hbootNz : readU64 mem (world + 0x8c0#64 + 0#64) ≠ 0#64)
    (hsubValid : readU64 mem (io + 24#64) = 1#64 ∨ readU64 mem (io + 24#64) = 2#64)
    (hrcZero : capRet (world + 0#64) io 2#64 0#64 (memPreCheckEvent3 mem io) = 0#64) :
    let r      := evalStoreWorldStmtWithEvents cfg lt pEv3Branch env { mem := mem }
    let subOp  := readU64 mem (io + 24#64)
    let opcode := readU64 mem (io + 32#64)
    let capSlot := readU64 mem (io + 0#64)
    let capGen  := readU64 mem (io + 8#64)
    let reqR   := requiredNvmeRight subOp opcode
    let mPre   := memPreCheckEvent3 mem io
    let req    := mkNvmeAuthRequest world capSlot capGen reqR
    let permit := mkNvmeAuthPermit world capSlot capGen reqR
    (r.1 1 = io ∧ r.1 5 = 1#64 ∧ r.1 10 = 8#64 ∧ r.1 24 = 120#64 ∧ r.1 35 = world + 0x8c0#64) ∧
    r.1 42 = nvmeRet (world + 8192#64) io subOp 0#64 mPre ∧
    r.2.1.mem = nvmeMem (world + 8192#64) io subOp 0#64 mPre ∧
    r.2.2 = [.invokeAuthority capAuthId req (some permit),
             .commitProtectedSink nvmeSinkId (world + 8192#64) (some permit)] := by
  have hio32R := p_protectedRead_nvme_io_nil hdisj (off := 32) (by omega)
  have hio16W : ∀ v, protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)] (io + 0x10#64) 8 v = [] :=
    fun v => p_protectedWrite_nvme_io_nil hdisj (off := 16) (by omega)
  have hio24W : ∀ v, protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)] (io + 0x18#64) 8 v = [] :=
    fun v => p_protectedWrite_nvme_io_nil hdisj (off := 24) (by omega)
  have hpreSlots := p_readU64_memPreCheck_slots (mem := mem) hdisj.2.1
  have hreqEq := p_requiredNvmeRight_bit_eq (readU64 mem (io + 24#64)) (readU64 mem (io + 32#64))
  unfold evalScalarBinOp at hreqEq
  have hmemPreEq :
      writeU64 (writeU64 mem (io + 16#64) 5#64) (io + 24#64)
        (if ((if readU64 mem (io + 24#64) == 1#64 then 1#64 else 0#64) &&&
             ((if readU64 mem (io + 32#64) == 0#64 then 1#64 else 0#64) |||
              (if readU64 mem (io + 32#64) == 1#64 then 1#64 else 0#64)) != 0#64) = true
         then 2#64 else 1#64) = memPreCheckEvent3 mem io := by
    rw [hreqEq]; rfl
  have hpres : ∀ s, s = 1 ∨ s = 5 ∨ s = 10 ∨ s = 24 ∨ s = 35 →
      (evalStoreWorldStmtWithEvents cfg lt pEv3Branch env { mem := mem }).1 s = env s := by
    intro s hs
    have hnw : X86_64StoreWorldSem.swSlotNotWritten s pEv3Branch = true := by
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
    exact hst pEv3Branch env { mem := mem } hnw
  have hbootB : (env 41 != 0#64) = true := by rw [h41]; exact bne_iff_ne.mpr hbootNz
  have hvalidB : ((if readU64 mem (io + 24#64) == 1#64 then 1#64 else 0#64) |||
                  (if readU64 mem (io + 24#64) == 2#64 then 1#64 else 0#64) != 0#64) = true := by
    rcases hsubValid with hsub1 | hsub2
    · rw [hsub1]; decide
    · rw [hsub2]; decide
  dsimp only
  refine ⟨⟨by rw [hpres 1 (Or.inl rfl), h1],
           by rw [hpres 5 (Or.inr (Or.inl rfl)), h5],
           by rw [hpres 10 (Or.inr (Or.inr (Or.inl rfl))), h10],
           by rw [hpres 24 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h24],
           by rw [hpres 35 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), h35]⟩, ?_⟩
  unfold pEv3Branch pAfter2 pAfter1 pAfter0 pEv0If pRestBody
  simp only [pStmtLeft, pStmtRight, pStmtIfThen, pStmtIfElse, osStepRootNvmeAuthProg]
  rw [p_evalSW_ifNz_true (h := hbootB)]
  by_cases hc115 : (((if readU64 mem (io + 24#64) == 1#64 then 1#64 else 0#64) &&&
                     ((if readU64 mem (io + 32#64) == 0#64 then 1#64 else 0#64) |||
                      (if readU64 mem (io + 32#64) == 1#64 then 1#64 else 0#64))) != 0#64) = true
  · have hmEq : writeU64 (writeU64 mem (io + 16#64) 5#64) (io + 24#64) 2#64 = memPreCheckEvent3 mem io := by
      rw [← hmemPreEq]; simp only [hc115, ↓reduceIte]
    simp only [p_evalSW_pair, p_evalSW_copy, p_evalSW_load, p_evalSW_binOp, p_evalSW_store,
      p_evalSW_callSW, p_evalSW_ifNz_true,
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
    simp only [p_evalSW_pair, p_evalSW_nop, p_evalSW_copy, p_evalSW_load, p_evalSW_binOp, p_evalSW_store,
      p_evalSW_callSW, p_evalSW_ifNz_true, p_evalSW_ifNz_false,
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

private theorem p_eval_sEv3Branch_auth
    (candCallee : RALinkedCallee) (candNvmeProg : StoreWorldProg)
    (hCandRet : ∀ a0 a1 a2 a3 m, candCallee.contract.specRet a0 a1 a2 a3 m = (evalStoreWorldProg candNvmeProg [] a0 a1 a2 a3 m).1)
    (hCandMem : ∀ a0 a1 a2 a3 m, candCallee.contract.specMem a0 a1 a2 a3 m = (evalStoreWorldProg candNvmeProg [] a0 a1 a2 a3 m).2)
    (world io : BitVec 64) (mem : Mem) (env : SlotEnv)
    (hdisj : RootArenaDisjoint world io)
    (h1 : env 1 = io) (h4 : env 4 = 0#64) (h5 : env 5 = 1#64) (h6 : env 6 = 2#64)
    (h9 : env 9 = 5#64) (h10 : env 10 = 8#64) (h11 : env 11 = 16#64) (h12 : env 12 = 24#64)
    (h14 : env 14 = 32#64) (h24 : env 24 = 120#64)
    (h29 : env 29 = world + 0#64) (h35 : env 35 = world + 0x8c0#64) (h39 : env 39 = world + 0x2000#64)
    (h40 : env 40 = readU64 mem (io + 24#64)) (h41 : env 41 = readU64 mem (world + 0x8c0#64 + 0#64))
    (hbootNz : readU64 mem (world + 0x8c0#64 + 0#64) ≠ 0#64)
    (hsubValid : readU64 mem (io + 24#64) = 1#64 ∨ readU64 mem (io + 24#64) = 2#64)
    (hrcZero : (evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 0#64 (memPreCheckEvent3 mem io)).1 = 0#64) :
    let cfg    := realNvmeAuthCfg world
    let lt     := (mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry
    let r      := evalStoreWorldStmtWithEvents cfg lt pEv3Branch env { mem := mem }
    let subOp  := readU64 mem (io + 24#64)
    let opcode := readU64 mem (io + 32#64)
    let capSlot := readU64 mem (io + 0#64)
    let capGen  := readU64 mem (io + 8#64)
    let reqR   := requiredNvmeRight subOp opcode
    let mPre   := memPreCheckEvent3 mem io
    let req    := mkNvmeAuthRequest world capSlot capGen reqR
    let permit := mkNvmeAuthPermit world capSlot capGen reqR
    (r.1 1 = io ∧ r.1 5 = 1#64 ∧ r.1 10 = 8#64 ∧ r.1 24 = 120#64 ∧ r.1 35 = world + 0x8c0#64) ∧
    r.1 42 = (evalStoreWorldProg candNvmeProg [] (world + 8192#64) io subOp 0#64 mPre).1 ∧
    r.2.1.mem = (evalStoreWorldProg candNvmeProg [] (world + 8192#64) io subOp 0#64 mPre).2 ∧
    r.2.2 = [.invokeAuthority capAuthId req (some permit),
             .commitProtectedSink nvmeSinkId (world + 8192#64) (some permit)] :=
  p_eval_sEv3Branch_auth_generic
    (realNvmeAuthCfg world) ((mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry)
    (fun a0 a1 a2 a3 m => (evalStoreWorldProg childProg_1 [] a0 a1 a2 a3 m).1)
    (fun a0 a1 a2 a3 m => (evalStoreWorldProg childProg_1 [] a0 a1 a2 a3 m).2)
    (fun a0 a1 a2 a3 m => (evalStoreWorldProg candNvmeProg [] a0 a1 a2 a3 m).1)
    (fun a0 a1 a2 a3 m => (evalStoreWorldProg candNvmeProg [] a0 a1 a2 a3 m).2)
    realCapArenaCallee.toLinkEntry candCallee.toLinkEntry
    world io mem env
    rfl (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) rfl rfl
    p_realCapArena_specRet_eq p_realCapArena_specMem_eq child1_check_mem_eq
    hCandRet hCandMem
    hdisj h1 h4 h5 h6 h9 h10 h11 h12 h14 h24 h29 h35 h39 h40 h41 hbootNz hsubValid hrcZero

private theorem p_eval_restBody_event3 (lt : List LinkEntry) (world io : BitVec 64) (mem : Mem)
    (env3 : SlotEnv) (hdisj : RootArenaDisjoint world io)
    (hp2 : env3 2 = 3#64) (hp4 : env3 4 = 0#64) (hp5 : env3 5 = 1#64)
    (hp6 : env3 6 = 2#64) (hp7 : env3 7 = 3#64)
    (rEv3 : SlotEnv × World × List ProtectedEvent)
    (hrEv3 : evalStoreWorldStmtWithEvents (realNvmeAuthCfg world) lt pEv3Branch
      (updateSlot (updateSlot (updateSlot (updateSlot env3 43 0#64) 59 0#64) 87 0#64) 106 1#64)
      { mem := mem } = rEv3)
    (hpres : rEv3.1 1 = io ∧ rEv3.1 5 = 1#64 ∧ rEv3.1 10 = 8#64 ∧
             rEv3.1 24 = 120#64 ∧ rEv3.1 35 = world + 0x8c0#64) :
    let cfg   := realNvmeAuthCfg world
    let rRest := evalStoreWorldStmtWithEvents cfg lt pRestBody env3 { mem := mem }
    rRest.1 42 = rEv3.1 42 ∧
    rRest.2.1.mem = writeU64 (writeU64 rEv3.2.1.mem ((world + 0x8c0#64) + 8#64)
      (readU64 rEv3.2.1.mem ((world + 0x8c0#64) + 8#64) + 1#64)) (io + 120#64) (rEv3.1 42) ∧
    rRest.2.2 = rEv3.2.2 := by
  have hio120W : ∀ v, protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)] (io + 120#64) 8 v = [] :=
    fun v => p_protectedWrite_nvme_io_nil hdisj (off := 120) (by omega)
  have hhdr8R := p_protectedRead_nvme_rootHdr_nil hdisj.1 (off := 8) (by omega)
  have hhdr8W : ∀ v, protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)] ((world + 0x8c0#64) + 8#64) 8 v = [] :=
    fun v => p_protectedWrite_nvme_rootHdr_nil hdisj.1 (off := 8) (by omega)
  let cfg := realNvmeAuthCfg world
  have hprot : cfg.protectedRegions = [(nvmeStateRegionId, nvmeStateRange world)] := rfl
  have hDispIf :
      evalStoreWorldStmtWithEvents cfg lt
        (.ifNz 43 pEv0Branch
          (.pair (.binOp .eq 59 2 5)
            (.ifNz 59 pEv1Branch
              (.pair (.binOp .eq 87 2 6)
                (.ifNz 87 pEv2Branch
                  (.pair (.binOp .eq 106 2 7)
                    (.ifNz 106 pEv3Branch (.copy 42 26))))))))
        (updateSlot env3 43 0#64) { mem := mem } = rEv3 := by
    rw [p_evalSW_ifNz_false (h := by simp [updateSlot])]
    rw [p_evalSW_pair, p_evalSW_binOp]; dsimp only
    have heq59 : evalScalarBinOp .eq (updateSlot env3 43 0#64 2) (updateSlot env3 43 0#64 5) = 0#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp2, hp5]; decide
    rw [heq59, p_evalSW_ifNz_false (h := by simp [updateSlot])]
    rw [p_evalSW_pair, p_evalSW_binOp]; dsimp only
    have heq87 : evalScalarBinOp .eq (updateSlot (updateSlot env3 43 0#64) 59 0#64 2)
        (updateSlot (updateSlot env3 43 0#64) 59 0#64 6) = 0#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp2, hp6]; decide
    rw [heq87, p_evalSW_ifNz_false (h := by simp [updateSlot])]
    rw [p_evalSW_pair, p_evalSW_binOp]; dsimp only
    have heq106 : evalScalarBinOp .eq (updateSlot (updateSlot (updateSlot env3 43 0#64) 59 0#64) 87 0#64 2)
        (updateSlot (updateSlot (updateSlot env3 43 0#64) 59 0#64) 87 0#64 7) = 1#64 := by
      simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp2, hp7]; decide
    rw [heq106, p_evalSW_ifNz_true (h := by simp [updateSlot])]
    rw [hrEv3]
    simp only [List.nil_append]
  have hMain :
      evalStoreWorldStmtWithEvents cfg lt
        (.pair (.binOp .eq 43 2 4)
          (.pair (.ifNz 43 pEv0Branch
            (.pair (.binOp .eq 59 2 5)
              (.ifNz 59 pEv1Branch
                (.pair (.binOp .eq 87 2 6)
                  (.ifNz 87 pEv2Branch
                    (.pair (.binOp .eq 106 2 7)
                      (.ifNz 106 pEv3Branch (.copy 42 26))))))))
            (.load .ram .u64 119 35 10)))
        env3 { mem := mem } =
      (updateSlot rEv3.1 119 (readU64 rEv3.2.1.mem ((world + 0x8c0#64) + 8#64)),
       rEv3.2.1, rEv3.2.2) := by
    rcases hpres with ⟨_, _, he10, _, he35⟩
    rw [p_evalSW_pair, p_evalSW_binOp]; dsimp only
    have heq43 : evalScalarBinOp .eq (env3 2) (env3 4) = 0#64 := by rw [hp2, hp4]; decide
    rw [heq43, p_evalSW_pair, hDispIf]
    simp only [p_evalSW_load, readLoadWidth, LoadWidth.byteWidth, he35, he10,
      hprot, hhdr8R, List.nil_append, List.append_nil]
  have hWholeRest :
      evalStoreWorldStmtWithEvents cfg lt pRestBody env3 { mem := mem } =
      (updateSlot (updateSlot rEv3.1 119 (readU64 rEv3.2.1.mem ((world + 0x8c0#64) + 8#64))) 120
         (readU64 rEv3.2.1.mem ((world + 0x8c0#64) + 8#64) + 1#64),
       { mem := writeU64 (writeU64 rEv3.2.1.mem ((world + 0x8c0#64) + 8#64)
           (readU64 rEv3.2.1.mem ((world + 0x8c0#64) + 8#64) + 1#64)) (io + 120#64) (rEv3.1 42) },
       rEv3.2.2) := by
    rcases hpres with ⟨he1, he5, he10, he24, he35⟩
    rw [p_restBody_eq, p_evalSW_pair, hMain, p_epiTail_eq]
    simp only [p_evalSW_pair, p_evalSW_binOp, p_evalSW_store,
      writeStoreWidth, StoreWidth.byteWidth, evalScalarBinOp,
      updateSlot, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      he1, he5, he10, he24, he35,
      hprot, hhdr8W, hio120W, List.append_nil]
  dsimp only
  change (evalStoreWorldStmtWithEvents cfg lt pRestBody env3 { mem := mem }).1 42 = _ ∧ _
  rw [hWholeRest]
  simp only [updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial, trivial⟩

private theorem p_evalWithEvents_from_decomp
    (cfg : ProtectedEventConfig) (lt : List LinkEntry)
    (world io arg3 : BitVec 64) (mem : Mem)
    (env1 env2 env3 : SlotEnv) (w1 w2 : World) (rRest : SlotEnv × World × List ProtectedEvent)
    (h1 : evalStoreWorldStmtWithEvents cfg lt pSreamble1 (initSlotEnv world io 3#64 arg3) { mem := mem } = (env1, w1, []))
    (h2 : evalStoreWorldStmtWithEvents cfg lt pSreamble2 env1 w1 = (env2, w2, []))
    (h3 : evalStoreWorldStmtWithEvents cfg lt pSreamble3 env2 w2 = (env3, { mem := mem }, []))
    (h4 : evalStoreWorldStmtWithEvents cfg lt pRestBody env3 { mem := mem } = rRest) :
    (evalWithEvents cfg osStepRootNvmeAuthProg lt world io 3#64 arg3 mem).1 = rRest.1 42 ∧
    (evalWithEvents cfg osStepRootNvmeAuthProg lt world io 3#64 arg3 mem).2.1 = rRest.2.1.mem ∧
    (evalWithEvents cfg osStepRootNvmeAuthProg lt world io 3#64 arg3 mem).2.2 = rRest.2.2 := by
  have heq : evalWithEvents cfg osStepRootNvmeAuthProg lt world io 3#64 arg3 mem =
      (rRest.1 42, rRest.2.1.mem, rRest.2.2) := by
    unfold evalWithEvents
    change (let r := evalStoreWorldStmtWithEvents cfg lt osStepRootNvmeAuthProg.body
              (initSlotEnv world io 3#64 arg3) { mem := mem }
            (r.1 42, r.2.1.mem, r.2.2)) = _
    rw [p_body_decomp]
    simp only [p_evalSW_pair, h1, h2, h3, h4, List.nil_append]
  rw [heq]
  exact ⟨rfl, rfl, rfl⟩

private theorem p_readU64_memPreCheck_nvme (mem : Mem) {world io : BitVec 64}
    (hworldIo : RootWorldIoDisjoint world io) {off : Nat} (hoff : off + 8 ≤ 4096) :
    readU64 (memPreCheckEvent3 mem io) ((world + 8192#64) + BitVec.ofNat 64 off) =
    readU64 mem ((world + 8192#64) + BitVec.ofNat 64 off) := by
  have hw := hworldIo.1
  have hio := hworldIo.2.1
  have hsep := hworldIo.2.2
  have hnNat : ((world + 8192#64) + BitVec.ofNat 64 off).toNat = world.toNat + 8192 + off := by
    have h8k : (world + 8192#64).toNat = world.toNat + 8192 := by
      rw [BitVec.toNat_add, show (8192#64 : BitVec 64).toNat = 8192 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h8k, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hio16 : (io + 16#64).toNat = io.toNat + 16 := by
    rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hio24 : (io + 24#64).toNat = io.toNat + 24 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold memPreCheckEvent3; dsimp only
  rw [p_readU64_writeU64_of_nat_disj _ (by omega) (by omega) (by rcases hsep with h | h <;> omega),
      p_readU64_writeU64_of_nat_disj _ (by omega) (by omega) (by rcases hsep with h | h <;> omega)]

private theorem p_readU64_memPreCheck_io_ge32 (mem : Mem) {io : BitVec 64}
    (hio : io.toNat + 128 < 2 ^ 64) {off : Nat} (hge : 32 ≤ off) (hoff : off + 8 ≤ 128) :
    readU64 (memPreCheckEvent3 mem io) (io + BitVec.ofNat 64 off) =
    readU64 mem (io + BitVec.ofNat 64 off) := by
  have haNat : (io + BitVec.ofNat 64 off).toNat = io.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hio16 : (io + 16#64).toNat = io.toNat + 16 := by
    rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hio24 : (io + 24#64).toNat = io.toNat + 24 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  unfold memPreCheckEvent3; dsimp only
  rw [p_readU64_writeU64_of_nat_disj _ (by omega) (by omega) (Or.inr (by omega)),
      p_readU64_writeU64_of_nat_disj _ (by omega) (by omega) (Or.inr (by omega))]

private theorem p_readU16_memPreCheck_nvme_addr (mem : Mem) {world io addr : BitVec 64}
    (hworldIo : RootWorldIoDisjoint world io)
    (hlo : world.toNat + 8192 ≤ addr.toNat) (hhi : addr.toNat + 2 ≤ world.toNat + 12288) :
    readU16 (memPreCheckEvent3 mem io) addr = readU16 mem addr := by
  have hw := hworldIo.1
  have hio := hworldIo.2.1
  have hsep := hworldIo.2.2
  have hio16 : (io + 16#64).toNat = io.toNat + 16 := by
    rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hio24 : (io + 24#64).toNat = io.toNat + 24 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  have haddr1 : (addr + 1#64).toNat = addr.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hb0 : memPreCheckEvent3 mem io addr = mem addr := by
    unfold memPreCheckEvent3
    rw [p_writeU64_outside_nat (by omega) (by rcases hsep with h | h <;> omega),
        p_writeU64_outside_nat (by omega) (by rcases hsep with h | h <;> omega)]
  have hb1 : memPreCheckEvent3 mem io (addr + 1#64) = mem (addr + 1#64) := by
    unfold memPreCheckEvent3
    rw [p_writeU64_outside_nat (by omega) (by rcases hsep with h | h <;> omega),
        p_writeU64_outside_nat (by omega) (by rcases hsep with h | h <;> omega)]
  unfold readU16; dsimp only
  rw [hb0, hb1]

private theorem readU64_phase_memPreCheck_eq (mem : Mem) {world io : BitVec 64}
    (hworldIo : RootWorldIoDisjoint world io) :
    readU64 (memPreCheckEvent3 mem io) ((world + 8192#64) + 24#64) =
    readU64 mem ((world + 8192#64) + 24#64) :=
  p_readU64_memPreCheck_nvme mem hworldIo (off := 24) (by omega)

private theorem nvmeV2IsNonMutating_memPreCheck_iff (mem : Mem) {world io op : BitVec 64}
    (hworldIo : RootWorldIoDisjoint world io) :
    nvmeV2IsNonMutating (memPreCheckEvent3 mem io) (world + 8192#64) io op ↔
    nvmeV2IsNonMutating mem (world + 8192#64) io op := by
  have hw := hworldIo.1
  have hio := hworldIo.2.1
  have hq : readU64 (memPreCheckEvent3 mem io) (world + 8192#64) = readU64 mem (world + 8192#64) := by
    simpa only [BitVec.add_zero] using p_readU64_memPreCheck_nvme mem hworldIo (off := 0) (by omega)
  have hch := p_readU64_memPreCheck_nvme mem hworldIo (off := 16) (by omega)
  have hcp := p_readU64_memPreCheck_nvme mem hworldIo (off := 24) (by omega)
  have hmax := p_readU64_memPreCheck_nvme mem hworldIo (off := 32) (by omega)
  have hsub := p_readU64_memPreCheck_nvme mem hworldIo (off := 40) (by omega)
  have hcmp := p_readU64_memPreCheck_nvme mem hworldIo (off := 48) (by omega)
  have hopc := p_readU64_memPreCheck_io_ge32 mem hio (off := 32) (by omega) (by omega)
  have hns := p_readU64_memPreCheck_io_ge32 mem hio (off := 40) (by omega) (by omega)
  have hsl := p_readU64_memPreCheck_io_ge32 mem hio (off := 48) (by omega) (by omega)
  have hnl := p_readU64_memPreCheck_io_ge32 mem hio (off := 56) (by omega) (by omega)
  have hpr := p_readU64_memPreCheck_io_ge32 mem hio (off := 64) (by omega) (by omega)
  have hcqeStat :
      readU16 (memPreCheckEvent3 mem io)
        (world + 8192#64 + 1088#64 + 16#64 * (readU64 (memPreCheckEvent3 mem io) (world + 8192#64 + 16#64) &&& 15#64) + 14#64) =
      readU16 mem
        (world + 8192#64 + 1088#64 + 16#64 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64) + 14#64) := by
    rw [hch]
    have hidx : (readU64 mem (world + 8192#64 + 16#64) &&& 15#64).toNat ≤ 15 := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    have h8k : (world + 8192#64).toNat = world.toNat + 8192 := by
      rw [BitVec.toNat_add, show (8192#64 : BitVec 64).toNat = 8192 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h1088 : (world + 8192#64 + 1088#64).toNat = world.toNat + 8192 + 1088 := by
      rw [BitVec.toNat_add, h8k, show (1088#64 : BitVec 64).toNat = 1088 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hmul : (16#64 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64)).toNat =
        16 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64).toNat := by
      rw [BitVec.toNat_mul, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hcqe : (world + 8192#64 + 1088#64 + 16#64 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64)).toNat =
        world.toNat + 8192 + 1088 + 16 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64).toNat := by
      rw [BitVec.toNat_add, h1088, hmul, Nat.mod_eq_of_lt (by omega)]
    have h14 : (world + 8192#64 + 1088#64 + 16#64 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64) + 14#64).toNat =
        world.toNat + 8192 + 1088 + 16 * (readU64 mem (world + 8192#64 + 16#64) &&& 15#64).toNat + 14 := by
      rw [BitVec.toNat_add, hcqe, show (14#64 : BitVec 64).toNat = 14 from rfl, Nat.mod_eq_of_lt (by omega)]
    exact p_readU16_memPreCheck_nvme_addr mem hworldIo (by omega) (by omega)
  have hpm : NvmeV2PhaseMatches (memPreCheckEvent3 mem io) (world + 8192#64) ↔
      NvmeV2PhaseMatches mem (world + 8192#64) := by
    unfold NvmeV2PhaseMatches; dsimp only
    rw [hcp, hcqeStat]
  unfold nvmeV2IsNonMutating NvmeV2Qsize16 NvmeV2ValidSubmit NvmeV2Full
  rw [hq, hopc, hns, hsl, hnl, hpr, hmax, hsub, hcmp, hpm]

/-- Core parametric symbolic reduction of `candRootProg` on `event == 3#64` against ANY certified
candidate Child 3 (`candCallee` / `candNvmeProg`):
- Branches (1) unbooted, (2) invalid `sub_op`, (3) denied `CHECK ≠ 0` are UNCONDITIONAL
  (transferred directly from `evalWithEvents_event3` via `evalStoreWorldStmtWithEvents_eq_of_no_nvmeSink`!).
- Branch (4) authorized `CHECK == 0` reduces directly to `candNvmeProg` UNCONDITIONALLY (zero `h_phase`
  needed for exact `authEvs`!), and under `h_contract` + `h_phase` agrees exactly with frozen
  `nvmeV2FrozenSpecRet`/`nvmeV2FrozenSpecMem` AND proves `(evalStoreWorldProgWithLog candNvmeProg ...).2.2 = []`
  on every non-mutating queue path! -/
private theorem parametric_evalWithEvents_event3
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8)) (candRootProg : StoreWorldProg)
    (h_contract : checkNvmeV2QueueContract candNvmeProg = true)
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20)
    (h_root_struct : checkParametricRootStructure candRootProg candNvmeHash = true)
    (world io arg3 : BitVec 64) (mem : Mem)
    (hworldIo : RootWorldIoDisjoint world io) :
    let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    let linkTable  := (mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry
    let r          := evalWithEvents (realNvmeAuthCfg world) candRootProg linkTable world io 3#64 arg3 mem
    let booted     := readU64 mem (world + 0x8c0#64 + 0#64)
    let subOp      := readU64 mem (io + 24#64)
    let opcode     := readU64 mem (io + 32#64)
    let capSlot    := readU64 mem (io + 0#64)
    let capGen     := readU64 mem (io + 8#64)
    let reqR       := requiredNvmeRight subOp opcode
    let mPre       := memPreCheckEvent3 mem io
    let rc         := (evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 0#64 mPre).1
    let req        := mkNvmeAuthRequest world capSlot capGen reqR
    let permit     := mkNvmeAuthPermit world capSlot capGen reqR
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
    -- (3) Booted, valid `sub_op`, DENIED `CHECK` (`rc ≠ 0`)
    (booted ≠ 0#64 → (subOp = 1#64 ∨ subOp = 2#64) → rc ≠ 0#64 →
      r.1 = 0xffffffffffffffe2#64 ∧
      r.2.2 = [.invokeAuthority capAuthId req none] ∧
      ∀ a, inRange a (nvmeStateRange world) → r.2.1 a = mem a) ∧
    -- (4) Booted, valid `sub_op`, AUTHORIZED `CHECK == 0` (UNCONDITIONAL across all 64-bit `cq_phase`!)
    (booted ≠ 0#64 → (subOp = 1#64 ∨ subOp = 2#64) → rc = 0#64 →
      r.1 = (evalStoreWorldProg candNvmeProg [] (world + 8192#64) io subOp 0#64 mPre).1 ∧
      r.2.2 = [.invokeAuthority capAuthId req (some permit),
               .commitProtectedSink nvmeSinkId (world + 8192#64) (some permit)] ∧
      r.1 = nvmeV2FrozenSpecRet mem (world + 8192#64) io subOp ∧
      (∀ a, inRange a (nvmeStateRange world) →
        r.2.1 a = nvmeV2FrozenSpecMem mem (world + 8192#64) io subOp a) ∧
      (∀ a, inRange a (io + 96#64, 24#64) →
        r.2.1 a = nvmeV2FrozenSpecMem mem (world + 8192#64) io subOp a) ∧
      readU64 r.2.1 (io + 120#64) = r.1 ∧
      (nvmeV2IsNonMutating mem (world + 8192#64) io subOp →
        (evalStoreWorldProgWithLog candNvmeProg [] (world + 8192#64) io subOp 0#64 mPre).2.2 = [])) := by
  let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
  let ltCand := (mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry
  let ltReal := realComposedCallees.map RALinkedCallee.toLinkEntry
  have hrEq : candRootProg = mkParametricRootProg candNvmeHash := checkParametricRootStructure_eq h_root_struct
  have hEvCandEqRoot :
      evalWithEvents (realNvmeAuthCfg world) candRootProg ltCand world io 3#64 arg3 mem =
      evalWithEvents (realNvmeAuthCfg world) osStepRootNvmeAuthProg ltCand world io 3#64 arg3 mem := by
    rw [hrEq]
    unfold evalWithEvents mkParametricRootProg
    dsimp only
    rw [evalStoreWorldStmtWithEvents_replaceChild3Hash]
  have hagree : ∀ i : Nat, i ≠ 3 → ltReal[i]? = ltCand[i]? := by
    intro i hi
    rcases i with _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hi
    · rfl
  have h3both : ltReal[3]?.isSome = true ∧ ltCand[3]?.isSome = true := ⟨rfl, rfl⟩
  have hTrans :
      (evalWithEvents (realNvmeAuthCfg world) osStepRootNvmeAuthProg ltReal world io 3#64 arg3 mem).2.2.countP isNvmeSinkEvent = 0 →
      evalWithEvents (realNvmeAuthCfg world) candRootProg ltCand world io 3#64 arg3 mem =
      evalWithEvents (realNvmeAuthCfg world) osStepRootNvmeAuthProg ltReal world io 3#64 arg3 mem := by
    intro hz
    rw [hEvCandEqRoot]
    unfold evalWithEvents at hz ⊢
    rw [evalStoreWorldStmtWithEvents_eq_of_no_nvmeSink world hagree h3both osStepRootNvmeAuthProg.body _ _ hz]
  obtain ⟨hU_real, hI_real, hD_real, _⟩ := evalWithEvents_event3 world io arg3 mem hworldIo
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hb0
    have hr := hU_real hb0
    have heq := hTrans (by rw [hr.2.1]; rfl)
    rw [heq]; exact hr
  · intro hbNz hne1 hne2
    have hr := hI_real hbNz hne1 hne2
    have heq := hTrans (by rw [hr.2.1]; rfl)
    rw [heq]; exact hr
  · intro hbNz hsub hrcNz
    have hr := hD_real hbNz hsub hrcNz
    have heq := hTrans (by rw [hr.2.1]; simp [isNvmeSinkEvent])
    rw [heq]; exact hr
  · intro hbNz hsub hrc0
    rw [hEvCandEqRoot]
    have hdisj := hworldIo.toArenaDisjoint
    have hS_io120 := p_spanOverlaps_nvme_false_io hdisj (off := 120) (by omega)
    have hS_hdr8 := p_spanOverlaps_nvme_false_rootHdr hdisj.1 (off := 8) (by omega)
    obtain ⟨hpEv1, hpEv2, hpEv3, hpW3,
      hp1, hp2, hp4, hp5, hp6, hp7, hp9, hp10, hp11, hp12, hp14, hp24,
      _, _, hp29, hp35, hp39, hp40, hp41, _⟩ :=
      p_eval_preamble_event3 ltCand world io arg3 mem hdisj
    let cfg := realNvmeAuthCfg world
    let r1 := evalStoreWorldStmtWithEvents cfg ltCand pSreamble1 (initSlotEnv world io 3#64 arg3) { mem := mem }
    let r2 := evalStoreWorldStmtWithEvents cfg ltCand pSreamble2 r1.1 r1.2.1
    let r3 := evalStoreWorldStmtWithEvents cfg ltCand pSreamble3 r2.1 r2.2.1
    let envDisp := updateSlot (updateSlot (updateSlot (updateSlot r3.1 43 0#64) 59 0#64) 87 0#64) 106 1#64
    let rEv3 := evalStoreWorldStmtWithEvents cfg ltCand pEv3Branch envDisp { mem := mem }
    let rRest := evalStoreWorldStmtWithEvents cfg ltCand pRestBody r3.1 { mem := mem }
    obtain ⟨hEv3Pres, h42, hm3, hev⟩ := p_eval_sEv3Branch_auth candCallee candNvmeProg
      (p_candNvme_specRet_eq candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt)
      (p_candNvme_specMem_eq candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt)
      world io mem envDisp hdisj
      ((p_updateSlot_four_ne r3.1 1 (by decide) (by decide) (by decide) (by decide)).trans hp1)
      ((p_updateSlot_four_ne r3.1 4 (by decide) (by decide) (by decide) (by decide)).trans hp4)
      ((p_updateSlot_four_ne r3.1 5 (by decide) (by decide) (by decide) (by decide)).trans hp5)
      ((p_updateSlot_four_ne r3.1 6 (by decide) (by decide) (by decide) (by decide)).trans hp6)
      ((p_updateSlot_four_ne r3.1 9 (by decide) (by decide) (by decide) (by decide)).trans hp9)
      ((p_updateSlot_four_ne r3.1 10 (by decide) (by decide) (by decide) (by decide)).trans hp10)
      ((p_updateSlot_four_ne r3.1 11 (by decide) (by decide) (by decide) (by decide)).trans hp11)
      ((p_updateSlot_four_ne r3.1 12 (by decide) (by decide) (by decide) (by decide)).trans hp12)
      ((p_updateSlot_four_ne r3.1 14 (by decide) (by decide) (by decide) (by decide)).trans hp14)
      ((p_updateSlot_four_ne r3.1 24 (by decide) (by decide) (by decide) (by decide)).trans hp24)
      ((p_updateSlot_four_ne r3.1 29 (by decide) (by decide) (by decide) (by decide)).trans hp29)
      ((p_updateSlot_four_ne r3.1 35 (by decide) (by decide) (by decide) (by decide)).trans hp35)
      ((p_updateSlot_four_ne r3.1 39 (by decide) (by decide) (by decide) (by decide)).trans hp39)
      ((p_updateSlot_four_ne r3.1 40 (by decide) (by decide) (by decide) (by decide)).trans hp40)
      ((p_updateSlot_four_ne r3.1 41 (by decide) (by decide) (by decide) (by decide)).trans hp41)
      hbNz hsub hrc0
    obtain ⟨hRest1, hRest2, hRest3⟩ := p_eval_restBody_event3 ltCand world io mem r3.1 hdisj
      hp2 hp4 hp5 hp6 hp7 rEv3 rfl hEv3Pres
    obtain ⟨hf1, hf2, hf3⟩ := p_evalWithEvents_from_decomp cfg ltCand world io arg3 mem
      r1.1 r2.1 r3.1 r1.2.1 r2.2.1 rRest
      (Prod.ext rfl (Prod.ext rfl hpEv1))
      (Prod.ext rfl (Prod.ext rfl hpEv2))
      (Prod.ext rfl (Prod.ext hpW3 hpEv3))
      rfl
    have hretCand : (evalWithEvents cfg osStepRootNvmeAuthProg ltCand world io 3#64 arg3 mem).1 =
        (evalStoreWorldProg candNvmeProg [] (world + 8192#64) io (readU64 mem (io + 24#64)) 0#64
          (memPreCheckEvent3 mem io)).1 :=
      hf1.trans (hRest1.trans h42)
    refine ⟨hretCand, hf3.trans (hRest3.trans hev), ?_⟩
    obtain ⟨hfrozen, hwrites⟩ := checkNvmeV2QueueContract_sound candNvmeProg h_contract
      (world + 8192#64) io (readU64 mem (io + 24#64)) 0#64 (memPreCheckEvent3 mem io)
      hworldIo.toNvmeV2IoLayout
    have hpreEq := nvmeV2FrozenSpec_memPreCheck_eq mem (readU64 mem (io + 24#64)) hworldIo
    dsimp only at hpreEq
    have hfrozenSnd : (evalStoreWorldProg candNvmeProg [] (world + 8192#64) io (readU64 mem (io + 24#64)) 0#64
        (memPreCheckEvent3 mem io)).2 =
        nvmeV2FrozenSpecMem (memPreCheckEvent3 mem io) (world + 8192#64) io (readU64 mem (io + 24#64)) :=
      congrArg Prod.snd hfrozen
    have hw := hworldIo.1
    have hio := hworldIo.2.1
    have hio120Nat : (io + 120#64).toNat = io.toNat + 120 := by
      rw [BitVec.toNat_add, show (120#64 : BitVec 64).toNat = 120 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hhdr8Nat : ((world + 0x8c0#64) + 8#64).toNat = world.toNat + 2248 := by
      have h0x : (world + 0x8c0#64).toNat = world.toNat + 2240 := by
        rw [BitVec.toNat_add, show (0x8c0#64 : BitVec 64).toNat = 2240 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_add, h0x, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by rw [hretCand, congrArg Prod.fst hfrozen, hpreEq.1], ?_, ?_, ?_, ?_⟩
    · intro a ha
      rw [hf2, hRest2, hm3, p_writeU64_outside_of_span_false hS_io120 ha,
          p_writeU64_outside_of_span_false hS_hdr8 ha,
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
          p_writeU64_outside_nat (by omega) (Or.inl (by omega)),
          p_writeU64_outside_nat (by omega) (by rcases hworldIo.2.2 with h1 | h2 <;> omega),
          congrFun hfrozenSnd a, hpreEq.2.2 a ha]
    · rw [hf2, hRest2, p_readU64_writeU64_eq, hf1, hRest1]
    · intro hnm
      exact hwrites ((nvmeV2IsNonMutating_memPreCheck_iff mem hworldIo).mpr hnm)

private theorem parametric_srcTrace_event3_authorized
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8)) (candRootProg : StoreWorldProg)
    (h_contract : checkNvmeV2QueueContract candNvmeProg = true)
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20)
    (h_root_struct : checkParametricRootStructure candRootProg candNvmeHash = true)
    (world io arg3 : BitVec 64) (mem : Mem)
    (hworldIo : RootWorldIoDisjoint world io) :
    let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    let linkTable  := (mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry
    let srcEvs     := (evalWithEvents (realNvmeAuthCfg world) candRootProg linkTable world io 3#64 arg3 mem).2.2
    let subOp      := readU64 mem (io + 24#64)
    let opcode     := readU64 mem (io + 32#64)
    let capGen     := readU64 mem (io + 8#64)
    let reqR       := requiredNvmeRight subOp opcode
    let checkOk    := ((evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 0#64 (memPreCheckEvent3 mem io)).1 == 0#64)
    EventTraceAuthorized (nvmeAuthPolicy world capGen reqR checkOk) srcEvs := by
  dsimp only
  obtain ⟨hUnb, hInv, hDen, hAuth⟩ := parametric_evalWithEvents_event3
    candNvmeHash candNvmeProg candNvmeBytesChunks candRootProg
    h_contract h_arity h_val h_safe h_stack_lt h_root_struct world io arg3 mem hworldIo
  by_cases hboot : readU64 mem (world + 0x8c0#64 + 0#64) = 0#64
  · rw [(hUnb hboot).2.1]
    simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom]
  · by_cases hsub : readU64 mem (io + 24#64) = 1#64 ∨ readU64 mem (io + 24#64) = 2#64
    · by_cases hrc : (evalStoreWorldProg childProg_1 [] (world + 0#64) io 2#64 0#64 (memPreCheckEvent3 mem io)).1 = 0#64
      · rw [(hAuth hboot hsub hrc).2.1]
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

/-! ### Part 6E: Parametric Machine-Trace Prefix Invariants & Master Sub-Theorems -/

private theorem p_protectedReadEvents_countP_isCallEvent (world addr : BitVec 64) (w : Nat) :
    (protectedReadEvents [(nvmeStateRegionId, nvmeStateRange world)] addr w).countP isCallEvent = 0 := by
  unfold protectedReadEvents
  by_cases h : spanOverlapsRangeB addr w (nvmeStateRange world) = true <;> simp [h, isCallEvent]

private theorem p_protectedWriteEvents_countP_isCallEvent (world addr val : BitVec 64) (w : Nat) :
    (protectedWriteEvents [(nvmeStateRegionId, nvmeStateRange world)] addr w val).countP isCallEvent = 0 := by
  unfold protectedWriteEvents
  by_cases h : spanOverlapsRangeB addr w (nvmeStateRange world) = true <;> simp [h, isCallEvent]

private theorem p_raNonCallStepEvents_countP_isCallEvent (world : BitVec 64)
    (inst : LinkedX86Inst) (st : RALinkedState) :
    (raNonCallStepEvents (realNvmeAuthCfg world) inst st).countP isCallEvent = 0 := by
  cases inst with
  | callRel32 _ | bswap16Reg _ | bswap32Reg _ | bswap64Reg _ => rfl
  | loadMemSub _ _ _ _ | loadSpillNeg128 _ | loadSpill32 _ _ =>
    exact p_protectedReadEvents_countP_isCallEvent world _ _
  | storeMemSub _ _ _ _ | storeSpillNeg128 _ | storeSpill32 _ _ =>
    exact p_protectedWriteEvents_countP_isCallEvent world _ _ _
  | base b =>
    cases b with
    | loadMemIdx _ _ _ | loadSpill _ _ | popReg _ | ret =>
      exact p_protectedReadEvents_countP_isCallEvent world _ _
    | storeMemIdx _ _ _ | storeSpill _ _ | pushReg _ =>
      exact p_protectedWriteEvents_countP_isCallEvent world _ _ _
    | movRR _ _ | movImm64 _ _ | movImm32Z _ _ | movImm32S _ _ | xorSelf32 _
    | aluRR _ _ _ | aluRI8 _ _ _ | aluRI32 _ _ _ | imulRR _ _
    | shiftCl _ _ | shiftImm8 _ _ _ | cmpRR _ _ | cmpRI8 _ _ | cmpRI32 _ _
    | testSelf _ | incReg _ | setccAl _ | movzxAl _ | jccRel32 _ _ | jmpRel32 _ => rfl

private theorem p_stepRANonCall_preserves_callCount {readable writable : List MemRange}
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

private theorem parametric_execRALinkedWithEvents_callCount_eq (world : BitVec 64)
    (candCallee : RALinkedCallee)
    {image : List UInt8} {readable writable : List MemRange} {havoc : RAHavoc}
    {steps : Nat} {machEvs : List ProtectedEvent} {s0 st : RALinkedState}
    (hex : ExecRALinkedWithEvents (realNvmeAuthCfg world) image (mkParametricCallees candCallee)
      readable writable havoc steps machEvs s0 st) :
    st.callCount = s0.callCount + machEvs.countP isCallEvent := by
  induction hex with
  | refl s => simp
  | @step n ev1 ev2 sa sb sc hs _ ih =>
    rw [ih, List.countP_append]
    cases hs with
    | nonCall _ _ inst nextPc _ _ hstep =>
      rw [p_stepRANonCall_preserves_callCount hstep,
          p_raNonCallStepEvents_countP_isCallEvent world inst sa]
      omega
    | callRel32 _ _ nextPc _ calleeIdx lc _ _ _ _ _ _ _ hgetLc _ _ _ _ _ =>
      have hcnt1 : ((realNvmeAuthCfg world).calleeEvents calleeIdx
          (sa.regs .rdi) (sa.regs .rsi) (sa.regs .rdx) (sa.regs .rcx)
          (writeMem64Le sa.mem (sa.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc))).countP isCallEvent = 1 := by
        rcases calleeIdx with _ | _ | _ | _ | k
        · change ([bootInitProtected (sa.regs .rdi) (sa.regs .rcx)]).countP isCallEvent = 1
          simp [bootInitProtected, isCallEvent, nvmeBootInitRegionId, nvmeStateRegionId]
        · by_cases hop : (sa.regs .rdx == 2#64) = true
          · have hopEq : sa.regs .rdx = 2#64 := eq_of_beq hop
            rw [hopEq]
            change ([ProtectedEvent.invokeAuthority capAuthId _ _]).countP isCallEvent = 1
            rfl
          · have hne : (sa.regs .rdx == 2#64) = false := Bool.eq_false_iff.mpr hop
            change (if sa.regs .rdx == 2#64 then _ else [ProtectedEvent.writeProtected capArenaRegionId (sa.regs .rdi) (sa.regs .rdx)]).countP isCallEvent = 1
            rw [hne]; rfl
        · change ([ProtectedEvent.commitProtectedSink gpuSinkId _ _]).countP isCallEvent = 1; rfl
        · change ([ProtectedEvent.commitProtectedSink nvmeSinkId _ _]).countP isCallEvent = 1; rfl
        · simp [mkParametricCallees] at hgetLc
      dsimp only [raCallStepEvents]
      have hprot : (realNvmeAuthCfg world).protectedRegions = [(nvmeStateRegionId, nvmeStateRange world)] := rfl
      rw [hprot, List.countP_append, p_protectedWriteEvents_countP_isCallEvent, hcnt1]
      omega

private theorem p_writeStoreWidth_outside_of_span_false {m : Mem} {addr val a : BitVec 64}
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
  | u64 => exact p_writeU64_outside_of_span_false hfalse hin

private theorem p_no_direct_nvme_write_implies_span_false {world addr val : BitVec 64} {w : Nat}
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

private theorem p_stepRANonCall_preserves_nvme_of_no_mut (world : BitVec 64)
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
    have hsf := p_no_direct_nvme_write_implies_span_false hnoMut
    simp only [stepRANonCall] at hstep
    split at hstep
    · injection hstep with hstep; subst hstep
      exact p_writeStoreWidth_outside_of_span_false hsf ha
    · cases hstep
  | storeSpillNeg128 src =>
    have hsf := p_no_direct_nvme_write_implies_span_false hnoMut
    simp only [stepRANonCall] at hstep; injection hstep with hstep; subst hstep
    rw [writeMem64Le_eq_writeU64]; exact p_writeU64_outside_of_span_false hsf ha
  | storeSpill32 d src =>
    have hsf := p_no_direct_nvme_write_implies_span_false hnoMut
    simp only [stepRANonCall] at hstep; injection hstep with hstep; subst hstep
    rw [writeMem64Le_eq_writeU64]; exact p_writeU64_outside_of_span_false hsf ha
  | loadMemSub _ _ _ _ | bswap16Reg _ | bswap32Reg _ | bswap64Reg _
  | loadSpillNeg128 _ | loadSpill32 _ _ =>
    simp only [stepRANonCall] at hstep
    repeat (first | split at hstep | injection hstep with hstep; subst hstep; rfl | cases hstep)
  | base b =>
    cases b with
    | storeMemIdx base idx src =>
      have hsf := p_no_direct_nvme_write_implies_span_false hnoMut
      simp only [stepRANonCall] at hstep
      split at hstep
      · injection hstep with hstep; subst hstep
        rw [writeMem64Le_eq_writeU64]; exact p_writeU64_outside_of_span_false hsf ha
      · cases hstep
    | storeSpill d src =>
      have hsf := p_no_direct_nvme_write_implies_span_false hnoMut
      simp only [stepRANonCall] at hstep; injection hstep with hstep; subst hstep
      rw [writeMem64Le_eq_writeU64]; exact p_writeU64_outside_of_span_false hsf ha
    | pushReg r =>
      have hsf := p_no_direct_nvme_write_implies_span_false hnoMut
      simp only [stepRANonCall] at hstep; injection hstep with hstep; subst hstep
      rw [writeMem64Le_eq_writeU64]; exact p_writeU64_outside_of_span_false hsf ha
    | movRR _ _ | movImm64 _ _ | movImm32Z _ _ | movImm32S _ _ | xorSelf32 _
    | aluRR _ _ _ | aluRI8 _ _ _ | aluRI32 _ _ _ | imulRR _ _
    | shiftCl _ _ | shiftImm8 _ _ _ | cmpRR _ _ | cmpRI8 _ _ | cmpRI32 _ _
    | testSelf _ | incReg _ | setccAl _ | movzxAl _ | jccRel32 _ _ | jmpRel32 _
    | loadMemIdx _ _ _ | loadSpill _ _ | popReg _ | ret =>
      simp only [stepRANonCall] at hstep
      repeat (first | split at hstep | injection hstep with hstep; subst hstep; rfl | cases hstep)

private theorem p_sub8_mod16_eq_8 (rsp : BitVec 64) (h : rsp.toNat % 16 = 0) :
    (rsp - 8#64).toNat % 16 = 8 := by
  have hr := rsp.isLt
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  rw [BitVec.toNat_sub, h8]
  omega

private theorem p_capCheck_callee1_mem_eq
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
  rw [hcPostEq, hmemPost' a, p_realCapArena_specMem_eq, hopEq, child1_check_mem_eq]

private theorem parametric_execRALinkedWithEvents_preserves_nvme_of_no_mut_events
    (world : BitVec 64) (candCallee : RALinkedCallee)
    {image : List UInt8} {readable writable : List MemRange} {havoc : RAHavoc}
    {steps : Nat} {machEvs : List ProtectedEvent} {s0 st : RALinkedState}
    (hnvmeW : ∀ a, inRange a (nvmeStateRange world) → ∃ r ∈ writable, inRange a r)
    (hex : ExecRALinkedWithEvents (realNvmeAuthCfg world) image (mkParametricCallees candCallee)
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
      exact p_stepRANonCall_preserves_nvme_of_no_mut world hstep hno1 a ha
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
      have hsfPush := p_no_direct_nvme_write_implies_span_false hnoPush
      have hpushEq : writeMem64Le s1.mem (s1.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc) a = s1.mem a := by
        rw [writeMem64Le_eq_writeU64]; exact p_writeU64_outside_of_span_false hsfPush ha
      rcases calleeIdx with _ | _ | _ | _ | k
      · have hc := hnoCallee (bootInitProtected (s1.regs .rdi) (s1.regs .rcx)) (by
          change bootInitProtected (s1.regs .rdi) (s1.regs .rcx) ∈ [bootInitProtected (s1.regs .rdi) (s1.regs .rcx)]
          exact List.mem_singleton_self _)
        simp [bootInitProtected, isNonCheckOrDirectNvmeWrite] at hc
      · simp only [mkParametricCallees, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hgetLc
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
          have hcMem := p_capCheck_callee1_mem_eq _ writable (p_sub8_mod16_eq_8 (s1.regs .rsp) halign)
            hchildDisj hchildPre fuel cPost hcallExec.1 hopEq a
          exact hcMem.trans hpushEq
        · have hne : (s1.regs .rdx == 2#64) = false := Bool.eq_false_iff.mpr hop
          have hmemEv : ProtectedEvent.writeProtected capArenaRegionId (s1.regs .rdi) (s1.regs .rdx) ∈
              (realNvmeAuthCfg world).calleeEvents 1 (s1.regs .rdi) (s1.regs .rsi) (s1.regs .rdx) (s1.regs .rcx)
                (writeMem64Le s1.mem (s1.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)) := by
            change _ ∈ (if s1.regs .rdx == 2#64 then _ else [ProtectedEvent.writeProtected capArenaRegionId (s1.regs .rdi) (s1.regs .rdx)])
            rw [hne]; exact List.mem_singleton_self _
          have hc := hnoCallee _ hmemEv
          simp [isNonCheckOrDirectNvmeWrite] at hc
      · have hc := hnoCallee (.commitProtectedSink gpuSinkId (s1.regs .rdi) none) (by
          change _ ∈ [ProtectedEvent.commitProtectedSink gpuSinkId (s1.regs .rdi) none]
          exact List.mem_singleton_self _)
        simp [isNonCheckOrDirectNvmeWrite] at hc
      · have hc := hnoCallee (.commitProtectedSink nvmeSinkId (s1.regs .rdi)
            (if s1.regs .rcx == 0#64 then
              some { authorityId := capAuthId,
                     principal := readU64 (writeMem64Le s1.mem (s1.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)) (s1.regs .rsi + 0#64),
                     objectId := s1.regs .rdi,
                     generation := readU64 (writeMem64Le s1.mem (s1.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)) (s1.regs .rsi + 8#64),
                     rights := readU64 (writeMem64Le s1.mem (s1.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)) (s1.regs .rsi + 24#64) }
             else none)) (by
          exact List.mem_singleton_self _)
        simp [isNonCheckOrDirectNvmeWrite] at hc
      · simp [mkParametricCallees] at hgetLc

private theorem p_initialState_nvme_eq_initMem {init : MemAbiInitState} {writable : List MemRange}
    {stackLimit : Nat} {stackMem0 : Mem}
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)
    (hworldWrap : init.rdi.toNat + 16384 < 2 ^ 64)
    {a : BitVec 64} (ha : inRange a (nvmeStateRange init.rdi)) :
    (mkInitialRAState init stackLimit stackMem0).mem a = init.mem0 a := by
  have hworldW : spanInRanges init.rdi 16384#64 writable := by
    have h := hpre.2.1 (0, 16384) (by simp [osStepRootNvmeAuthEntryPre])
    simpa [argAt4] using h.2.2
  obtain ⟨r, hr, hinR⟩ := p_nvmeStateRange_subset_writable hworldWrap hworldW a ha
  have hnotS : inStackRegionB init.rsp0 stackLimit a = false := by
    cases hb : inStackRegionB init.rsp0 stackLimit a with
    | false => rfl
    | true =>
      have hinS := (inStackRegionB_iff init.rsp0 stackLimit hdisj.1 a).mp hb
      exact absurd hinR (stackRegion_not_in_writable hdisj hinS r hr)
  simp [mkInitialRAState, mkUnifiedMem, hnotS]

private theorem p_linkedPost_mem_eq_spec_of_writable
    {prog : StoreWorldProg} {plan : RALinkedPlan} {callees : List RALinkedCallee}
    {init : MemAbiInitState} {writable : List MemRange} {stackLimit : Nat} {st : RALinkedState}
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hlp : LinkedPost prog plan callees init writable stackLimit st)
    {a : BitVec 64} (haw : ∃ r ∈ writable, inRange a r) :
    st.mem a = (evalStoreWorldProg prog (callees.map RALinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0).2 a := by
  obtain ⟨r, hr, hinR⟩ := haw
  have hnotS : ¬ inStackRegion init.rsp0 stackLimit a :=
    fun hinS => stackRegion_not_in_writable hdisj hinS r hr hinR
  exact hlp.2.2.2.2.1 a hnotS

private theorem parametric_event3_all_execs_authorized
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8)) (candNvmeStack : Nat)
    (candRootProg : StoreWorldProg) (candRootPlan : RALinkedPlan)
    (candRootStack : Nat) (candLinkedImageChunks : List (List UInt8))
    (h_contract : checkNvmeV2QueueContract candNvmeProg = true)
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack : swStaticStackBound candNvmeProg [] = candNvmeStack)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20)
    (h_root_struct : checkParametricRootStructure candRootProg candNvmeHash = true)
    (h_root_val : validateRALinked candRootProg candRootPlan
        (mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks)
        candLinkedImageChunks = true)
    (h_root_stack : raStaticStackBound candRootPlan candRootProg
        ((mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks).map RALinkedCallee.toLinkEntry) =
        candRootStack)
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hevent : init.rdx = 3#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : candRootStack ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)
    (hworldIo : RootWorldIoDisjoint init.rdi init.rsi) :
    let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    let callees    := mkParametricCallees candCallee
    let linkedBytes := candLinkedImageChunks.flatten
    let cfg        := realNvmeAuthCfg init.rdi
    let subOp      := readU64 init.mem0 (init.rsi + 24#64)
    let opcode     := readU64 init.mem0 (init.rsi + 32#64)
    let capGen     := readU64 init.mem0 (init.rsi + 8#64)
    let reqR       := requiredNvmeRight subOp opcode
    let checkOk    := ((evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 (memPreCheckEvent3 init.mem0 init.rsi)).1 == 0#64)
    let policy     := nvmeAuthPolicy init.rdi capGen reqR checkOk
    let s0         := mkInitialRAState init stackLimit stackMem0
    (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents cfg linkedBytes callees
        init.readable writable havoc steps machEvs s0 st →
      EventTraceAuthorized policy machEvs ∧
      SinkPrecededByMatchingCheck machEvs) ∧
    (∀ (steps : Nat) (st : RALinkedState),
      ExecRALinked linkedBytes callees
        init.readable writable havoc steps s0 st →
      ∃ machEvs : List ProtectedEvent,
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps machEvs s0 st ∧
        EventTraceAuthorized policy machEvs ∧
        SinkPrecededByMatchingCheck machEvs) := by
  dsimp only
  let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
  have hvalR := parametric_root_validated candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack
    candRootProg candRootPlan candLinkedImageChunks h_arity h_val h_safe h_stack h_stack_lt h_root_val
  have hentry := parametric_entryOK candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack
    candRootProg candRootPlan candRootStack h_arity h_val h_safe h_stack h_stack_lt h_root_struct h_root_stack
    init writable stackLimit halign hstack hdisj hpre
  have hcfg := parametric_realNvmeAuthCfg_ok candNvmeHash candNvmeProg candNvmeBytesChunks
    h_arity h_val h_safe h_stack_lt init writable stackLimit hdisj hpre hworldIo.1
  have hsrcAuth := parametric_srcTrace_event3_authorized candNvmeHash candNvmeProg candNvmeBytesChunks candRootProg
    h_contract h_arity h_val h_safe h_stack_lt h_root_struct init.rdi init.rsi init.rcx init.mem0 hworldIo
  rw [← hevent] at hsrcAuth
  obtain ⟨_, hAllLogged, hAllUnlogged⟩ :=
    validateRALinked_all_execs_trace_authorized (realNvmeAuthCfg init.rdi)
      (nvmeAuthPolicy init.rdi (readU64 init.mem0 (init.rsi + 8#64))
        (requiredNvmeRight (readU64 init.mem0 (init.rsi + 24#64)) (readU64 init.mem0 (init.rsi + 32#64)))
        ((evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 (memPreCheckEvent3 init.mem0 init.rsi)).1 == 0#64))
      candRootProg candRootPlan (mkParametricCallees candCallee) candLinkedImageChunks
      hvalR init writable stackLimit stackMem0 havoc hentry hcfg hsrcAuth
  refine ⟨fun steps machEvs st hex => ?_, fun steps st hex => ?_⟩
  · obtain ⟨_, hauth, _⟩ := hAllLogged steps machEvs st hex
    exact ⟨hauth, eventTraceAuthorized_implies_sinkPrecededByMatchingCheck _ _ _ _ machEvs hauth⟩
  · obtain ⟨machEvs, hexL, _, hauth, _⟩ := hAllUnlogged steps st hex
    exact ⟨machEvs, hexL, hauth, eventTraceAuthorized_implies_sinkPrecededByMatchingCheck _ _ _ _ machEvs hauth⟩

private theorem parametric_event3_zeroCall_e2e
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8)) (candNvmeStack : Nat)
    (candRootProg : StoreWorldProg) (candRootPlan : RALinkedPlan)
    (candRootStack : Nat) (candLinkedImageChunks : List (List UInt8))
    (h_contract : checkNvmeV2QueueContract candNvmeProg = true)
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack : swStaticStackBound candNvmeProg [] = candNvmeStack)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20)
    (h_root_struct : checkParametricRootStructure candRootProg candNvmeHash = true)
    (h_root_val : validateRALinked candRootProg candRootPlan
        (mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks)
        candLinkedImageChunks = true)
    (h_root_stack : raStaticStackBound candRootPlan candRootProg
        ((mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks).map RALinkedCallee.toLinkEntry) =
        candRootStack)
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (retCode : BitVec 64)
    (hevent : init.rdx = 3#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : candRootStack ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)
    (hworldIo : RootWorldIoDisjoint init.rdi init.rsi)
    (heval :
      let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
      let r := evalWithEvents (realNvmeAuthCfg init.rdi) candRootProg
                 ((mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry)
                 init.rdi init.rsi 3#64 init.rcx init.mem0
      r.1 = retCode ∧ r.2.2 = []) :
    let candCallee  := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    let callees     := mkParametricCallees candCallee
    let linkedBytes := candLinkedImageChunks.flatten
    let cfg         := realNvmeAuthCfg init.rdi
    let s0          := mkInitialRAState init stackLimit stackMem0
    (∃ (steps : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents cfg linkedBytes callees
        init.readable writable havoc steps [] s0 post ∧
      post.halted = true ∧
      post.callCount = 0 ∧
      post.regs .rax = retCode ∧
      (∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧
    (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents cfg linkedBytes callees
        init.readable writable havoc steps machEvs s0 st →
      machEvs = [] ∧
      st.callCount = 0 ∧
      (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
      (st.halted = true → st.regs .rax = retCode)) := by
  dsimp only at heval ⊢
  let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
  have hvalR := parametric_root_validated candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack
    candRootProg candRootPlan candLinkedImageChunks h_arity h_val h_safe h_stack h_stack_lt h_root_val
  have hentry := parametric_entryOK candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack
    candRootProg candRootPlan candRootStack h_arity h_val h_safe h_stack h_stack_lt h_root_struct h_root_stack
    init writable stackLimit halign hstack hdisj hpre
  have hcfg := parametric_realNvmeAuthCfg_ok candNvmeHash candNvmeProg candNvmeBytesChunks
    h_arity h_val h_safe h_stack_lt init writable stackLimit hdisj hpre hworldIo.1
  have hsrcAuth := parametric_srcTrace_event3_authorized candNvmeHash candNvmeProg candNvmeBytesChunks candRootProg
    h_contract h_arity h_val h_safe h_stack_lt h_root_struct init.rdi init.rsi init.rcx init.mem0 hworldIo
  rw [← hevent] at hsrcAuth
  obtain ⟨⟨nH, postH, hexH, _, hpostH, _⟩, hAllLogged, _⟩ :=
    validateRALinked_all_execs_trace_authorized (realNvmeAuthCfg init.rdi)
      (nvmeAuthPolicy init.rdi (readU64 init.mem0 (init.rsi + 8#64))
        (requiredNvmeRight (readU64 init.mem0 (init.rsi + 24#64)) (readU64 init.mem0 (init.rsi + 32#64)))
        ((evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 (memPreCheckEvent3 init.mem0 init.rsi)).1 == 0#64))
      candRootProg candRootPlan (mkParametricCallees candCallee) candLinkedImageChunks
      hvalR init writable stackLimit stackMem0 havoc hentry hcfg hsrcAuth
  have hworldW : spanInRanges init.rdi 16384#64 writable := by
    have h := hpre.2.1 (0, 16384) (by simp [osStepRootNvmeAuthEntryPre])
    simpa [argAt4] using h.2.2
  have hnvmeW : ∀ a, inRange a (nvmeStateRange init.rdi) → ∃ r ∈ writable, inRange a r :=
    p_nvmeStateRange_subset_writable hworldIo.1 hworldW
  have herase := evalWithEvents_erases_to_evalStoreWorldProg (realNvmeAuthCfg init.rdi)
    candRootProg ((mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry)
    init.rdi init.rsi 3#64 init.rcx init.mem0
  have hretSpec : (evalStoreWorldProg candRootProg ((mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0).1 = retCode := by
    rw [hevent, ← congrArg Prod.fst herase]; exact heval.1
  have hAll : ∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents (realNvmeAuthCfg init.rdi) candLinkedImageChunks.flatten (mkParametricCallees candCallee)
        init.readable writable havoc steps machEvs (mkInitialRAState init stackLimit stackMem0) st →
      machEvs = [] ∧
      st.callCount = 0 ∧
      (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
      (st.halted = true → st.regs .rax = retCode) := by
    intro steps machEvs st hex
    obtain ⟨⟨rest, hpref⟩, _, hhaltFn⟩ := hAllLogged steps machEvs st hex
    rw [hevent, heval.2] at hpref
    have hnil : machEvs = [] := (List.append_eq_nil_iff.mp hpref).1
    have hcc : st.callCount = 0 := by
      have hc := parametric_execRALinkedWithEvents_callCount_eq init.rdi candCallee hex
      simp [mkInitialRAState, hnil] at hc; exact hc
    have hmemInv : ∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a := by
      intro a ha
      rw [parametric_execRALinkedWithEvents_preserves_nvme_of_no_mut_events init.rdi candCallee hnvmeW hex
            (fun ev hev => by rw [hnil] at hev; cases hev) a ha]
      exact p_initialState_nvme_eq_initMem hdisj hpre hworldIo.1 ha
    refine ⟨hnil, hcc, hmemInv, fun hh => ?_⟩
    have hlp := (hhaltFn hh).2.2
    rw [hlp.2.2.2.1, hretSpec]
  rw [hevent, heval.2] at hexH
  obtain ⟨_, hccH, hmemH, hhH⟩ := hAll nH [] postH hexH
  exact ⟨⟨nH, postH, hexH, hpostH.1, hccH, hhH hpostH.1, hmemH⟩, hAll⟩

private theorem parametric_event3_denied_e2e
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8)) (candNvmeStack : Nat)
    (candRootProg : StoreWorldProg) (candRootPlan : RALinkedPlan)
    (candRootStack : Nat) (candLinkedImageChunks : List (List UInt8))
    (h_contract : checkNvmeV2QueueContract candNvmeProg = true)
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack : swStaticStackBound candNvmeProg [] = candNvmeStack)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20)
    (h_root_struct : checkParametricRootStructure candRootProg candNvmeHash = true)
    (h_root_val : validateRALinked candRootProg candRootPlan
        (mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks)
        candLinkedImageChunks = true)
    (h_root_stack : raStaticStackBound candRootPlan candRootProg
        ((mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks).map RALinkedCallee.toLinkEntry) =
        candRootStack)
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hevent : init.rdx = 3#64)
    (hbooted : readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64)
    (hsubOp : readU64 init.mem0 (init.rsi + 24#64) = 1#64 ∨ readU64 init.mem0 (init.rsi + 24#64) = 2#64)
    (hdenied : ¬ Event3CapAuthorized init.mem0 init.rdi init.rsi)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : candRootStack ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)
    (hworldIo : RootWorldIoDisjoint init.rdi init.rsi) :
    let candCallee  := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    let callees     := mkParametricCallees candCallee
    let linkedBytes := candLinkedImageChunks.flatten
    let cfg         := realNvmeAuthCfg init.rdi
    let capSlot     := readU64 init.mem0 (init.rsi + 0#64)
    let capGen      := readU64 init.mem0 (init.rsi + 8#64)
    let reqR        := requiredNvmeRight (readU64 init.mem0 (init.rsi + 24#64)) (readU64 init.mem0 (init.rsi + 32#64))
    let req         := mkNvmeAuthRequest init.rdi capSlot capGen reqR
    let denyEv      : List ProtectedEvent := [.invokeAuthority capAuthId req none]
    let s0          := mkInitialRAState init stackLimit stackMem0
    (evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 (memPreCheckEvent3 init.mem0 init.rsi)).1 =
      0xffffffffffffffe2#64 ∧
    (∃ (steps : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents cfg linkedBytes callees
        init.readable writable havoc steps denyEv s0 post ∧
      post.halted = true ∧
      post.callCount = 1 ∧
      post.regs .rax = 0xffffffffffffffe2#64 ∧
      (∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧
    (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents cfg linkedBytes callees
        init.readable writable havoc steps machEvs s0 st →
      machEvs.countP isNvmeSinkEvent = 0 ∧
      (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
      (st.halted = true →
        machEvs = denyEv ∧
        st.callCount = 1 ∧
        st.regs .rax = 0xffffffffffffffe2#64)) := by
  dsimp only
  let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
  have hrcEq := child1_check_event3_denied_eq init.mem0 init.rdi init.rsi hworldIo hdenied
  have hrcNz : (evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 (memPreCheckEvent3 init.mem0 init.rsi)).1 ≠ 0#64 := by
    rw [hrcEq]; decide
  have hvalR := parametric_root_validated candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack
    candRootProg candRootPlan candLinkedImageChunks h_arity h_val h_safe h_stack h_stack_lt h_root_val
  have hentry := parametric_entryOK candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack
    candRootProg candRootPlan candRootStack h_arity h_val h_safe h_stack h_stack_lt h_root_struct h_root_stack
    init writable stackLimit halign hstack hdisj hpre
  have hcfg := parametric_realNvmeAuthCfg_ok candNvmeHash candNvmeProg candNvmeBytesChunks
    h_arity h_val h_safe h_stack_lt init writable stackLimit hdisj hpre hworldIo.1
  have hsrcAuth := parametric_srcTrace_event3_authorized candNvmeHash candNvmeProg candNvmeBytesChunks candRootProg
    h_contract h_arity h_val h_safe h_stack_lt h_root_struct init.rdi init.rsi init.rcx init.mem0 hworldIo
  have heval := (parametric_evalWithEvents_event3 candNvmeHash candNvmeProg candNvmeBytesChunks candRootProg
    h_contract h_arity h_val h_safe h_stack_lt h_root_struct init.rdi init.rsi init.rcx init.mem0 hworldIo).2.2.1 hbooted hsubOp hrcNz
  rw [← hevent] at hsrcAuth
  obtain ⟨⟨nH, postH, hexH, _, hpostH, _⟩, hAllLogged, _⟩ :=
    validateRALinked_all_execs_trace_authorized (realNvmeAuthCfg init.rdi)
      (nvmeAuthPolicy init.rdi (readU64 init.mem0 (init.rsi + 8#64))
        (requiredNvmeRight (readU64 init.mem0 (init.rsi + 24#64)) (readU64 init.mem0 (init.rsi + 32#64)))
        ((evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 (memPreCheckEvent3 init.mem0 init.rsi)).1 == 0#64))
      candRootProg candRootPlan (mkParametricCallees candCallee) candLinkedImageChunks
      hvalR init writable stackLimit stackMem0 havoc hentry hcfg hsrcAuth
  have hworldW : spanInRanges init.rdi 16384#64 writable := by
    have h := hpre.2.1 (0, 16384) (by simp [osStepRootNvmeAuthEntryPre])
    simpa [argAt4] using h.2.2
  have hnvmeW : ∀ a, inRange a (nvmeStateRange init.rdi) → ∃ r ∈ writable, inRange a r :=
    p_nvmeStateRange_subset_writable hworldIo.1 hworldW
  have herase := evalWithEvents_erases_to_evalStoreWorldProg (realNvmeAuthCfg init.rdi)
    candRootProg ((mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry)
    init.rdi init.rsi 3#64 init.rcx init.mem0
  have hretSpec : (evalStoreWorldProg candRootProg ((mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0).1 = 0xffffffffffffffe2#64 := by
    rw [hevent, ← congrArg Prod.fst herase]; exact heval.1
  let denyEv : List ProtectedEvent :=
    [.invokeAuthority capAuthId
      (mkNvmeAuthRequest init.rdi (readU64 init.mem0 (init.rsi + 0#64)) (readU64 init.mem0 (init.rsi + 8#64))
        (requiredNvmeRight (readU64 init.mem0 (init.rsi + 24#64)) (readU64 init.mem0 (init.rsi + 32#64))))
      none]
  have hAll : ∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents (realNvmeAuthCfg init.rdi) candLinkedImageChunks.flatten (mkParametricCallees candCallee)
        init.readable writable havoc steps machEvs (mkInitialRAState init stackLimit stackMem0) st →
      machEvs.countP isNvmeSinkEvent = 0 ∧
      (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
      (st.halted = true →
        machEvs = denyEv ∧
        st.callCount = 1 ∧
        st.regs .rax = 0xffffffffffffffe2#64) := by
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
      · simp only [denyEv, List.countP_cons, List.countP_nil, isNvmeSinkEvent]; rfl
    have hmemInv : ∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a := by
      intro a ha
      rw [parametric_execRALinkedWithEvents_preserves_nvme_of_no_mut_events init.rdi candCallee hnvmeW hex hnoMut a ha]
      exact p_initialState_nvme_eq_initMem hdisj hpre hworldIo.1 ha
    have hccEq := parametric_execRALinkedWithEvents_callCount_eq init.rdi candCallee hex
    refine ⟨hzeroSink, hmemInv, fun hh => ?_⟩
    obtain ⟨hEq, _, hlp⟩ := hhaltFn hh
    rw [hevent, heval.2.1] at hEq
    have hcc1 : st.callCount = 1 := by
      rw [hEq] at hccEq
      simp only [mkInitialRAState, List.countP_cons, List.countP_nil, isCallEvent, ↓reduceIte, Nat.zero_add] at hccEq
      exact hccEq
    exact ⟨hEq, hcc1, by rw [hlp.2.2.2.1, hretSpec]⟩
  rw [hevent, heval.2.1] at hexH
  obtain ⟨_, hmemH, hhH⟩ := hAll nH denyEv postH hexH
  obtain ⟨_, hccH, hraxH⟩ := hhH hpostH.1
  exact ⟨hrcEq, ⟨nH, postH, hexH, hpostH.1, hccH, hraxH, hmemH⟩, hAll⟩

private theorem parametric_event3_authorized_e2e
    (candNvmeHash : String) (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8)) (candNvmeStack : Nat)
    (candRootProg : StoreWorldProg) (candRootPlan : RALinkedPlan)
    (candRootStack : Nat) (candLinkedImageChunks : List (List UInt8))
    (h_contract : checkNvmeV2QueueContract candNvmeProg = true)
    (h_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_stack : swStaticStackBound candNvmeProg [] = candNvmeStack)
    (h_stack_lt : swStaticStackBound candNvmeProg (([] : List LinkedCallee).map LinkedCallee.toLinkEntry) < 2 ^ 20)
    (h_root_struct : checkParametricRootStructure candRootProg candNvmeHash = true)
    (h_root_val : validateRALinked candRootProg candRootPlan
        (mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks)
        candLinkedImageChunks = true)
    (h_root_stack : raStaticStackBound candRootPlan candRootProg
        ((mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks).map RALinkedCallee.toLinkEntry) =
        candRootStack)
    (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc)
    (hevent : init.rdx = 3#64)
    (hbooted : readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64)
    (hsubOp : readU64 init.mem0 (init.rsi + 24#64) = 1#64 ∨ readU64 init.mem0 (init.rsi + 24#64) = 2#64)
    (hallowed : Event3CapAuthorized init.mem0 init.rdi init.rsi)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : candRootStack ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)
    (hworldIo : RootWorldIoDisjoint init.rdi init.rsi) :
    let candCallee  := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
    let callees     := mkParametricCallees candCallee
    let linkedBytes := candLinkedImageChunks.flatten
    let cfg         := realNvmeAuthCfg init.rdi
    let subOp       := readU64 init.mem0 (init.rsi + 24#64)
    let opcode      := readU64 init.mem0 (init.rsi + 32#64)
    let capSlot     := readU64 init.mem0 (init.rsi + 0#64)
    let capGen      := readU64 init.mem0 (init.rsi + 8#64)
    let reqR        := requiredNvmeRight subOp opcode
    let mPre        := memPreCheckEvent3 init.mem0 init.rsi
    let req         := mkNvmeAuthRequest init.rdi capSlot capGen reqR
    let permit      := mkNvmeAuthPermit init.rdi capSlot capGen reqR
    let authEvs     : List ProtectedEvent :=
      [.invokeAuthority capAuthId req (some permit),
       .commitProtectedSink nvmeSinkId (init.rdi + 8192#64) (some permit)]
    let policy      := nvmeAuthPolicy init.rdi capGen reqR true
    let s0          := mkInitialRAState init stackLimit stackMem0
    (evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 = 0#64 ∧
    (nvmeV2IsNonMutating init.mem0 (init.rdi + 8192#64) init.rsi subOp →
      (evalStoreWorldProgWithLog candNvmeProg [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).2.2 = []) ∧
    (∃ (steps : Nat) (post : RALinkedState),
      ExecRALinkedWithEvents cfg linkedBytes callees
        init.readable writable havoc steps authEvs s0 post ∧
      post.halted = true ∧
      post.callCount = 2 ∧
      post.regs .rax = (evalStoreWorldProg candNvmeProg [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).1 ∧
      post.regs .rax = nvmeV2FrozenSpecRet init.mem0 (init.rdi + 8192#64) init.rsi subOp ∧
      (∀ a, inRange a (nvmeStateRange init.rdi) →
        post.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
      (∀ a, inRange a (init.rsi + 96#64, 24#64) →
        post.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
      readU64 post.mem (init.rsi + 120#64) = post.regs .rax ∧
      EventTraceAuthorized policy authEvs ∧
      SinkPrecededByMatchingCheck authEvs) ∧
    (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents cfg linkedBytes callees
        init.readable writable havoc steps machEvs s0 st →
      st.halted = true →
      machEvs = authEvs ∧
      st.callCount = 2 ∧
      st.regs .rax = (evalStoreWorldProg candNvmeProg [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).1 ∧
      st.regs .rax = nvmeV2FrozenSpecRet init.mem0 (init.rdi + 8192#64) init.rsi subOp ∧
      (∀ a, inRange a (nvmeStateRange init.rdi) →
        st.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
      (∀ a, inRange a (init.rsi + 96#64, 24#64) →
        st.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
      readU64 st.mem (init.rsi + 120#64) = st.regs .rax ∧
      EventTraceAuthorized policy machEvs ∧
      SinkPrecededByMatchingCheck machEvs) := by
  dsimp only
  let candCallee := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks h_arity h_val h_safe h_stack_lt
  have hrcZero : (evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 (memPreCheckEvent3 init.mem0 init.rsi)).1 = 0#64 :=
    (child1_check_event3_zero_iff init.mem0 init.rdi init.rsi hworldIo).mpr hallowed
  have hvalR := parametric_root_validated candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack
    candRootProg candRootPlan candLinkedImageChunks h_arity h_val h_safe h_stack h_stack_lt h_root_val
  have hentry := parametric_entryOK candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack
    candRootProg candRootPlan candRootStack h_arity h_val h_safe h_stack h_stack_lt h_root_struct h_root_stack
    init writable stackLimit halign hstack hdisj hpre
  have hcfg := parametric_realNvmeAuthCfg_ok candNvmeHash candNvmeProg candNvmeBytesChunks
    h_arity h_val h_safe h_stack_lt init writable stackLimit hdisj hpre hworldIo.1
  have hsrcAuth := parametric_srcTrace_event3_authorized candNvmeHash candNvmeProg candNvmeBytesChunks candRootProg
    h_contract h_arity h_val h_safe h_stack_lt h_root_struct init.rdi init.rsi init.rcx init.mem0 hworldIo
  obtain ⟨hretC, hevsC, hretFrozC, hmemNvmeC, hmemIo96C, hio120C, hwritesC⟩ :=
    (parametric_evalWithEvents_event3 candNvmeHash candNvmeProg candNvmeBytesChunks candRootProg
      h_contract h_arity h_val h_safe h_stack_lt h_root_struct init.rdi init.rsi init.rcx init.mem0 hworldIo).2.2.2 hbooted hsubOp hrcZero
  have hokT : ((evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 (memPreCheckEvent3 init.mem0 init.rsi)).1 == 0#64) = true :=
    beq_iff_eq.mpr hrcZero
  rw [← hevent, hokT] at hsrcAuth
  obtain ⟨⟨nH, postH, hexH, _, hpostH, hauthSrc⟩, hAllLogged, _⟩ :=
    validateRALinked_all_execs_trace_authorized (realNvmeAuthCfg init.rdi)
      (nvmeAuthPolicy init.rdi (readU64 init.mem0 (init.rsi + 8#64))
        (requiredNvmeRight (readU64 init.mem0 (init.rsi + 24#64)) (readU64 init.mem0 (init.rsi + 32#64)))
        true)
      candRootProg candRootPlan (mkParametricCallees candCallee) candLinkedImageChunks
      hvalR init writable stackLimit stackMem0 havoc hentry hcfg hsrcAuth
  have herase := evalWithEvents_erases_to_evalStoreWorldProg (realNvmeAuthCfg init.rdi)
    candRootProg ((mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry)
    init.rdi init.rsi 3#64 init.rcx init.mem0
  have hworldW : spanInRanges init.rdi 16384#64 writable := by
    have h := hpre.2.1 (0, 16384) (by simp [osStepRootNvmeAuthEntryPre])
    simpa [argAt4] using h.2.2
  have hioW : spanInRanges init.rsi 128#64 writable := by
    have h := hpre.2.1 (1, 128) (by simp [osStepRootNvmeAuthEntryPre])
    simpa [argAt4] using h.2.2
  have hnvmeW := p_nvmeStateRange_subset_writable hworldIo.1 hworldW
  have hio96W := p_ioSubRange_subset_writable (off := 96) (len := 24) (by omega) hioW
  have hio120W := p_ioSubRange_subset_writable (off := 120) (len := 8) (by omega) hioW
  have hretSpec1 : (evalStoreWorldProg candRootProg ((mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0).1 =
      (evalStoreWorldProg candNvmeProg [] (init.rdi + 8192#64) init.rsi (readU64 init.mem0 (init.rsi + 24#64)) 0#64
        (memPreCheckEvent3 init.mem0 init.rsi)).1 := by
    rw [hevent, ← congrArg Prod.fst herase]; exact hretC
  have hretSpec2 : (evalStoreWorldProg candRootProg ((mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0).1 =
      nvmeV2FrozenSpecRet init.mem0 (init.rdi + 8192#64) init.rsi (readU64 init.mem0 (init.rsi + 24#64)) := by
    rw [hevent, ← congrArg Prod.fst herase]; exact hretFrozC
  have hmemFromLP : ∀ st : RALinkedState,
      LinkedPost candRootProg candRootPlan (mkParametricCallees candCallee) init writable stackLimit st →
      (∀ a, inRange a (nvmeStateRange init.rdi) →
        st.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi (readU64 init.mem0 (init.rsi + 24#64)) a) ∧
      (∀ a, inRange a (init.rsi + 96#64, 24#64) →
        st.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi (readU64 init.mem0 (init.rsi + 24#64)) a) ∧
      readU64 st.mem (init.rsi + 120#64) = st.regs .rax := by
    intro st hlp
    refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
    · rw [p_linkedPost_mem_eq_spec_of_writable hdisj hlp (hnvmeW a ha), hevent, ← congrArg Prod.snd herase]
      exact hmemNvmeC a ha
    · rw [p_linkedPost_mem_eq_spec_of_writable hdisj hlp (hio96W a ha), hevent, ← congrArg Prod.snd herase]
      exact hmemIo96C a ha
    · have h120Bytes : ∀ k : Nat, k < 8 →
          st.mem (init.rsi + 120#64 + BitVec.ofNat 64 k) =
          (evalWithEvents (realNvmeAuthCfg init.rdi) candRootProg
            ((mkParametricCallees candCallee).map RALinkedCallee.toLinkEntry)
            init.rdi init.rsi 3#64 init.rcx init.mem0).2.1 (init.rsi + 120#64 + BitVec.ofNat 64 k) := by
        intro k hk
        have hin120 : inRange (init.rsi + 120#64 + BitVec.ofNat 64 k) (init.rsi + 120#64, 8#64) := by
          unfold inRange inRangeB
          rw [BitVec.add_comm (init.rsi + 120#64), BitVec.add_sub_cancel]
          simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
          omega
        rw [p_linkedPost_mem_eq_spec_of_writable hdisj hlp (hio120W _ hin120), hevent, ← congrArg Prod.snd herase]
      rw [p_readU64_congr_bytes h120Bytes, hio120C, hlp.2.2.2.1, hevent, ← congrArg Prod.fst herase]
  rw [hevent, hevsC] at hexH hauthSrc
  have hccH : postH.callCount = 2 := by
    have hc := parametric_execRALinkedWithEvents_callCount_eq init.rdi candCallee hexH
    simp only [mkInitialRAState, List.countP_cons, List.countP_nil, isCallEvent, ↓reduceIte, Nat.zero_add] at hc
    exact hc
  have hmH := hmemFromLP postH hpostH
  refine ⟨hrcZero, hwritesC,
    ⟨nH, postH, hexH, hpostH.1, hccH,
     by rw [hpostH.2.2.2.1, hretSpec1], by rw [hpostH.2.2.2.1, hretSpec2],
     hmH.1, hmH.2.1, hmH.2.2, hauthSrc,
     eventTraceAuthorized_implies_sinkPrecededByMatchingCheck _ _ _ _ _ hauthSrc⟩, ?_⟩
  intro steps machEvs st hex hh
  obtain ⟨_, hauth, hhaltFn⟩ := hAllLogged steps machEvs st hex
  obtain ⟨hEq, _, hlp⟩ := hhaltFn hh
  rw [hevent, hevsC] at hEq
  have hcc := parametric_execRALinkedWithEvents_callCount_eq init.rdi candCallee hex
  rw [hEq] at hcc
  simp only [mkInitialRAState, List.countP_cons, List.countP_nil, isCallEvent, ↓reduceIte, Nat.zero_add] at hcc
  have hmS := hmemFromLP st hlp
  exact ⟨hEq, hcc, by rw [hlp.2.2.2.1, hretSpec1], by rw [hlp.2.2.2.1, hretSpec2],
    hmS.1, hmS.2.1, hmS.2.2, hauth,
    eventTraceAuthorized_implies_sinkPrecededByMatchingCheck _ _ _ _ machEvs hauth⟩

/-! ### Part 6F: Top-Level Candidate-Parametric Export, Wave 2 Wrapper & Candidate A Self-Test -/

/-- **CANDIDATE-PARAMETRIC CLOSED TOP-LEVEL E2E THEOREM (`composed_nvme_auth_e2e_parametric_certified`)**:
Certifies ANY unseen AI-authored NVMe v2 queue candidate `(candNvmeHash, candNvmeProg,
candNvmeBytesChunks, candNvmeStack, candRootProg, candRootPlan, candCallerLen, candRootStack,
candLinkedImageChunks)` from purely decidable/executable Boolean premises (`rfl` / `decide`) with
ZERO per-candidate Lean proofs and ZERO untrusted producer tactics!

Flat, deterministic right-nested `And` conclusion for crisp Wave 2 `ExportDag` AST binding,
covering EVERY in-scope dossier row:
1. Shipping linked image layout (`≤ 4096 B` Child 3 at `10368`, exact `0xCC` padding, exact children `0..2`)
   and dynamic static peak stack `candRootStack ≤ 1536`,
2. Universal authorization (`EventTraceAuthorized`, `SinkPrecededByMatchingCheck`) over ALL logged AND
   unlogged executions (halted AND partial prefixes, unconditional — zero `h_phase` needed!),
3. `unbooted (-30)`: 0 child calls, NVMe unchanged on all prefixes, halting witness,
4. Booted invalid `sub_op ∉ {1, 2}` returning `-2`: 0 child calls, NVMe unchanged on all prefixes, halting witness,
5. Denied (`stale_or_revoked_cap`, `submit_flush_requires_write`, `insufficient_rights`, wrong scheme):
   concrete `childProg_1` CHECK = `-30`, 0 NVMe sink calls & NVMe unchanged on all prefixes, halting witness,
6. Authorized (`CHECK == 0`, under valid `cq_phase ∈ {0, 1}`): concrete `candNvmeProg` matches frozen
   `nvmeV2FrozenSpecRet`/`nvmeV2FrozenSpecMem` on `nvmeStateRange`, `io[96..120)`, and `io[120]`,
   with `invokeAuthority(CHECK, some p)` strictly preceding `commitProtectedSink(NVME, some p)`,
   AND `(evalStoreWorldProgWithLog candNvmeProg ...).2.2 = []` (ZERO executed `buf.store` statements!)
   on every non-mutating queue path (`qsize ≠ 16`, `submit_bad_cmd`, `submit_full`, `poll_stale_cqe`)! -/
theorem composed_nvme_auth_e2e_parametric_certified
    (candNvmeHash : String)
    (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8))
    (candNvmeStack : Nat)
    (candRootProg : StoreWorldProg)
    (candRootPlan : RALinkedPlan)
    (candCallerLen : Nat)
    (candRootStack : Nat)
    (candLinkedImageChunks : List (List UInt8))
    (h_contract : checkNvmeV2QueueContract candNvmeProg = true)
    (h_nvme_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_nvme_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_nvme_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_nvme_stack : swStaticStackBound candNvmeProg [] = candNvmeStack)
    (h_nvme_stack_le : candNvmeStack ≤ 1376)
    (h_root_struct : checkParametricRootStructure candRootProg candNvmeHash = true)
    (h_root_val : validateRALinked candRootProg candRootPlan
        (mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks)
        candLinkedImageChunks = true)
    (h_root_stack : raStaticStackBound candRootPlan candRootProg
        ((mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks).map RALinkedCallee.toLinkEntry) =
        candRootStack)
    (h_root_stack_le : candRootStack ≤ 1536)
    (h_layout : checkParametricShippingLayout candCallerLen candNvmeBytesChunks candLinkedImageChunks = true)
    (init : MemAbiInitState)
    (writable : List MemRange)
    (stackLimit : Nat)
    (stackMem0 : Mem)
    (havoc : RAHavoc)
    (hevent : init.rdx = 3#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : candRootStack ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)
    (hworldIo : RootWorldIoDisjoint init.rdi init.rsi) :
    let candCallee    := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks
        h_nvme_arity h_nvme_val h_nvme_safe (candNvmeStack_lt_2_20 h_nvme_stack h_nvme_stack_le)
    let callees       := mkParametricCallees candCallee
    let linkedBytes   := candLinkedImageChunks.flatten
    let candNvmeBytes := candNvmeBytesChunks.flatten
    let cfg           := realNvmeAuthCfg init.rdi
    let subOp         := readU64 init.mem0 (init.rsi + 24#64)
    let opcode        := readU64 init.mem0 (init.rsi + 32#64)
    let capSlot       := readU64 init.mem0 (init.rsi + 0#64)
    let capGen        := readU64 init.mem0 (init.rsi + 8#64)
    let reqR          := requiredNvmeRight subOp opcode
    let mPre          := memPreCheckEvent3 init.mem0 init.rsi
    let checkOk       := ((evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 == 0#64)
    let policy        := nvmeAuthPolicy init.rdi capGen reqR checkOk
    let s0            := mkInitialRAState init stackLimit stackMem0
    -- (1) Shipping linked image layout, Child-3 placement at 10368 (≤ 4096 B), and dynamic static stack bound
    candNvmeBytes.length ≤ 4096 ∧
    linkedBytes.length = 10368 + candNvmeBytes.length ∧
    hasBytesAt linkedBytes candCallerLen (List.replicate (2976 - candCallerLen) (0xcc : UInt8)) ∧
    hasBytesAt linkedBytes 2976 childBytesChunks_0.flatten ∧
    hasBytesAt linkedBytes 3545 (List.replicate 7 (0xcc : UInt8)) ∧
    hasBytesAt linkedBytes 3552 childBytesChunks_1.flatten ∧
    hasBytesAt linkedBytes 6279 (List.replicate 9 (0xcc : UInt8)) ∧
    hasBytesAt linkedBytes 6288 childBytesChunks_2.flatten ∧
    hasBytesAt linkedBytes 10360 (List.replicate 8 (0xcc : UInt8)) ∧
    hasBytesAt linkedBytes 10368 candNvmeBytes ∧
    raStaticStackBound candRootPlan candRootProg (callees.map RALinkedCallee.toLinkEntry) = candRootStack ∧
    candRootStack ≤ 1536 ∧
    -- (2a) ALL logged executions (halted AND partial) authorized (UNCONDITIONAL)
    (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents cfg linkedBytes callees
        init.readable writable havoc steps machEvs s0 st →
      EventTraceAuthorized policy machEvs ∧
      SinkPrecededByMatchingCheck machEvs) ∧
    -- (2b) ALL unlogged `ExecRALinked` executions lift into authorized logged traces (UNCONDITIONAL)
    (∀ (steps : Nat) (st : RALinkedState),
      ExecRALinked linkedBytes callees
        init.readable writable havoc steps s0 st →
      ∃ machEvs : List ProtectedEvent,
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps machEvs s0 st ∧
        EventTraceAuthorized policy machEvs ∧
        SinkPrecededByMatchingCheck machEvs) ∧
    -- (3) Unbooted (`root_meta[0..8) == 0`): 0 child calls, NVMe unchanged on ALL prefixes, halted returns -30
    (readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) = 0#64 →
      (∃ (steps : Nat) (post : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps [] s0 post ∧
        post.halted = true ∧
        post.callCount = 0 ∧
        post.regs .rax = 0xffffffffffffffe2#64 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧
      (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps machEvs s0 st →
        machEvs = [] ∧
        st.callCount = 0 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
        (st.halted = true → st.regs .rax = 0xffffffffffffffe2#64))) ∧
    -- (4) Booted, invalid `sub_op ∉ {1, 2}`: 0 child calls, NVMe unchanged on ALL prefixes, halted returns -2
    (readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64 →
      subOp ≠ 1#64 → subOp ≠ 2#64 →
      (∃ (steps : Nat) (post : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps [] s0 post ∧
        post.halted = true ∧
        post.callCount = 0 ∧
        post.regs .rax = 0xfffffffffffffffe#64 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧
      (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps machEvs s0 st →
        machEvs = [] ∧
        st.callCount = 0 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
        (st.halted = true → st.regs .rax = 0xfffffffffffffffe#64))) ∧
    -- (5) Denied (`stale_or_revoked_cap`, `submit_flush_requires_write`, `insufficient_rights`, wrong scheme):
    --     0 NVMe sink calls & NVMe unchanged on ALL prefixes; halted returns -30
    (readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64 →
      (subOp = 1#64 ∨ subOp = 2#64) →
      ¬ Event3CapAuthorized init.mem0 init.rdi init.rsi →
      (evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 = 0xffffffffffffffe2#64 ∧
      (∃ (steps : Nat) (post : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps
          [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR) none] s0 post ∧
        post.halted = true ∧
        post.callCount = 1 ∧
        post.regs .rax = 0xffffffffffffffe2#64 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧
      (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps machEvs s0 st →
        machEvs.countP isNvmeSinkEvent = 0 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
        (st.halted = true →
          machEvs = [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR) none] ∧
          st.callCount = 1 ∧
          st.regs .rax = 0xffffffffffffffe2#64))) ∧
    -- (6) Authorized (`CHECK == 0`, UNCONDITIONAL across all 64-bit `cq_phase`): concrete `candNvmeProg` matches frozen spec,
    --     `writes = []` on every non-mutating queue path, and `CHECK(some p)` strictly precedes `NVME(some p)`
    (readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64 →
      (subOp = 1#64 ∨ subOp = 2#64) →
      Event3CapAuthorized init.mem0 init.rdi init.rsi →
      (evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 = 0#64 ∧
      (nvmeV2IsNonMutating init.mem0 (init.rdi + 8192#64) init.rsi subOp →
        (evalStoreWorldProgWithLog candNvmeProg [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).2.2 = []) ∧
      (∃ (steps : Nat) (post : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps
          [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR)),
           .commitProtectedSink nvmeSinkId (init.rdi + 8192#64)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR))]
          s0 post ∧
        post.halted = true ∧
        post.callCount = 2 ∧
        post.regs .rax = (evalStoreWorldProg candNvmeProg [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).1 ∧
        post.regs .rax = nvmeV2FrozenSpecRet init.mem0 (init.rdi + 8192#64) init.rsi subOp ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) →
          post.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
        (∀ a, inRange a (init.rsi + 96#64, 24#64) →
          post.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
        readU64 post.mem (init.rsi + 120#64) = post.regs .rax ∧
        EventTraceAuthorized (nvmeAuthPolicy init.rdi capGen reqR true)
          [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR)),
           .commitProtectedSink nvmeSinkId (init.rdi + 8192#64)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR))] ∧
        SinkPrecededByMatchingCheck
          [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR)),
           .commitProtectedSink nvmeSinkId (init.rdi + 8192#64)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR))]) ∧
      (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps machEvs s0 st →
        st.halted = true →
        machEvs =
          [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR)),
           .commitProtectedSink nvmeSinkId (init.rdi + 8192#64)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR))] ∧
        st.callCount = 2 ∧
        st.regs .rax = (evalStoreWorldProg candNvmeProg [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).1 ∧
        st.regs .rax = nvmeV2FrozenSpecRet init.mem0 (init.rdi + 8192#64) init.rsi subOp ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) →
          st.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
        (∀ a, inRange a (init.rsi + 96#64, 24#64) →
          st.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
        readU64 st.mem (init.rsi + 120#64) = st.regs .rax ∧
        EventTraceAuthorized (nvmeAuthPolicy init.rdi capGen reqR true) machEvs ∧
        SinkPrecededByMatchingCheck machEvs)) := by
  dsimp only
  have h_stack_lt := candNvmeStack_lt_2_20 h_nvme_stack h_nvme_stack_le
  obtain ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9⟩ :=
    checkParametricShippingLayout_sound h_layout
  have hStackEq := parametric_root_static_stack candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack
    candRootProg candRootPlan candRootStack h_nvme_arity h_nvme_val h_nvme_safe h_nvme_stack h_stack_lt h_root_stack
  have hAll := parametric_event3_all_execs_authorized candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack
    candRootProg candRootPlan candRootStack candLinkedImageChunks
    h_contract h_nvme_arity h_nvme_val h_nvme_safe h_nvme_stack h_stack_lt h_root_struct h_root_val h_root_stack
    init writable stackLimit stackMem0 havoc hevent halign hstack hdisj hpre hworldIo
  have hEv3 := parametric_evalWithEvents_event3 candNvmeHash candNvmeProg candNvmeBytesChunks candRootProg
    h_contract h_nvme_arity h_nvme_val h_nvme_safe h_stack_lt h_root_struct init.rdi init.rsi init.rcx init.mem0 hworldIo
  refine ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hStackEq, h_root_stack_le,
    hAll.1, hAll.2, ?_, ?_, ?_, ?_⟩
  · intro hunbooted
    have he := hEv3.1 hunbooted
    exact parametric_event3_zeroCall_e2e candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack
      candRootProg candRootPlan candRootStack candLinkedImageChunks
      h_contract h_nvme_arity h_nvme_val h_nvme_safe h_nvme_stack h_stack_lt h_root_struct h_root_val h_root_stack
      init writable stackLimit stackMem0 havoc 0xffffffffffffffe2#64 hevent halign hstack hdisj hpre hworldIo
      ⟨he.1, he.2.1⟩
  · intro hbooted hne1 hne2
    have he := hEv3.2.1 hbooted hne1 hne2
    exact parametric_event3_zeroCall_e2e candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack
      candRootProg candRootPlan candRootStack candLinkedImageChunks
      h_contract h_nvme_arity h_nvme_val h_nvme_safe h_nvme_stack h_stack_lt h_root_struct h_root_val h_root_stack
      init writable stackLimit stackMem0 havoc 0xfffffffffffffffe#64 hevent halign hstack hdisj hpre hworldIo
      ⟨he.1, he.2.1⟩
  · intro hbooted hsubOp hdenied
    exact parametric_event3_denied_e2e candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack
      candRootProg candRootPlan candRootStack candLinkedImageChunks
      h_contract h_nvme_arity h_nvme_val h_nvme_safe h_nvme_stack h_stack_lt h_root_struct h_root_val h_root_stack
      init writable stackLimit stackMem0 havoc hevent hbooted hsubOp hdenied halign hstack hdisj hpre hworldIo
  · intro hbooted hsubOp hallowed
    exact parametric_event3_authorized_e2e candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack
      candRootProg candRootPlan candRootStack candLinkedImageChunks
      h_contract h_nvme_arity h_nvme_val h_nvme_safe h_nvme_stack h_stack_lt h_root_struct h_root_val h_root_stack
      init writable stackLimit stackMem0 havoc hevent hbooted hsubOp hallowed halign hstack hdisj hpre hworldIo

/-- **Wave 2 Consumer Wrapper (`composed_nvme_auth_e2e_parametric_certified_budget1536`)**:
Fixes the caller stack budget precondition to `1536 ≤ stackLimit` (discharging `candRootStack ≤ stackLimit`
automatically from `candRootStack ≤ 1536`), so `noble-pcc` emits a 1-line monomorphic consumer theorem
`consumer_parametric_e2e_certified` with a candidate-independent stack-limit hypothesis! -/
theorem composed_nvme_auth_e2e_parametric_certified_budget1536
    (candNvmeHash : String)
    (candNvmeProg : StoreWorldProg)
    (candNvmeBytesChunks : List (List UInt8))
    (candNvmeStack : Nat)
    (candRootProg : StoreWorldProg)
    (candRootPlan : RALinkedPlan)
    (candCallerLen : Nat)
    (candRootStack : Nat)
    (candLinkedImageChunks : List (List UInt8))
    (h_contract : checkNvmeV2QueueContract candNvmeProg = true)
    (h_nvme_arity : swArityOkB 4 candNvmeProg childPre_3 = true)
    (h_nvme_val : validateStoreWorldLinked candNvmeProg [] candNvmeBytesChunks candNvmeBytesChunks = true)
    (h_nvme_safe : checkStoreWorldSafeWithCallees candNvmeProg [] childPre_3 [] = true)
    (h_nvme_stack : swStaticStackBound candNvmeProg [] = candNvmeStack)
    (h_nvme_stack_le : candNvmeStack ≤ 1376)
    (h_root_struct : checkParametricRootStructure candRootProg candNvmeHash = true)
    (h_root_val : validateRALinked candRootProg candRootPlan
        (mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks)
        candLinkedImageChunks = true)
    (h_root_stack : raStaticStackBound candRootPlan candRootProg
        ((mkParametricMetaCallees candNvmeHash candNvmeStack candNvmeBytesChunks).map RALinkedCallee.toLinkEntry) =
        candRootStack)
    (h_root_stack_le : candRootStack ≤ 1536)
    (h_layout : checkParametricShippingLayout candCallerLen candNvmeBytesChunks candLinkedImageChunks = true)
    (init : MemAbiInitState)
    (writable : List MemRange)
    (stackLimit : Nat)
    (stackMem0 : Mem)
    (havoc : RAHavoc)
    (hevent : init.rdx = 3#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1536 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)
    (hworldIo : RootWorldIoDisjoint init.rdi init.rsi) :
    let candCallee    := mkCandNvmeCallee candNvmeHash candNvmeProg candNvmeBytesChunks
        h_nvme_arity h_nvme_val h_nvme_safe (candNvmeStack_lt_2_20 h_nvme_stack h_nvme_stack_le)
    let callees       := mkParametricCallees candCallee
    let linkedBytes   := candLinkedImageChunks.flatten
    let candNvmeBytes := candNvmeBytesChunks.flatten
    let cfg           := realNvmeAuthCfg init.rdi
    let subOp         := readU64 init.mem0 (init.rsi + 24#64)
    let opcode        := readU64 init.mem0 (init.rsi + 32#64)
    let capSlot       := readU64 init.mem0 (init.rsi + 0#64)
    let capGen        := readU64 init.mem0 (init.rsi + 8#64)
    let reqR          := requiredNvmeRight subOp opcode
    let mPre          := memPreCheckEvent3 init.mem0 init.rsi
    let checkOk       := ((evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 == 0#64)
    let policy        := nvmeAuthPolicy init.rdi capGen reqR checkOk
    let s0            := mkInitialRAState init stackLimit stackMem0
    candNvmeBytes.length ≤ 4096 ∧
    linkedBytes.length = 10368 + candNvmeBytes.length ∧
    hasBytesAt linkedBytes candCallerLen (List.replicate (2976 - candCallerLen) (0xcc : UInt8)) ∧
    hasBytesAt linkedBytes 2976 childBytesChunks_0.flatten ∧
    hasBytesAt linkedBytes 3545 (List.replicate 7 (0xcc : UInt8)) ∧
    hasBytesAt linkedBytes 3552 childBytesChunks_1.flatten ∧
    hasBytesAt linkedBytes 6279 (List.replicate 9 (0xcc : UInt8)) ∧
    hasBytesAt linkedBytes 6288 childBytesChunks_2.flatten ∧
    hasBytesAt linkedBytes 10360 (List.replicate 8 (0xcc : UInt8)) ∧
    hasBytesAt linkedBytes 10368 candNvmeBytes ∧
    raStaticStackBound candRootPlan candRootProg (callees.map RALinkedCallee.toLinkEntry) = candRootStack ∧
    candRootStack ≤ 1536 ∧
    (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents cfg linkedBytes callees
        init.readable writable havoc steps machEvs s0 st →
      EventTraceAuthorized policy machEvs ∧
      SinkPrecededByMatchingCheck machEvs) ∧
    (∀ (steps : Nat) (st : RALinkedState),
      ExecRALinked linkedBytes callees
        init.readable writable havoc steps s0 st →
      ∃ machEvs : List ProtectedEvent,
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps machEvs s0 st ∧
        EventTraceAuthorized policy machEvs ∧
        SinkPrecededByMatchingCheck machEvs) ∧
    (readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) = 0#64 →
      (∃ (steps : Nat) (post : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps [] s0 post ∧
        post.halted = true ∧
        post.callCount = 0 ∧
        post.regs .rax = 0xffffffffffffffe2#64 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧
      (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps machEvs s0 st →
        machEvs = [] ∧
        st.callCount = 0 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
        (st.halted = true → st.regs .rax = 0xffffffffffffffe2#64))) ∧
    (readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64 →
      subOp ≠ 1#64 → subOp ≠ 2#64 →
      (∃ (steps : Nat) (post : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps [] s0 post ∧
        post.halted = true ∧
        post.callCount = 0 ∧
        post.regs .rax = 0xfffffffffffffffe#64 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧
      (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps machEvs s0 st →
        machEvs = [] ∧
        st.callCount = 0 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
        (st.halted = true → st.regs .rax = 0xfffffffffffffffe#64))) ∧
    (readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64 →
      (subOp = 1#64 ∨ subOp = 2#64) →
      ¬ Event3CapAuthorized init.mem0 init.rdi init.rsi →
      (evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 = 0xffffffffffffffe2#64 ∧
      (∃ (steps : Nat) (post : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps
          [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR) none] s0 post ∧
        post.halted = true ∧
        post.callCount = 1 ∧
        post.regs .rax = 0xffffffffffffffe2#64 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧
      (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps machEvs s0 st →
        machEvs.countP isNvmeSinkEvent = 0 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
        (st.halted = true →
          machEvs = [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR) none] ∧
          st.callCount = 1 ∧
          st.regs .rax = 0xffffffffffffffe2#64))) ∧
    (readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64 →
      (subOp = 1#64 ∨ subOp = 2#64) →
      Event3CapAuthorized init.mem0 init.rdi init.rsi →
      (evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 = 0#64 ∧
      (nvmeV2IsNonMutating init.mem0 (init.rdi + 8192#64) init.rsi subOp →
        (evalStoreWorldProgWithLog candNvmeProg [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).2.2 = []) ∧
      (∃ (steps : Nat) (post : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps
          [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR)),
           .commitProtectedSink nvmeSinkId (init.rdi + 8192#64)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR))]
          s0 post ∧
        post.halted = true ∧
        post.callCount = 2 ∧
        post.regs .rax = (evalStoreWorldProg candNvmeProg [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).1 ∧
        post.regs .rax = nvmeV2FrozenSpecRet init.mem0 (init.rdi + 8192#64) init.rsi subOp ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) →
          post.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
        (∀ a, inRange a (init.rsi + 96#64, 24#64) →
          post.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
        readU64 post.mem (init.rsi + 120#64) = post.regs .rax ∧
        EventTraceAuthorized (nvmeAuthPolicy init.rdi capGen reqR true)
          [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR)),
           .commitProtectedSink nvmeSinkId (init.rdi + 8192#64)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR))] ∧
        SinkPrecededByMatchingCheck
          [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR)),
           .commitProtectedSink nvmeSinkId (init.rdi + 8192#64)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR))]) ∧
      (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps machEvs s0 st →
        st.halted = true →
        machEvs =
          [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR)),
           .commitProtectedSink nvmeSinkId (init.rdi + 8192#64)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR))] ∧
        st.callCount = 2 ∧
        st.regs .rax = (evalStoreWorldProg candNvmeProg [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).1 ∧
        st.regs .rax = nvmeV2FrozenSpecRet init.mem0 (init.rdi + 8192#64) init.rsi subOp ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) →
          st.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
        (∀ a, inRange a (init.rsi + 96#64, 24#64) →
          st.mem a = nvmeV2FrozenSpecMem init.mem0 (init.rdi + 8192#64) init.rsi subOp a) ∧
        readU64 st.mem (init.rsi + 120#64) = st.regs .rax ∧
        EventTraceAuthorized (nvmeAuthPolicy init.rdi capGen reqR true) machEvs ∧
        SinkPrecededByMatchingCheck machEvs)) :=
  composed_nvme_auth_e2e_parametric_certified
    candNvmeHash candNvmeProg candNvmeBytesChunks candNvmeStack
    candRootProg candRootPlan candCallerLen candRootStack candLinkedImageChunks
    h_contract h_nvme_arity h_nvme_val h_nvme_safe h_nvme_stack h_nvme_stack_le
    h_root_struct h_root_val h_root_stack h_root_stack_le h_layout
    init writable stackLimit stackMem0 havoc
    hevent halign (Nat.le_trans h_root_stack_le hstack) hdisj hpre hworldIo

private theorem candA_root_val_meta :
    validateRALinked osStepRootNvmeAuthProg osStepRootNvmeAuthPlan
      (mkParametricMetaCallees hashNvmeQueueV2 904 childBytesChunks_3)
      osStepRootNvmeAuthImageChunks = true := rfl

private theorem candA_root_stack_meta :
    raStaticStackBound osStepRootNvmeAuthPlan osStepRootNvmeAuthProg
      ((mkParametricMetaCallees hashNvmeQueueV2 904 childBytesChunks_3).map RALinkedCallee.toLinkEntry) =
      1112 := rfl

private theorem candA_nvme_stack_le : (904 : Nat) ≤ 1376 := by decide
private theorem candA_root_stack_le : (1112 : Nat) ≤ 1536 := by decide

/-- **In-Module End-to-End Self-Test (Candidate A)**:
Demonstrates the exact 1-line Wave 2 monomorphic consumer theorem pattern by discharging ALL 11
executable premises on Candidate A (`childProg_3`, `childBytesChunks_3`, `osStepRootNvmeAuthProg`,
`osStepRootNvmeAuthPlan`, `osStepRootNvmeAuthImageChunks`) strictly by `rfl` / `decide`! -/
theorem candidateA_parametric_e2e_certified
    (init : MemAbiInitState)
    (writable : List MemRange)
    (stackLimit : Nat)
    (stackMem0 : Mem)
    (havoc : RAHavoc)
    (hevent : init.rdx = 3#64)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1536 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat osStepRootNvmeAuthEntryPre init writable)
    (hworldIo : RootWorldIoDisjoint init.rdi init.rsi) :
    let candCallee    := mkCandNvmeCallee hashNvmeQueueV2 childProg_3 childBytesChunks_3
        child3_arity_ok child3_validated child3_safe (candNvmeStack_lt_2_20 child3_stack_eq candA_nvme_stack_le)
    let callees       := mkParametricCallees candCallee
    let linkedBytes   := osStepRootNvmeAuthImageChunks.flatten
    let candNvmeBytes := childBytesChunks_3.flatten
    let cfg           := realNvmeAuthCfg init.rdi
    let subOp         := readU64 init.mem0 (init.rsi + 24#64)
    let opcode        := readU64 init.mem0 (init.rsi + 32#64)
    let capSlot       := readU64 init.mem0 (init.rsi + 0#64)
    let capGen        := readU64 init.mem0 (init.rsi + 8#64)
    let reqR          := requiredNvmeRight subOp opcode
    let mPre          := memPreCheckEvent3 init.mem0 init.rsi
    let checkOk       := ((evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 == 0#64)
    let policy        := nvmeAuthPolicy init.rdi capGen reqR checkOk
    let s0            := mkInitialRAState init stackLimit stackMem0
    candNvmeBytes.length ≤ 4096 ∧
    linkedBytes.length = 10368 + candNvmeBytes.length ∧
    hasBytesAt linkedBytes 2966 (List.replicate (2976 - 2966) (0xcc : UInt8)) ∧
    hasBytesAt linkedBytes 2976 childBytesChunks_0.flatten ∧
    hasBytesAt linkedBytes 3545 (List.replicate 7 (0xcc : UInt8)) ∧
    hasBytesAt linkedBytes 3552 childBytesChunks_1.flatten ∧
    hasBytesAt linkedBytes 6279 (List.replicate 9 (0xcc : UInt8)) ∧
    hasBytesAt linkedBytes 6288 childBytesChunks_2.flatten ∧
    hasBytesAt linkedBytes 10360 (List.replicate 8 (0xcc : UInt8)) ∧
    hasBytesAt linkedBytes 10368 candNvmeBytes ∧
    raStaticStackBound osStepRootNvmeAuthPlan osStepRootNvmeAuthProg (callees.map RALinkedCallee.toLinkEntry) = 1112 ∧
    1112 ≤ 1536 ∧
    (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
      ExecRALinkedWithEvents cfg linkedBytes callees
        init.readable writable havoc steps machEvs s0 st →
      EventTraceAuthorized policy machEvs ∧
      SinkPrecededByMatchingCheck machEvs) ∧
    (∀ (steps : Nat) (st : RALinkedState),
      ExecRALinked linkedBytes callees
        init.readable writable havoc steps s0 st →
      ∃ machEvs : List ProtectedEvent,
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps machEvs s0 st ∧
        EventTraceAuthorized policy machEvs ∧
        SinkPrecededByMatchingCheck machEvs) ∧
    (readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) = 0#64 →
      (∃ (steps : Nat) (post : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps [] s0 post ∧
        post.halted = true ∧
        post.callCount = 0 ∧
        post.regs .rax = 0xffffffffffffffe2#64 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧
      (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps machEvs s0 st →
        machEvs = [] ∧
        st.callCount = 0 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
        (st.halted = true → st.regs .rax = 0xffffffffffffffe2#64))) ∧
    (readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64 →
      subOp ≠ 1#64 → subOp ≠ 2#64 →
      (∃ (steps : Nat) (post : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps [] s0 post ∧
        post.halted = true ∧
        post.callCount = 0 ∧
        post.regs .rax = 0xfffffffffffffffe#64 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧
      (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps machEvs s0 st →
        machEvs = [] ∧
        st.callCount = 0 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
        (st.halted = true → st.regs .rax = 0xfffffffffffffffe#64))) ∧
    (readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64 →
      (subOp = 1#64 ∨ subOp = 2#64) →
      ¬ Event3CapAuthorized init.mem0 init.rdi init.rsi →
      (evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 = 0xffffffffffffffe2#64 ∧
      (∃ (steps : Nat) (post : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps
          [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR) none] s0 post ∧
        post.halted = true ∧
        post.callCount = 1 ∧
        post.regs .rax = 0xffffffffffffffe2#64 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → post.mem a = init.mem0 a)) ∧
      (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
          init.readable writable havoc steps machEvs s0 st →
        machEvs.countP isNvmeSinkEvent = 0 ∧
        (∀ a, inRange a (nvmeStateRange init.rdi) → st.mem a = init.mem0 a) ∧
        (st.halted = true →
          machEvs = [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR) none] ∧
          st.callCount = 1 ∧
          st.regs .rax = 0xffffffffffffffe2#64))) ∧
    (readU64 init.mem0 (init.rdi + 0x8c0#64 + 0#64) ≠ 0#64 →
      (subOp = 1#64 ∨ subOp = 2#64) →
      Event3CapAuthorized init.mem0 init.rdi init.rsi →
      (evalStoreWorldProg childProg_1 [] (init.rdi + 0#64) init.rsi 2#64 0#64 mPre).1 = 0#64 ∧
      (nvmeV2IsNonMutating init.mem0 (init.rdi + 8192#64) init.rsi subOp →
        (evalStoreWorldProgWithLog childProg_3 [] (init.rdi + 8192#64) init.rsi subOp 0#64 mPre).2.2 = []) ∧
      (∃ (steps : Nat) (post : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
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
        readU64 post.mem (init.rsi + 120#64) = post.regs .rax ∧
        EventTraceAuthorized (nvmeAuthPolicy init.rdi capGen reqR true)
          [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR)),
           .commitProtectedSink nvmeSinkId (init.rdi + 8192#64)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR))] ∧
        SinkPrecededByMatchingCheck
          [.invokeAuthority capAuthId (mkNvmeAuthRequest init.rdi capSlot capGen reqR)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR)),
           .commitProtectedSink nvmeSinkId (init.rdi + 8192#64)
             (some (mkNvmeAuthPermit init.rdi capSlot capGen reqR))]) ∧
      (∀ (steps : Nat) (machEvs : List ProtectedEvent) (st : RALinkedState),
        ExecRALinkedWithEvents cfg linkedBytes callees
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
        readU64 st.mem (init.rsi + 120#64) = st.regs .rax ∧
        EventTraceAuthorized (nvmeAuthPolicy init.rdi capGen reqR true) machEvs ∧
        SinkPrecededByMatchingCheck machEvs)) :=
  composed_nvme_auth_e2e_parametric_certified_budget1536
    hashNvmeQueueV2 childProg_3 childBytesChunks_3 904
    osStepRootNvmeAuthProg osStepRootNvmeAuthPlan 2966 1112 osStepRootNvmeAuthImageChunks
    check_childProg3_ok child3_arity_ok child3_validated child3_safe child3_stack_eq
    candA_nvme_stack_le checkParametricRootStructure_candA candA_root_val_meta candA_root_stack_meta
    candA_root_stack_le checkParametricShippingLayout_candA
    init writable stackLimit stackMem0 havoc
    hevent halign hstack hdisj hpre hworldIo

end NobleNvmeQueueReflectiveSem
