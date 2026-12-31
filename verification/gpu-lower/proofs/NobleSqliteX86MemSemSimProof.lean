import X86_64MemSem
import NobleSqliteMemSemBridgeProof

/-!
# NobleSqliteX86MemSemSimProof — Direct Step-by-Step & Multi-Step Simulation (`stepX86Sql` → `X86_64MemSem`)

Discharges the remaining SQLite open boundary in `docs/SCOPE_CARD.md §4.10`:
proves a **direct step-by-step and multi-step execution simulation** connecting the 30-opcode
concrete SQLite x86-64 semantics (`NobleSqliteBehavioralRefineProof.stepX86Sql` / `execX86Sql`)
directly into Noble's shared, frame-checked, Intel-SDM-poison-flag semantics
(`X86_64MemSem.execMemInstr` / `execMemLoop` / `execX86MemAbi`) across all three verbatim
shipped SQLite machine-code images:
- `sqlBtreeBsearchX86Bytes` (`86 B`, `25` instructions)
- `sqlWalChecksumX86Bytes` (`150 B`, `44` instructions)
- `sqlVarintBatchX86Bytes` (`163 B`, `37` instructions)

Pure Lean 4.35 (`0 sorry`, `0 admit`, `0 axiom`, `0 partial`, `0 native_decide`, `0 bv_decide`,
`#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`).
-/

set_option autoImplicit false

namespace NobleSqliteX86MemSemSimProof

open NobleMemSem
open X86_64MemSem
open NobleSqliteBehavioralRefineProof
open NobleSqliteMemSemBridgeProof

/-! ============================================================================
    SECTION 1: Exact 30-Opcode Translation & Strengthened CFG Verifier
    ============================================================================ -/

/-- Exact translation from signed `Int` displacement to `Option (BitVec 64)` matching
    `X86_64MemSem.decodeModRM` (`0 ↦ none`, nonzero `d ↦ some (BitVec.ofInt 64 d)`). -/
def sqlDispToOptBv (disp : Int) : Option (BitVec 64) :=
  if disp == 0 then none else some (BitVec.ofInt 64 disp)

/-- Exact translation of all 30 `SqlX86Op` constructors into shared `X86_64MemSem.X86MemInstr`. -/
def sqlOpToMemInstr (nextPc : Nat) : SqlX86Op → Option X86MemInstr
  | .xor32RR dst src =>
      some (.aluRR .w32 .xor (sqlGprToMemReg dst) (sqlGprToMemReg src))
  | .mov32RR dst src =>
      some (.movRR .w32 (sqlGprToMemReg dst) (sqlGprToMemReg src))
  | .mov64RR dst src =>
      some (.movRR .w64 (sqlGprToMemReg dst) (sqlGprToMemReg src))
  | .mov32Imm dst imm =>
      some (.movImm .w32 (sqlGprToMemReg dst) (BitVec.ofNat 64 imm.toNat))
  | .test64RR lhs rhs =>
      some (.testRR .w64 (sqlGprToMemReg lhs) (sqlGprToMemReg rhs))
  | .test32Imm32 lhs imm =>
      some (.testRI .w32 (sqlGprToMemReg lhs) (BitVec.ofNat 64 imm.toNat))
  | .cmp64RR lhs rhs =>
      some (.aluRR .w64 .cmp (sqlGprToMemReg lhs) (sqlGprToMemReg rhs))
  | .cmp64Imm8 lhs imm =>
      some (.aluRI .w64 .cmp (sqlGprToMemReg lhs) (BitVec.ofInt 64 imm))
  | .add64RR dst src =>
      some (.aluRR .w64 .add (sqlGprToMemReg dst) (sqlGprToMemReg src))
  | .add32RR dst src =>
      some (.aluRR .w32 .add (sqlGprToMemReg dst) (sqlGprToMemReg src))
  | .add64Imm8 dst imm =>
      some (.aluRI .w64 .add (sqlGprToMemReg dst) (BitVec.ofInt 64 imm))
  | .sub64RR dst src =>
      some (.aluRR .w64 .sub (sqlGprToMemReg dst) (sqlGprToMemReg src))
  | .sub64Imm8 dst imm =>
      some (.aluRI .w64 .sub (sqlGprToMemReg dst) (BitVec.ofInt 64 imm))
  | .and32Imm8 dst imm =>
      some (.aluRI .w32 .and (sqlGprToMemReg dst) (BitVec.ofInt 64 imm))
  | .or64RR dst src =>
      some (.aluRR .w64 .or (sqlGprToMemReg dst) (sqlGprToMemReg src))
  | .shr64Imm8 dst imm =>
      some (.shift .w64 .shr (sqlGprToMemReg dst) (.imm imm.toNat))
  | .shl64Imm8 dst imm =>
      some (.shift .w64 .shl (sqlGprToMemReg dst) (.imm imm.toNat))
  | .not64 dst =>
      some (.not .w64 (sqlGprToMemReg dst))
  | .cmov64RR c dst src =>
      some (.cmov .w64 (sqlCondToMemCond c) (sqlGprToMemReg dst) (sqlGprToMemReg src))
  | .lea64Disp8 dst base disp =>
      some (.lea .w64 (sqlGprToMemReg dst)
        { base := some (sqlGprToMemReg base), index := none, disp := sqlDispToOptBv disp })
  | .lea32BaseIdx dst base idx =>
      some (.lea .w32 (sqlGprToMemReg dst)
        { base := some (sqlGprToMemReg base), index := some (sqlGprToMemReg idx, 0), disp := none })
  | .load64Indexed8 dst base idx =>
      some (.load .w64 (sqlGprToMemReg dst)
        { base := some (sqlGprToMemReg base), index := some (sqlGprToMemReg idx, 3), disp := none })
  | .store64Indexed8 base idx src =>
      some (.store .w64
        { base := some (sqlGprToMemReg base), index := some (sqlGprToMemReg idx, 3), disp := none }
        (sqlGprToMemReg src))
  | .loadU8Indexed1 dst base idx =>
      some (.loadZx8 (sqlGprToMemReg dst)
        { base := some (sqlGprToMemReg base), index := some (sqlGprToMemReg idx, 0), disp := none })
  | .add32MemDisp dst base disp =>
      some (.aluRM .w32 .add (sqlGprToMemReg dst)
        { base := some (sqlGprToMemReg base), index := none, disp := sqlDispToOptBv disp })
  | .loadU32BaseDisp dst base disp =>
      some (.load .w32 (sqlGprToMemReg dst)
        { base := some (sqlGprToMemReg base), index := none, disp := sqlDispToOptBv disp })
  | .storeU32BaseDisp base src disp =>
      some (.store .w32
        { base := some (sqlGprToMemReg base), index := none, disp := sqlDispToOptBv disp }
        (sqlGprToMemReg src))
  | .jccRel32 c rel =>
      match resolveRelTarget nextPc rel with
      | some tgt => some (.jcc (sqlCondToMemCond c) tgt)
      | none     => none
  | .jmpRel32 rel =>
      match resolveRelTarget nextPc rel with
      | some tgt => some (.jmp tgt)
      | none     => none
  | .ret => some .ret

/-- True iff `c` observes either `CF` (`b`/`ae`) or `OF` (`l`/`ge`). -/
def condReadsCfOrOf : SqlCond → Bool
  | .b  => true
  | .ae => true
  | .l  => true
  | .ge => true
  | _   => false

/-- True iff `op` observes `CF` or `OF` (strengthens `opReadsCf` to cover Intel SDM shift-OF poison). -/
def opReadsCfOrOf : SqlX86Op → Bool
  | .jccRel32 c _   => condReadsCfOrOf c
  | .cmov64RR c _ _ => condReadsCfOrOf c
  | _               => false

/-- True iff `op` modifies `rsp` (forbidden in leaf SQLite kernels to keep `rspDirty = false`). -/
def opWritesRsp : SqlX86Op → Bool
  | .xor32RR d _ | .mov32RR d _ | .mov64RR d _ | .mov32Imm d _
  | .add64RR d _ | .add32RR d _ | .add64Imm8 d _ | .sub64RR d _ | .sub64Imm8 d _
  | .and32Imm8 d _ | .or64RR d _ | .shr64Imm8 d _ | .shl64Imm8 d _
  | .not64 d | .cmov64RR _ d _ | .lea64Disp8 d _ _ | .lea32BaseIdx d _ _
  | .load64Indexed8 d _ _ | .loadU8Indexed1 d _ _ | .add32MemDisp d _ _
  | .loadU32BaseDisp d _ _ => d == .rsp
  | _ => false

/-- True iff shift immediate count is nonzero mod 64 (so `execShift64` defines `ZF` and `SF`). -/
def opShiftCountOk : SqlX86Op → Bool
  | .shr64Imm8 _ imm => (imm.toNat % 64) != 0
  | .shl64Imm8 _ imm => (imm.toNat % 64) != 0
  | _                => true

/-- Check that every decoded SQLite instruction `(pc, op, nextPc)` matches the corresponding
    `X86_64MemSem.DecodedMemInstr` in `memProg` identically, does not write `rsp`, has
    valid nonzero shift counts, and every `.ret` resides at an actual `0xC3` byte. -/
def instsMatchMemProg (code : Nat → Option UInt8) :
    List (Nat × SqlX86Op × Nat) → List DecodedMemInstr → Bool
  | [], [] => true
  | (pc, op, nextPc) :: restSql, di :: restMem =>
      di.offset == pc &&
      di.nextPc == nextPc &&
      !opWritesRsp op &&
      opShiftCountOk op &&
      (match op with | .ret => code pc == some 0xC3 | _ => true) &&
      (match sqlOpToMemInstr nextPc op with
       | some mi => di.instr == mi
       | none    => false) &&
      instsMatchMemProg code restSql restMem
  | _, _ => false

/-- Strengthened CFG worklist verifier: proves ZERO reachable paths from any `shr`/`shl`
    to any `CF`- or `OF`-observing instruction (`.b`, `.ae`, `.l`, `.ge`) without an
    intervening hardware-exact flag write, and every instruction decodes & targets cleanly. -/
def exploreShiftCfOfSafe (insts : List (Nat × SqlX86Op × Nat)) :
    Nat → List (Nat × Bool) → List (Nat × Bool) → Bool
  | 0, [], _ => true
  | 0, _ :: _, _ => false
  | _ + 1, [], _ => true
  | fuel + 1, (pc, dirty) :: wl, visited =>
      if memStatePair visited (pc, dirty) then
        exploreShiftCfOfSafe insts fuel wl visited
      else
        match lookupInst insts pc with
        | none => false
        | some (op, nextPc) =>
            if dirty && opReadsCfOrOf op then
              false
            else
              match opSuccessors op nextPc with
              | none => false
              | some succs =>
                  let dirty' := nextCfDirty op dirty
                  let newItems := succs.map (fun s => (s, dirty'))
                  exploreShiftCfOfSafe insts fuel (newItems ++ wl) ((pc, dirty) :: visited)

/-- Complete static simulation-eligibility verifier for an x86-64 byte image `bs`. -/
def verifySqlMemSimImage (bs : List UInt8) : Bool :=
  match decodeAllSqlInsts (codeMapOfList bs) bs.length (bs.length + 1) 0,
        X86_64MemSem.decodeProgram bs with
  | some sqlInsts, some memProg =>
      instsMatchMemProg (codeMapOfList bs) sqlInsts memProg &&
      exploreShiftCfOfSafe sqlInsts (2 * bs.length + 32) [(0, false)] []
  | _, _ => false

/-- **All Three Verbatim Shipped SQLite Images Pass Exact `X86_64MemSem` Decode & Shift-CF/OF CFG Check**:
    - `sqlBtreeBsearchX86Bytes` (`86 B`, 25 insns)
    - `sqlWalChecksumX86Bytes` (`150 B`, 44 insns)
    - `sqlVarintBatchX86Bytes` (`163 B`, 37 insns) -/
theorem sql_three_images_decode_and_cfg_sim_verified :
    verifySqlMemSimImage sqlBtreeBsearchX86Bytes = true ∧
    verifySqlMemSimImage sqlWalChecksumX86Bytes = true ∧
    verifySqlMemSimImage sqlVarintBatchX86Bytes = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ============================================================================
    SECTION 2: State Simulation Relation, 32/64-Bit Flag & Memory Lemmas
    ============================================================================ -/

/-- Exact register, flag, memory, and stack-hygiene simulation relation between `X86SqlState`
    and `X86_64MemSem.MemState`, parameterized by `cfOfDirty : Bool`. -/
structure SqlMemStateRel (cfOfDirty : Bool) (stSql : X86SqlState) (stMem : MemState) : Prop where
  regs_eq      : ∀ r : SqlGpr, getReg64 stMem (sqlGprToMemReg r) = (stSql.regs.get r).toBitVec
  zf_eq        : stMem.flags.zf = some stSql.flags.zf
  sf_eq        : stMem.flags.sf = some stSql.flags.sf
  cfOf_clean   : cfOfDirty = false → stMem.flags = sqlFlagsToMemFlags stSql.flags
  mem_eq       : ∀ a : BitVec 64, stMem.mem a = stSql.mem a.toNat
  rspDirty_ok  : stMem.rspDirty = false
  stack_empty  : stMem.stack = []
  stackAlloc_0 : stMem.stackAlloc = 0
  fault_ok     : stMem.fault = false

/-- Memory safety & non-wrapping precondition for a single `SqlX86Op` executed on `stSql`
    against the `readable` / `writable` frames of `X86_64MemSem.MemState`. -/
def sqlOpMemAuthorized (readable writable : List MemRange) (stSql : X86SqlState) : SqlX86Op → Prop
  | .load64Indexed8 _ base idx =>
      let addr := ((stSql.regs.get base) + (stSql.regs.get idx) * 8).toBitVec
      addr.toNat + 8 ≤ 2 ^ 64 ∧
      (inAnyRangeSpanB addr 8 readable = true ∨ inAnyRangeSpanB addr 8 writable = true)
  | .store64Indexed8 base idx _ =>
      let addr := ((stSql.regs.get base) + (stSql.regs.get idx) * 8).toBitVec
      addr.toNat + 8 ≤ 2 ^ 64 ∧ inAnyRangeSpanB addr 8 writable = true
  | .loadU8Indexed1 _ base idx =>
      let addr := ((stSql.regs.get base) + (stSql.regs.get idx)).toBitVec
      inAnyRangeSpanB addr 1 readable = true ∨ inAnyRangeSpanB addr 1 writable = true
  | .add32MemDisp _ base disp =>
      let addr := ((stSql.regs.get base) + imm64OfInt disp).toBitVec
      addr.toNat + 4 ≤ 2 ^ 64 ∧
      (inAnyRangeSpanB addr 4 readable = true ∨ inAnyRangeSpanB addr 4 writable = true)
  | .loadU32BaseDisp _ base disp =>
      let addr := ((stSql.regs.get base) + imm64OfInt disp).toBitVec
      addr.toNat + 4 ≤ 2 ^ 64 ∧
      (inAnyRangeSpanB addr 4 readable = true ∨ inAnyRangeSpanB addr 4 writable = true)
  | .storeU32BaseDisp base _ disp =>
      let addr := ((stSql.regs.get base) + imm64OfInt disp).toBitVec
      addr.toNat + 4 ≤ 2 ^ 64 ∧ inAnyRangeSpanB addr 4 writable = true
  | _ => True

/-! ### Low-Level Arithmetic, Register, Flag & Memory Congruence Helpers -/

private theorem sqlGpr_inj {r1 r2 : SqlGpr} (h : sqlGprToMemReg r1 = sqlGprToMemReg r2) : r1 = r2 := by
  have h1 := congrArg memRegToSqlGpr h
  rw [sqlGpr_memReg_left_inv, sqlGpr_memReg_left_inv] at h1
  exact h1

private theorem getReg64_setReg64_sql (stMem : MemState) (r q : SqlGpr) (v : BitVec 64) :
    getReg64 (setReg64 stMem (sqlGprToMemReg r) v) (sqlGprToMemReg q) =
      if q == r then v else getReg64 stMem (sqlGprToMemReg q) := by
  cases r <;> cases q <;> rfl

private theorem sqlRegFile_get_set (rf : SqlRegFile) (r q : SqlGpr) (v : UInt64) :
    (rf.set r v).get q = if q == r then v else rf.get q := by
  cases r <;> cases q <;> rfl

private theorem setReg64_preserves_meta (stMem : MemState) (r : SqlGpr) (hr : r ≠ .rsp) (v : BitVec 64) :
    (setReg64 stMem (sqlGprToMemReg r) v).flags = stMem.flags ∧
    (setReg64 stMem (sqlGprToMemReg r) v).mem = stMem.mem ∧
    (setReg64 stMem (sqlGprToMemReg r) v).rspDirty = stMem.rspDirty ∧
    (setReg64 stMem (sqlGprToMemReg r) v).stack = stMem.stack ∧
    (setReg64 stMem (sqlGprToMemReg r) v).stackAlloc = stMem.stackAlloc ∧
    (setReg64 stMem (sqlGprToMemReg r) v).fault = stMem.fault ∧
    (setReg64 stMem (sqlGprToMemReg r) v).readable = stMem.readable ∧
    (setReg64 stMem (sqlGprToMemReg r) v).writable = stMem.writable := by
  cases r <;> first | exact absurd rfl hr | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem setReg64_regs_rel {stSql : X86SqlState} {stMem : MemState}
    (hregs : ∀ q : SqlGpr, getReg64 stMem (sqlGprToMemReg q) = (stSql.regs.get q).toBitVec)
    (r : SqlGpr) (v : UInt64) :
    ∀ q : SqlGpr,
      getReg64 (setReg64 stMem (sqlGprToMemReg r) v.toBitVec) (sqlGprToMemReg q) =
        ((stSql.regs.set r v).get q).toBitVec := by
  intro q
  rw [getReg64_setReg64_sql, sqlRegFile_get_set]
  split
  · rfl
  · exact hregs q

private theorem extractLsb'_toNat_eq {w : Nat} (x : BitVec w) (start len : Nat) :
    (BitVec.extractLsb' start len x).toNat = (x.toNat / 2 ^ start) % 2 ^ len := by
  rw [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

private theorem uint64_toUInt32_toBitVec (u : UInt64) :
    u.toUInt32.toBitVec = BitVec.extractLsb' 0 32 u.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [extractLsb'_toNat_eq, Nat.pow_zero, Nat.div_one]
  cases u with | ofBitVec b =>
    change (BitVec.setWidth 32 b).toNat = b.toNat % 2 ^ 32
    exact BitVec.toNat_setWidth 32 b

private theorem uint32_toUInt64_toBitVec (u : UInt32) :
    u.toUInt64.toBitVec = BitVec.zeroExtend 64 u.toBitVec := by
  cases u with | ofBitVec b => rfl

private theorem uint8_toUInt64_toBitVec (u : UInt8) :
    u.toUInt64.toBitVec = BitVec.zeroExtend 64 u.toBitVec := by
  cases u with | ofBitVec b => rfl

private theorem imm64OfInt_toBitVec (i : Int) :
    (imm64OfInt i).toBitVec = BitVec.ofInt 64 i := by
  unfold imm64OfInt ofSigned64
  apply BitVec.eq_of_toNat_eq
  have hp : (sqlPow64 : Int) = (2 ^ 64 : Int) := rfl
  change (((i % (sqlPow64 : Int) + (sqlPow64 : Int)) % (sqlPow64 : Int)).toNat) % 2 ^ 64 =
      (BitVec.ofInt 64 i).toNat
  rw [hp, BitVec.toNat_ofInt]
  have hm : (i % (2 ^ 64 : Int) + (2 ^ 64 : Int)) % (2 ^ 64 : Int) = i % (2 ^ 64 : Int) := by omega
  rw [hm]
  have hnonneg : 0 ≤ i % (2 ^ 64 : Int) := Int.emod_nonneg i (by decide)
  have hlt : i % (2 ^ 64 : Int) < (2 ^ 64 : Int) := Int.emod_lt_of_pos i (by decide)
  have htoNat : (i % (2 ^ 64 : Int)).toNat < 2 ^ 64 := by omega
  exact Nat.mod_eq_of_lt htoNat

private theorem imm32OfInt_toBitVec (i : Int) :
    (imm32OfInt i).toBitVec = BitVec.extractLsb' 0 32 (BitVec.ofInt 64 i) := by
  unfold imm32OfInt
  apply BitVec.eq_of_toNat_eq
  rw [extractLsb'_toNat_eq, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofInt]
  have hp : (sqlPow32 : Int) = (2 ^ 32 : Int) := rfl
  change (((i % (sqlPow32 : Int) + (sqlPow32 : Int)) % (sqlPow32 : Int)).toNat) % 2 ^ 32 =
      (i % (2 ^ 64 : Int)).toNat % 2 ^ 32
  rw [hp]
  have hm : (i % (2 ^ 32 : Int) + (2 ^ 32 : Int)) % (2 ^ 32 : Int) = i % (2 ^ 32 : Int) := by omega
  rw [hm]
  have h1 : (i % (2 ^ 32 : Int)).toNat < 2 ^ 32 := by
    have ha := Int.emod_nonneg i (show (2 ^ 32 : Int) ≠ 0 by decide)
    have hb := Int.emod_lt_of_pos i (show (0 : Int) < 2 ^ 32 by decide)
    omega
  rw [Nat.mod_eq_of_lt h1]
  have hdiv : (2 ^ 64 : Int) = (2 ^ 32 : Int) * (2 ^ 32 : Int) := by decide
  have hnonneg64 : 0 ≤ i % (2 ^ 64 : Int) := Int.emod_nonneg i (by decide)
  have hnonneg32 : 0 ≤ i % (2 ^ 32 : Int) := Int.emod_nonneg i (by decide)
  have hrem : (i % (2 ^ 64 : Int)) % (2 ^ 32 : Int) = i % (2 ^ 32 : Int) := by
    rw [hdiv, Int.emod_emod_of_dvd]
    exact ⟨2 ^ 32, rfl⟩
  omega

private theorem bv32_msb_eq_pow31 (x : BitVec 32) :
    x.msb = decide (2147483648 ≤ x.toNat) := by
  rw [BitVec.msb_eq_decide]

private theorem uint32_beq_zero_eq_bv (x : UInt32) :
    (x == 0) = (x.toBitVec == 0#32) := by
  cases x with | ofBitVec b => rfl

private theorem uint32_add_toBitVec (a b : UInt32) :
    (a + b).toBitVec = a.toBitVec + b.toBitVec := by
  cases a; cases b; rfl

theorem sql_addFlags32_eq_x86MemSem (a b : UInt32) :
    sqlFlagsToMemFlags (addFlags32 a b) = addFlags a.toBitVec b.toBitVec := by
  unfold sqlFlagsToMemFlags addFlags32 addFlags
  dsimp only
  have hadd : (a + b).toBitVec = a.toBitVec + b.toBitVec := uint32_add_toBitVec a b
  have hzf : (a + b == 0) = (a.toBitVec + b.toBitVec == 0#32) := by
    rw [uint32_beq_zero_eq_bv, hadd]
  have hma : a.toBitVec.msb = decide (2147483648 ≤ a.toNat) := bv32_msb_eq_pow31 a.toBitVec
  have hmb : b.toBitVec.msb = decide (2147483648 ≤ b.toNat) := bv32_msb_eq_pow31 b.toBitVec
  have hms : (a.toBitVec + b.toBitVec).msb = decide (2147483648 ≤ (a + b).toNat) := by
    rw [← hadd]; exact bv32_msb_eq_pow31 (a + b).toBitVec
  have hcf : decide (sqlPow32 ≤ a.toNat + b.toNat) = BitVec.ult (a.toBitVec + b.toBitVec) a.toBitVec := by
    simp only [BitVec.ult, BitVec.toNat_add, UInt32.toNat]
    have ha : a.toBitVec.toNat < 2 ^ 32 := a.toBitVec.isLt
    have hb : b.toBitVec.toNat < 2 ^ 32 := b.toBitVec.isLt
    have hp : sqlPow32 = 2 ^ 32 := rfl
    rw [hp]
    by_cases hge : 2 ^ 32 ≤ a.toBitVec.toNat + b.toBitVec.toNat
    · have hlt : (a.toBitVec.toNat + b.toBitVec.toNat) % 2 ^ 32 < a.toBitVec.toNat := by omega
      rw [decide_eq_true hge, decide_eq_true hlt]
    · have hnlt : ¬ ((a.toBitVec.toNat + b.toBitVec.toNat) % 2 ^ 32 < a.toBitVec.toNat) := by omega
      rw [decide_eq_false hge, decide_eq_false hnlt]
  rw [hzf, hma, hmb, hms, hcf]
  congr 1
  exact congrArg some (by
    cases decide (2147483648 ≤ a.toNat) <;>
    cases decide (2147483648 ≤ b.toNat) <;>
    cases decide (2147483648 ≤ (a + b).toNat) <;> rfl)

theorem sql_logicFlags32_eq_x86MemSem (r : UInt32) :
    sqlFlagsToMemFlags (logicFlags32 r) = logicFlags r.toBitVec := by
  unfold sqlFlagsToMemFlags logicFlags32 logicFlags
  dsimp only
  rw [uint32_beq_zero_eq_bv, bv32_msb_eq_pow31 r.toBitVec]
  rfl

private theorem sql_evalCond_sim {cfOfDirty : Bool} {stSql : X86SqlState} {stMem : MemState}
    (hrel : SqlMemStateRel cfOfDirty stSql stMem) (c : SqlCond)
    (hSafe : cfOfDirty = true → condReadsCfOrOf c = false) :
    evalCond (sqlCondToMemCond c) stMem.flags = some (c.eval stSql.flags) := by
  cases hdir : cfOfDirty with
  | false =>
      rw [hrel.cfOf_clean hdir]
      exact sql_evalCond_eq_x86MemSem stSql.flags c
  | true =>
      have hnc := hSafe hdir
      cases c with
      | e => simp only [sqlCondToMemCond, evalCond, SqlCond.eval, hrel.zf_eq]
      | ne => simp only [sqlCondToMemCond, evalCond, SqlCond.eval, hrel.zf_eq]
      | b => simp [condReadsCfOrOf] at hnc
      | ae => simp [condReadsCfOrOf] at hnc
      | l => simp [condReadsCfOrOf] at hnc
      | ge => simp [condReadsCfOrOf] at hnc

private theorem bv64_add_small_toNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem testBit_add_256 (x y i : Nat) (hx : x < 256) :
    (x + 256 * y).testBit i = if i < 8 then x.testBit i else y.testBit (i - 8) := by
  have hx' : x < 2 ^ 8 := hx
  have hmul : x + 256 * y = x + 2 ^ 8 * y := rfl
  rw [hmul]
  by_cases hlt : i < 8
  · simp only [hlt, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdvd : 2 ^ (i + 1) ∣ 2 ^ 8 := Nat.pow_dvd_pow 2 (by omega)
    rcases hdvd with ⟨m, hm⟩
    have hm' : 2 ^ 8 = 2 ^ i * (2 * m) := by
      calc 2 ^ 8 = 2 ^ (i + 1) * m := hm
        _ = 2 ^ i * 2 * m := by rw [Nat.pow_succ]
        _ = 2 ^ i * (2 * m) := by rw [Nat.mul_assoc]
    have hdiv : (x + 2 ^ 8 * y) / 2 ^ i = x / 2 ^ i + 2 * (m * y) := by
      calc (x + 2 ^ 8 * y) / 2 ^ i
          = (x + 2 ^ i * (2 * (m * y))) / 2 ^ i := by rw [hm', Nat.mul_assoc, Nat.mul_assoc]
        _ = x / 2 ^ i + 2 * (m * y) := Nat.add_mul_div_left x (2 * (m * y)) (Nat.two_pow_pos i)
    rw [hdiv, Nat.add_mul_mod_self_left]
  · simp only [hlt, ↓reduceIte]
    have hge : 8 ≤ i := by omega
    have hp : 2 ^ i = 2 ^ 8 * 2 ^ (i - 8) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have hdiv : (x + 2 ^ 8 * y) / 2 ^ i = y / 2 ^ (i - 8) := by
      rw [hp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left x y (by decide : 0 < 2 ^ 8),
          Nat.div_eq_of_lt hx', Nat.zero_add]
    simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv]

private theorem getLsbD_shift_u8_to_bv {w : Nat} (b : UInt8) (k i : Nat) (hk : k < 2 ^ w) (hi : i < w) :
    (BitVec.zeroExtend w b.toBitVec <<< BitVec.ofNat w k).getLsbD i =
      if k ≤ i ∧ i < k + 8 then b.toBitVec.getLsbD (i - k) else false := by
  have hkNat : (BitVec.ofNat w k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have hsh : (BitVec.zeroExtend w b.toBitVec <<< BitVec.ofNat w k).getLsbD i =
      (BitVec.zeroExtend w b.toBitVec <<< k).getLsbD i := by
    simp [BitVec.getLsbD_shiftLeft, hkNat]
  rw [hsh, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < k
  · simp [hi, hlt, show ¬(k ≤ i ∧ i < k + 8) by omega]
  · simp only [hi, decide_true, hlt, decide_false, Bool.not_false, Bool.and_true, Bool.true_and,
      BitVec.getLsbD_setWidth, show i - k < w by omega]
    by_cases h8 : i < k + 8
    · simp [show k ≤ i ∧ i < k + 8 by omega]
    · simp [show ¬(k ≤ i ∧ i < k + 8) by omega, BitVec.getLsbD_of_ge b.toBitVec (i - k) (by omega)]

private theorem readMemU32_eq_readU32 {memSql : Nat → UInt8} {memBv : Mem}
    (hmem : ∀ a : BitVec 64, memBv a = memSql a.toNat)
    (addr : BitVec 64) (hnw : addr.toNat + 4 ≤ 2 ^ 64) :
    (readMemU32 memSql addr.toNat).toBitVec = readU32 memBv addr := by
  have hb0 : memBv addr = memSql addr.toNat := hmem addr
  have hb1 : memBv (addr + 1#64) = memSql (addr.toNat + 1) := by
    rw [hmem, bv64_add_small_toNat (by omega)]
  have hb2 : memBv (addr + 2#64) = memSql (addr.toNat + 2) := by
    rw [hmem, bv64_add_small_toNat (by omega)]
  have hb3 : memBv (addr + 3#64) = memSql (addr.toNat + 3) := by
    rw [hmem, bv64_add_small_toNat (by omega)]
  unfold readMemU32 readU32
  rw [hb0, hb1, hb2, hb3]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h0 : (memSql addr.toNat).toNat < 256 := (memSql addr.toNat).toNat_lt
  have h1 : (memSql (addr.toNat + 1)).toNat < 256 := (memSql (addr.toNat + 1)).toNat_lt
  have h2 : (memSql (addr.toNat + 2)).toNat < 256 := (memSql (addr.toNat + 2)).toNat_lt
  have h3 : (memSql (addr.toNat + 3)).toNat < 256 := (memSql (addr.toNat + 3)).toNat_lt
  have hsum :
      (memSql addr.toNat).toNat + 256 * (memSql (addr.toNat + 1)).toNat +
      65536 * (memSql (addr.toNat + 2)).toNat + 16777216 * (memSql (addr.toNat + 3)).toNat < 2 ^ 32 := by omega
  have hlhs :
      (UInt32.ofNat ((memSql addr.toNat).toNat + 256 * (memSql (addr.toNat + 1)).toNat +
        65536 * (memSql (addr.toNat + 2)).toNat + 16777216 * (memSql (addr.toNat + 3)).toNat)).toBitVec.getLsbD i =
      ((memSql addr.toNat).toNat + 256 * ((memSql (addr.toNat + 1)).toNat +
        256 * ((memSql (addr.toNat + 2)).toNat + 256 * (memSql (addr.toNat + 3)).toNat))).testBit i := by
    change (((memSql addr.toNat).toNat + 256 * (memSql (addr.toNat + 1)).toNat +
      65536 * (memSql (addr.toNat + 2)).toNat + 16777216 * (memSql (addr.toNat + 3)).toNat) % 2 ^ 32).testBit i = _
    rw [Nat.mod_eq_of_lt hsum]
    congr 1; omega
  rw [hlhs]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [getLsbD_shift_u8_to_bv _ 8 i (by decide) hi,
      getLsbD_shift_u8_to_bv _ 16 i (by decide) hi,
      getLsbD_shift_u8_to_bv _ 24 i (by decide) hi]
  have hge8 : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toBitVec.getLsbD k = false :=
    fun b k hk => BitVec.getLsbD_of_ge b.toBitVec k hk
  have htb : ∀ (b : UInt8) (k : Nat), b.toNat.testBit k = b.toBitVec.getLsbD k := fun _ _ => rfl
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32)) with
    hc | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · rw [testBit_add_256 _ _ i h0]; simp [hc, htb, show ¬(8 ≤ i ∧ i < 16) by omega,
      show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega]
  · rw [testBit_add_256 _ _ i h0]; simp only [show ¬(i < 8) by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ _ h1]; simp [show i - 8 < 8 by omega, htb, hge8 _ i (by omega),
      show 8 ≤ i ∧ i < 16 by omega, show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega]
  · rw [testBit_add_256 _ _ i h0]; simp only [show ¬(i < 8) by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ _ h1]; simp only [show ¬(i - 8 < 8) by omega, ↓reduceIte, show i - 8 - 8 = i - 16 by omega]
    rw [testBit_add_256 _ _ _ h2]; simp [show i - 16 < 8 by omega, htb, hge8 _ i (by omega),
      show ¬(8 ≤ i ∧ i < 16) by omega, show 16 ≤ i ∧ i < 24 by omega, show ¬(24 ≤ i ∧ i < 32) by omega]
  · rw [testBit_add_256 _ _ i h0]; simp only [show ¬(i < 8) by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ _ h1]; simp only [show ¬(i - 8 < 8) by omega, ↓reduceIte, show i - 8 - 8 = i - 16 by omega]
    rw [testBit_add_256 _ _ _ h2]; simp only [show ¬(i - 16 < 8) by omega, ↓reduceIte, show i - 16 - 8 = i - 24 by omega]
    rw [htb]; simp [hge8 _ i (by omega), show ¬(8 ≤ i ∧ i < 16) by omega,
      show ¬(16 ≤ i ∧ i < 24) by omega, show 24 ≤ i ∧ i < 32 by omega]

private theorem readMemU64_eq_readU64 {memSql : Nat → UInt8} {memBv : Mem}
    (hmem : ∀ a : BitVec 64, memBv a = memSql a.toNat)
    (addr : BitVec 64) (hnw : addr.toNat + 8 ≤ 2 ^ 64) :
    (readMemU64 memSql addr.toNat).toBitVec = readU64 memBv addr := by
  have hbyte : ∀ k : Nat, k < 8 → memBv (addr + BitVec.ofNat 64 k) = memSql (addr.toNat + k) := by
    intro k hk; rw [hmem, bv64_add_small_toNat (by omega)]
  have hb0 : memBv addr = memSql addr.toNat := hmem addr
  unfold readMemU64 readU64
  rw [hb0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbLt : ∀ k : Nat, (memSql (addr.toNat + k)).toNat < 256 := fun k => (memSql _).toNat_lt
  have h0 := (memSql addr.toNat).toNat_lt
  have h1 := hbLt 1; have h2 := hbLt 2; have h3 := hbLt 3
  have h4 := hbLt 4; have h5 := hbLt 5; have h6 := hbLt 6; have h7 := hbLt 7
  have hsum :
      (memSql addr.toNat).toNat + 256 * (memSql (addr.toNat + 1)).toNat +
      65536 * (memSql (addr.toNat + 2)).toNat + 16777216 * (memSql (addr.toNat + 3)).toNat +
      4294967296 * (memSql (addr.toNat + 4)).toNat + 1099511627776 * (memSql (addr.toNat + 5)).toNat +
      281474976710656 * (memSql (addr.toNat + 6)).toNat +
      72057594037927936 * (memSql (addr.toNat + 7)).toNat < 2 ^ 64 := by omega
  have hlhs :
      (UInt64.ofNat (
        (memSql addr.toNat).toNat + 256 * (memSql (addr.toNat + 1)).toNat +
        65536 * (memSql (addr.toNat + 2)).toNat + 16777216 * (memSql (addr.toNat + 3)).toNat +
        4294967296 * (memSql (addr.toNat + 4)).toNat + 1099511627776 * (memSql (addr.toNat + 5)).toNat +
        281474976710656 * (memSql (addr.toNat + 6)).toNat +
        72057594037927936 * (memSql (addr.toNat + 7)).toNat)).toBitVec.getLsbD i =
      ((memSql addr.toNat).toNat + 256 * (
        (memSql (addr.toNat + 1)).toNat + 256 * (
          (memSql (addr.toNat + 2)).toNat + 256 * (
            (memSql (addr.toNat + 3)).toNat + 256 * (
              (memSql (addr.toNat + 4)).toNat + 256 * (
                (memSql (addr.toNat + 5)).toNat + 256 * (
                  (memSql (addr.toNat + 6)).toNat + 256 * (memSql (addr.toNat + 7)).toNat))))))).testBit i := by
    change (((memSql addr.toNat).toNat + 256 * (memSql (addr.toNat + 1)).toNat +
      65536 * (memSql (addr.toNat + 2)).toNat + 16777216 * (memSql (addr.toNat + 3)).toNat +
      4294967296 * (memSql (addr.toNat + 4)).toNat + 1099511627776 * (memSql (addr.toNat + 5)).toNat +
      281474976710656 * (memSql (addr.toNat + 6)).toNat +
      72057594037927936 * (memSql (addr.toNat + 7)).toNat) % 2 ^ 64).testBit i = _
    rw [Nat.mod_eq_of_lt hsum]
    congr 1; omega
  rw [hlhs]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [getLsbD_shift_u8_to_bv _ 8 i (by decide) hi,
      getLsbD_shift_u8_to_bv _ 16 i (by decide) hi,
      getLsbD_shift_u8_to_bv _ 24 i (by decide) hi,
      getLsbD_shift_u8_to_bv _ 32 i (by decide) hi,
      getLsbD_shift_u8_to_bv _ 40 i (by decide) hi,
      getLsbD_shift_u8_to_bv _ 48 i (by decide) hi,
      getLsbD_shift_u8_to_bv _ 56 i (by decide) hi]
  have hge8 : ∀ (b : UInt8) (k : Nat), 8 ≤ k → b.toBitVec.getLsbD k = false :=
    fun b k hk => BitVec.getLsbD_of_ge b.toBitVec k hk
  have htb : ∀ (b : UInt8) (k : Nat), b.toNat.testBit k = b.toBitVec.getLsbD k := fun _ _ => rfl
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
    (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64)) with
    hc | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · rw [testBit_add_256 _ _ i h0]; simp [hc, htb, show ¬(8 ≤ i ∧ i < 16) by omega,
      show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
      show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · rw [testBit_add_256 _ _ i h0]; simp only [show ¬(i < 8) by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ _ h1]; simp [show i - 8 < 8 by omega, htb, hge8 _ i (by omega),
      show 8 ≤ i ∧ i < 16 by omega, show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
      show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · rw [testBit_add_256 _ _ i h0]; simp only [show ¬(i < 8) by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ _ h1]; simp only [show ¬(i - 8 < 8) by omega, ↓reduceIte, show i - 8 - 8 = i - 16 by omega]
    rw [testBit_add_256 _ _ _ h2]; simp [show i - 16 < 8 by omega, htb, hge8 _ i (by omega),
      show ¬(8 ≤ i ∧ i < 16) by omega, show 16 ≤ i ∧ i < 24 by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
      show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · rw [testBit_add_256 _ _ i h0]; simp only [show ¬(i < 8) by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ _ h1]; simp only [show ¬(i - 8 < 8) by omega, ↓reduceIte, show i - 8 - 8 = i - 16 by omega]
    rw [testBit_add_256 _ _ _ h2]; simp only [show ¬(i - 16 < 8) by omega, ↓reduceIte, show i - 16 - 8 = i - 24 by omega]
    rw [testBit_add_256 _ _ _ h3]; simp [show i - 24 < 8 by omega, htb, hge8 _ i (by omega),
      show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega, show 24 ≤ i ∧ i < 32 by omega,
      show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · rw [testBit_add_256 _ _ i h0]; simp only [show ¬(i < 8) by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ _ h1]; simp only [show ¬(i - 8 < 8) by omega, ↓reduceIte, show i - 8 - 8 = i - 16 by omega]
    rw [testBit_add_256 _ _ _ h2]; simp only [show ¬(i - 16 < 8) by omega, ↓reduceIte, show i - 16 - 8 = i - 24 by omega]
    rw [testBit_add_256 _ _ _ h3]; simp only [show ¬(i - 24 < 8) by omega, ↓reduceIte, show i - 24 - 8 = i - 32 by omega]
    rw [testBit_add_256 _ _ _ h4]; simp [show i - 32 < 8 by omega, htb, hge8 _ i (by omega),
      show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
      show 32 ≤ i ∧ i < 40 by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · rw [testBit_add_256 _ _ i h0]; simp only [show ¬(i < 8) by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ _ h1]; simp only [show ¬(i - 8 < 8) by omega, ↓reduceIte, show i - 8 - 8 = i - 16 by omega]
    rw [testBit_add_256 _ _ _ h2]; simp only [show ¬(i - 16 < 8) by omega, ↓reduceIte, show i - 16 - 8 = i - 24 by omega]
    rw [testBit_add_256 _ _ _ h3]; simp only [show ¬(i - 24 < 8) by omega, ↓reduceIte, show i - 24 - 8 = i - 32 by omega]
    rw [testBit_add_256 _ _ _ h4]; simp only [show ¬(i - 32 < 8) by omega, ↓reduceIte, show i - 32 - 8 = i - 40 by omega]
    rw [testBit_add_256 _ _ _ h5]; simp [show i - 40 < 8 by omega, htb, hge8 _ i (by omega),
      show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
      show ¬(32 ≤ i ∧ i < 40) by omega, show 40 ≤ i ∧ i < 48 by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
  · rw [testBit_add_256 _ _ i h0]; simp only [show ¬(i < 8) by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ _ h1]; simp only [show ¬(i - 8 < 8) by omega, ↓reduceIte, show i - 8 - 8 = i - 16 by omega]
    rw [testBit_add_256 _ _ _ h2]; simp only [show ¬(i - 16 < 8) by omega, ↓reduceIte, show i - 16 - 8 = i - 24 by omega]
    rw [testBit_add_256 _ _ _ h3]; simp only [show ¬(i - 24 < 8) by omega, ↓reduceIte, show i - 24 - 8 = i - 32 by omega]
    rw [testBit_add_256 _ _ _ h4]; simp only [show ¬(i - 32 < 8) by omega, ↓reduceIte, show i - 32 - 8 = i - 40 by omega]
    rw [testBit_add_256 _ _ _ h5]; simp only [show ¬(i - 40 < 8) by omega, ↓reduceIte, show i - 40 - 8 = i - 48 by omega]
    rw [testBit_add_256 _ _ _ h6]; simp [show i - 48 < 8 by omega, htb, hge8 _ i (by omega),
      show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
      show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega, show 48 ≤ i ∧ i < 56 by omega,
      show ¬(56 ≤ i ∧ i < 64) by omega]
  · rw [testBit_add_256 _ _ i h0]; simp only [show ¬(i < 8) by omega, ↓reduceIte]
    rw [testBit_add_256 _ _ _ h1]; simp only [show ¬(i - 8 < 8) by omega, ↓reduceIte, show i - 8 - 8 = i - 16 by omega]
    rw [testBit_add_256 _ _ _ h2]; simp only [show ¬(i - 16 < 8) by omega, ↓reduceIte, show i - 16 - 8 = i - 24 by omega]
    rw [testBit_add_256 _ _ _ h3]; simp only [show ¬(i - 24 < 8) by omega, ↓reduceIte, show i - 24 - 8 = i - 32 by omega]
    rw [testBit_add_256 _ _ _ h4]; simp only [show ¬(i - 32 < 8) by omega, ↓reduceIte, show i - 32 - 8 = i - 40 by omega]
    rw [testBit_add_256 _ _ _ h5]; simp only [show ¬(i - 40 < 8) by omega, ↓reduceIte, show i - 40 - 8 = i - 48 by omega]
    rw [testBit_add_256 _ _ _ h6]; simp only [show ¬(i - 48 < 8) by omega, ↓reduceIte, show i - 48 - 8 = i - 56 by omega]
    rw [htb]; simp [hge8 _ i (by omega), show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
      show ¬(48 ≤ i ∧ i < 56) by omega, show 56 ≤ i ∧ i < 64 by omega]

private theorem uint8_ofBitVec_extract {w : Nat} (v : BitVec w) (k : Nat) :
    UInt8.ofBitVec (BitVec.extractLsb' (8 * k) 8 v) = UInt8.ofNat ((v.toNat / 2 ^ (8 * k)) % 256) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (BitVec.extractLsb' (8 * k) 8 v).toNat = ((v.toNat / 2 ^ (8 * k)) % 256) % 2 ^ 8
  rw [extractLsb'_toNat_eq]
  have hmod : ((v.toNat / 2 ^ (8 * k)) % 256) % 2 ^ 8 = (v.toNat / 2 ^ (8 * k)) % 2 ^ 8 := by
    have : (256 : Nat) = 2 ^ 8 := rfl
    rw [this, Nat.mod_mod]
  exact hmod.symm

private theorem bv64_beq_add_eq_nat {a addr : BitVec 64} {k : Nat} (hnw : addr.toNat + k < 2 ^ 64) :
    (a == addr + BitVec.ofNat 64 k) = (a.toNat == addr.toNat + k) := by
  by_cases h : a = addr + BitVec.ofNat 64 k
  · subst h
    rw [bv64_add_small_toNat hnw]; simp
  · rw [beq_false_of_ne h]
    have hne : a.toNat ≠ addr.toNat + k := by
      intro heq
      apply h
      apply BitVec.eq_of_toNat_eq
      rw [bv64_add_small_toNat hnw, heq]
    exact (beq_false_of_ne hne).symm

private theorem writeMemU32_eq_writeU32 {memSql : Nat → UInt8} {memBv : Mem}
    (hmem : ∀ a : BitVec 64, memBv a = memSql a.toNat)
    (addr : BitVec 64) (v : UInt32) (hnw : addr.toNat + 4 ≤ 2 ^ 64) :
    ∀ a : BitVec 64, writeU32 memBv addr v.toBitVec a = writeMemU32 memSql addr.toNat v a.toNat := by
  intro a
  unfold writeU32 writeMemU32 writeU8Bv NobleMemSem.writeU8
  have heq0 : (a == addr) = (a.toNat == addr.toNat) := by
    by_cases h : a = addr
    · subst h; simp
    · rw [beq_false_of_ne h, beq_false_of_ne (fun hn => h (BitVec.eq_of_toNat_eq hn))]
  have heq1 := bv64_beq_add_eq_nat (a := a) (addr := addr) (k := 1) (by omega)
  have heq2 := bv64_beq_add_eq_nat (a := a) (addr := addr) (k := 2) (by omega)
  have heq3 := bv64_beq_add_eq_nat (a := a) (addr := addr) (k := 3) (by omega)
  rw [heq0, heq1, heq2, heq3]
  have hu0 : UInt8.ofBitVec (BitVec.extractLsb' 0 8 v.toBitVec) = UInt8.ofNat (v.toNat % 256) := by
    have h := uint8_ofBitVec_extract v.toBitVec 0; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h; exact h
  have hu1 : UInt8.ofBitVec (BitVec.extractLsb' 8 8 v.toBitVec) = UInt8.ofNat ((v.toNat / 256) % 256) :=
    uint8_ofBitVec_extract v.toBitVec 1
  have hu2 : UInt8.ofBitVec (BitVec.extractLsb' 16 8 v.toBitVec) = UInt8.ofNat ((v.toNat / 65536) % 256) :=
    uint8_ofBitVec_extract v.toBitVec 2
  have hu3 : UInt8.ofBitVec (BitVec.extractLsb' 24 8 v.toBitVec) = UInt8.ofNat ((v.toNat / 16777216) % 256) :=
    uint8_ofBitVec_extract v.toBitVec 3
  rw [hu0, hu1, hu2, hu3]
  by_cases c3 : a.toNat = addr.toNat + 3
  · rw [c3]; simp [show addr.toNat + 3 ≠ addr.toNat by omega,
                   show addr.toNat + 3 ≠ addr.toNat + 1 by omega,
                   show addr.toNat + 3 ≠ addr.toNat + 2 by omega]
  · by_cases c2 : a.toNat = addr.toNat + 2
    · rw [c2]; simp [show addr.toNat + 2 ≠ addr.toNat by omega,
                     show addr.toNat + 2 ≠ addr.toNat + 1 by omega]
    · by_cases c1 : a.toNat = addr.toNat + 1
      · rw [c1]; simp [show addr.toNat + 1 ≠ addr.toNat by omega]
      · by_cases c0 : a.toNat = addr.toNat
        · rw [c0]; simp
        · simp [beq_false_of_ne c0, beq_false_of_ne c1, beq_false_of_ne c2, beq_false_of_ne c3, hmem a]

private theorem writeMemU64_eq_writeU64 {memSql : Nat → UInt8} {memBv : Mem}
    (hmem : ∀ a : BitVec 64, memBv a = memSql a.toNat)
    (addr : BitVec 64) (v : UInt64) (hnw : addr.toNat + 8 ≤ 2 ^ 64) :
    ∀ a : BitVec 64, writeU64 memBv addr v.toBitVec a = writeMemU64 memSql addr.toNat v a.toNat := by
  intro a
  unfold writeU64 writeMemU64 writeU8Bv NobleMemSem.writeU8
  have heq0 : (a == addr) = (a.toNat == addr.toNat) := by
    by_cases h : a = addr
    · subst h; simp
    · rw [beq_false_of_ne h, beq_false_of_ne (fun hn => h (BitVec.eq_of_toNat_eq hn))]
  have heq1 := bv64_beq_add_eq_nat (a := a) (addr := addr) (k := 1) (by omega)
  have heq2 := bv64_beq_add_eq_nat (a := a) (addr := addr) (k := 2) (by omega)
  have heq3 := bv64_beq_add_eq_nat (a := a) (addr := addr) (k := 3) (by omega)
  have heq4 := bv64_beq_add_eq_nat (a := a) (addr := addr) (k := 4) (by omega)
  have heq5 := bv64_beq_add_eq_nat (a := a) (addr := addr) (k := 5) (by omega)
  have heq6 := bv64_beq_add_eq_nat (a := a) (addr := addr) (k := 6) (by omega)
  have heq7 := bv64_beq_add_eq_nat (a := a) (addr := addr) (k := 7) (by omega)
  rw [heq0, heq1, heq2, heq3, heq4, heq5, heq6, heq7]
  have hu0 : UInt8.ofBitVec (BitVec.extractLsb' 0 8 v.toBitVec) = UInt8.ofNat (v.toNat % 256) := by
    have h := uint8_ofBitVec_extract v.toBitVec 0; rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h; exact h
  have hu1 : UInt8.ofBitVec (BitVec.extractLsb' 8 8 v.toBitVec) = UInt8.ofNat ((v.toNat / 256) % 256) :=
    uint8_ofBitVec_extract v.toBitVec 1
  have hu2 : UInt8.ofBitVec (BitVec.extractLsb' 16 8 v.toBitVec) = UInt8.ofNat ((v.toNat / 65536) % 256) :=
    uint8_ofBitVec_extract v.toBitVec 2
  have hu3 : UInt8.ofBitVec (BitVec.extractLsb' 24 8 v.toBitVec) = UInt8.ofNat ((v.toNat / 16777216) % 256) :=
    uint8_ofBitVec_extract v.toBitVec 3
  have hu4 : UInt8.ofBitVec (BitVec.extractLsb' 32 8 v.toBitVec) = UInt8.ofNat ((v.toNat / 4294967296) % 256) :=
    uint8_ofBitVec_extract v.toBitVec 4
  have hu5 : UInt8.ofBitVec (BitVec.extractLsb' 40 8 v.toBitVec) = UInt8.ofNat ((v.toNat / 1099511627776) % 256) :=
    uint8_ofBitVec_extract v.toBitVec 5
  have hu6 : UInt8.ofBitVec (BitVec.extractLsb' 48 8 v.toBitVec) = UInt8.ofNat ((v.toNat / 281474976710656) % 256) :=
    uint8_ofBitVec_extract v.toBitVec 6
  have hu7 : UInt8.ofBitVec (BitVec.extractLsb' 56 8 v.toBitVec) = UInt8.ofNat ((v.toNat / 72057594037927936) % 256) :=
    uint8_ofBitVec_extract v.toBitVec 7
  rw [hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7]
  by_cases c7 : a.toNat = addr.toNat + 7
  · rw [c7]; simp [show addr.toNat + 7 ≠ addr.toNat by omega,
                   show addr.toNat + 7 ≠ addr.toNat + 1 by omega,
                   show addr.toNat + 7 ≠ addr.toNat + 2 by omega,
                   show addr.toNat + 7 ≠ addr.toNat + 3 by omega,
                   show addr.toNat + 7 ≠ addr.toNat + 4 by omega,
                   show addr.toNat + 7 ≠ addr.toNat + 5 by omega,
                   show addr.toNat + 7 ≠ addr.toNat + 6 by omega]
  · by_cases c6 : a.toNat = addr.toNat + 6
    · rw [c6]; simp [show addr.toNat + 6 ≠ addr.toNat by omega,
                     show addr.toNat + 6 ≠ addr.toNat + 1 by omega,
                     show addr.toNat + 6 ≠ addr.toNat + 2 by omega,
                     show addr.toNat + 6 ≠ addr.toNat + 3 by omega,
                     show addr.toNat + 6 ≠ addr.toNat + 4 by omega,
                     show addr.toNat + 6 ≠ addr.toNat + 5 by omega]
    · by_cases c5 : a.toNat = addr.toNat + 5
      · rw [c5]; simp [show addr.toNat + 5 ≠ addr.toNat by omega,
                       show addr.toNat + 5 ≠ addr.toNat + 1 by omega,
                       show addr.toNat + 5 ≠ addr.toNat + 2 by omega,
                       show addr.toNat + 5 ≠ addr.toNat + 3 by omega,
                       show addr.toNat + 5 ≠ addr.toNat + 4 by omega]
      · by_cases c4 : a.toNat = addr.toNat + 4
        · rw [c4]; simp [show addr.toNat + 4 ≠ addr.toNat by omega,
                         show addr.toNat + 4 ≠ addr.toNat + 1 by omega,
                         show addr.toNat + 4 ≠ addr.toNat + 2 by omega,
                         show addr.toNat + 4 ≠ addr.toNat + 3 by omega]
        · by_cases c3 : a.toNat = addr.toNat + 3
          · rw [c3]; simp [show addr.toNat + 3 ≠ addr.toNat by omega,
                           show addr.toNat + 3 ≠ addr.toNat + 1 by omega,
                           show addr.toNat + 3 ≠ addr.toNat + 2 by omega]
          · by_cases c2 : a.toNat = addr.toNat + 2
            · rw [c2]; simp [show addr.toNat + 2 ≠ addr.toNat by omega,
                             show addr.toNat + 2 ≠ addr.toNat + 1 by omega]
            · by_cases c1 : a.toNat = addr.toNat + 1
              · rw [c1]; simp [show addr.toNat + 1 ≠ addr.toNat by omega]
              · by_cases c0 : a.toNat = addr.toNat
                · rw [c0]; simp
                · simp [beq_false_of_ne c0, beq_false_of_ne c1, beq_false_of_ne c2, beq_false_of_ne c3,
                        beq_false_of_ne c4, beq_false_of_ne c5, beq_false_of_ne c6, beq_false_of_ne c7, hmem a]

private theorem add_disp_opt_eq (v : BitVec 64) (disp : Int) :
    (match sqlDispToOptBv disp with | none => v | some d => v + d) = v + BitVec.ofInt 64 disp := by
  unfold sqlDispToOptBv
  by_cases h : disp = 0
  · subst h; simp
  · simp [beq_false_of_ne h]

private theorem bv64_shl3_eq_mul8 (x : BitVec 64) : x <<< 3#64 = x * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]

private theorem bv64_ushiftRight_uint64 (x : UInt64) (k : Nat) :
    (x >>> UInt64.ofNat (k % 64)).toBitVec = x.toBitVec >>> BitVec.ofNat 64 (k % 64) := by
  have hlt : k % 64 < 64 := Nat.mod_lt k (by decide)
  have h1 : (UInt64.ofNat (k % 64)).toBitVec.toNat = k % 64 := by
    change (k % 64) % 2 ^ 64 = k % 64
    exact Nat.mod_eq_of_lt (by omega)
  have hm : (UInt64.ofNat (k % 64)).toBitVec % 64#64 = BitVec.ofNat 64 (k % 64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_umod, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k % 64 < 2 ^ 64)]
    exact Nat.mod_eq_of_lt hlt
  have hshr : (x >>> UInt64.ofNat (k % 64)).toBitVec = x.toBitVec >>> ((UInt64.ofNat (k % 64)).toBitVec % 64#64) := by
    cases x; rfl
  rw [hshr, hm]

private theorem bv64_shiftLeft_uint64 (x : UInt64) (k : Nat) :
    (x <<< UInt64.ofNat (k % 64)).toBitVec = x.toBitVec <<< BitVec.ofNat 64 (k % 64) := by
  have hlt : k % 64 < 64 := Nat.mod_lt k (by decide)
  have h1 : (UInt64.ofNat (k % 64)).toBitVec.toNat = k % 64 := by
    change (k % 64) % 2 ^ 64 = k % 64
    exact Nat.mod_eq_of_lt (by omega)
  have hm : (UInt64.ofNat (k % 64)).toBitVec % 64#64 = BitVec.ofNat 64 (k % 64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_umod, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k % 64 < 2 ^ 64)]
    exact Nat.mod_eq_of_lt hlt
  have hshl : (x <<< UInt64.ofNat (k % 64)).toBitVec = x.toBitVec <<< ((UInt64.ofNat (k % 64)).toBitVec % 64#64) := by
    cases x; rfl
  rw [hshl, hm]

private theorem regEqb_eq_iff (r1 r2 : Reg) : regEqb r1 r2 = true ↔ r1 = r2 := by
  cases r1 <;> cases r2 <;> decide

private theorem sub64_self_flags (x : BitVec 64) :
    subFlags x x = { zf := some true, sf := some false, of := some false, cf := some false } := by
  unfold subFlags
  have h0 : x - x = 0#64 := BitVec.sub_self x
  have hult : BitVec.ult x x = false := by
    simp [BitVec.ult]
  simp [h0, hult]

/-! ============================================================================
    SECTION 3: Direct Single-Step Simulation (`execSqlOp` → `X86_64MemSem.execMemInstr`)
    ============================================================================ -/

private def isControlOp : SqlX86Op → Bool
  | .jccRel32 _ _ => true
  | .jmpRel32 _   => true
  | .ret          => true
  | _             => false

/-- **Direct Single-Step Instruction Simulation Theorem (`execSqlOp_simulates_execMemInstr`)**:
    For EVERY non-control-flow instruction `op` in the 30-opcode `SqlX86Op` subset, `execSqlOp`
    simulates `X86_64MemSem.execMemInstr` bit-for-bit across all 16 GPRs, memory, and flags! -/
theorem execSqlOp_simulates_execMemInstr
    {cfOfDirty : Bool} {stSql stSql' : X86SqlState} {stMem : MemState}
    {op : SqlX86Op} {len : Nat} {memIns : X86MemInstr}
    (hrel : SqlMemStateRel cfOfDirty stSql stMem)
    (hNonCtrl : isControlOp op = false)
    (hNoRsp : opWritesRsp op = false)
    (hShOk : opShiftCountOk op = true)
    (hCfSafe : cfOfDirty = true → opReadsCfOrOf op = false)
    (hMemAuth : sqlOpMemAuthorized stMem.readable stMem.writable stSql op)
    (hTr : sqlOpToMemInstr (stSql.rip + len) op = some memIns)
    (hStepSql : execSqlOp stSql op len = some stSql') :
    ∃ stMem', execMemInstr stMem memIns = some stMem' ∧
      SqlMemStateRel (nextCfDirty op cfOfDirty) stSql' stMem' ∧
      stSql'.rip = stSql.rip + len ∧
      stMem'.readable = stMem.readable ∧ stMem'.writable = stMem.writable := by
  cases op with
  | xor32RR dst src =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      cases hEq : regEqb (sqlGprToMemReg dst) (sqlGprToMemReg src) with
      | true =>
          have hdstsrc : dst = src := sqlGpr_inj ((regEqb_eq_iff _ _).mp hEq)
          subst hdstsrc
          have hres0 : ((stSql.regs.get dst).toUInt32 ^^^ (stSql.regs.get dst).toUInt32) = 0 := by
            apply UInt32.eq_of_toBitVec_eq; simp
          have hstep : execMemInstr stMem (.aluRR .w32 .xor (sqlGprToMemReg dst) (sqlGprToMemReg dst)) =
              some { setReg64 stMem (sqlGprToMemReg dst) 0#64 with
                     flags := { zf := some true, sf := some false, of := some false, cf := some false } } := by
            unfold execMemInstr; dsimp only; rw [hEq]
          refine ⟨_, hstep, ?_, rfl, (hmeta 0#64).2.2.2.2.2.2.1, (hmeta 0#64).2.2.2.2.2.2.2⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta 0#64).2.2.1.trans hrel.rspDirty_ok,
            (hmeta 0#64).2.2.2.1.trans hrel.stack_empty,
            (hmeta 0#64).2.2.2.2.1.trans hrel.stackAlloc_0,
            (hmeta 0#64).2.2.2.2.2.1.trans hrel.fault_ok⟩
          · intro q
            have hq := setReg64_regs_rel hrel.regs_eq dst 0 q
            rw [hres0]
            have hq' : getReg64 { setReg64 stMem (sqlGprToMemReg dst) 0#64 with
                flags := { zf := some true, sf := some false, of := some false, cf := some false } } (sqlGprToMemReg q) =
                getReg64 (setReg64 stMem (sqlGprToMemReg dst) 0#64) (sqlGprToMemReg q) := by cases q <;> rfl
            exact hq'.trans hq
          · simp [hres0, logicFlags32]
          · simp [hres0, logicFlags32]
          · intro _; simp [hres0, sqlFlagsToMemFlags, logicFlags32]
          · intro a; rw [(hmeta 0#64).2.1]; exact hrel.mem_eq a
      | false =>
          let res32 := (stSql.regs.get dst).toUInt32 ^^^ (stSql.regs.get src).toUInt32
          have hbv : getReg32 stMem (sqlGprToMemReg dst) ^^^ getReg32 stMem (sqlGprToMemReg src) = res32.toBitVec := by
            simp only [getReg32, hrel.regs_eq, ← uint64_toUInt32_toBitVec]; rfl
          have hfl := sql_logicFlags32_eq_x86MemSem res32
          have hstep : execMemInstr stMem (.aluRR .w32 .xor (sqlGprToMemReg dst) (sqlGprToMemReg src)) =
              some { setReg32 stMem (sqlGprToMemReg dst) (getReg32 stMem (sqlGprToMemReg dst) ^^^ getReg32 stMem (sqlGprToMemReg src)) with
                     flags := logicFlags (getReg32 stMem (sqlGprToMemReg dst) ^^^ getReg32 stMem (sqlGprToMemReg src)) } := by
            unfold execMemInstr; dsimp only; rw [hEq]; rfl
          refine ⟨_, hstep, ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
            (hmeta _).2.2.2.1.trans hrel.stack_empty,
            (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
            (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
          · intro q
            have hq := setReg64_regs_rel hrel.regs_eq dst res32.toUInt64 q
            have hq' : getReg64 { setReg32 stMem (sqlGprToMemReg dst) (getReg32 stMem (sqlGprToMemReg dst) ^^^ getReg32 stMem (sqlGprToMemReg src)) with
                flags := logicFlags (getReg32 stMem (sqlGprToMemReg dst) ^^^ getReg32 stMem (sqlGprToMemReg src)) } (sqlGprToMemReg q) =
                getReg64 (setReg64 stMem (sqlGprToMemReg dst) res32.toUInt64.toBitVec) (sqlGprToMemReg q) := by
              rw [setReg32, hbv, ← uint32_toUInt64_toBitVec]; cases q <;> rfl
            exact hq'.trans hq
          · rw [hbv, ← hfl]; rfl
          · rw [hbv, ← hfl]; rfl
          · intro _; rw [hbv, ← hfl]
          · intro a; dsimp only; unfold setReg32; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | mov32RR dst src =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      have hbv : BitVec.zeroExtend 64 (getReg32 stMem (sqlGprToMemReg src)) =
          ((stSql.regs.get src).toUInt32.toUInt64).toBitVec := by
        simp only [getReg32, hrel.regs_eq, ← uint64_toUInt32_toBitVec, uint32_toUInt64_toBitVec]
      refine ⟨_, rfl, ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
      · intro q
        have hq := setReg64_regs_rel hrel.regs_eq dst (stSql.regs.get src).toUInt32.toUInt64 q
        simpa only [setReg32, hbv] using hq
      · unfold setReg32; rw [(hmeta _).1]; exact hrel.zf_eq
      · unfold setReg32; rw [(hmeta _).1]; exact hrel.sf_eq
      · intro h0; unfold setReg32; rw [(hmeta _).1]; exact hrel.cfOf_clean h0
      · intro a; unfold setReg32; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | mov64RR dst src =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      refine ⟨_, rfl, ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
      · intro q
        have hq := setReg64_regs_rel hrel.regs_eq dst (stSql.regs.get src) q
        simpa only [hrel.regs_eq] using hq
      · rw [(hmeta _).1]; exact hrel.zf_eq
      · rw [(hmeta _).1]; exact hrel.sf_eq
      · intro h0; rw [(hmeta _).1]; exact hrel.cfOf_clean h0
      · intro a; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | mov32Imm dst imm =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      have hbv : BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 imm.toNat)) =
          imm.toUInt64.toBitVec := by
        rw [uint32_toUInt64_toBitVec]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [extractLsb'_toNat_eq, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
        have hlt : imm.toNat < 2 ^ 32 := imm.toBitVec.isLt
        rw [Nat.mod_eq_of_lt (by omega : imm.toNat < 2 ^ 64), Nat.mod_eq_of_lt hlt]
        rfl
      refine ⟨_, rfl, ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
      · intro q
        have hq := setReg64_regs_rel hrel.regs_eq dst imm.toUInt64 q
        simpa only [setReg32, hbv] using hq
      · unfold setReg32; rw [(hmeta _).1]; exact hrel.zf_eq
      · unfold setReg32; rw [(hmeta _).1]; exact hrel.sf_eq
      · intro h0; unfold setReg32; rw [(hmeta _).1]; exact hrel.cfOf_clean h0
      · intro a; unfold setReg32; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | test64RR lhs rhs =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hfl := sql_logicFlags64_eq_x86MemSem (stSql.regs.get lhs &&& stSql.regs.get rhs)
      have hand : getReg64 stMem (sqlGprToMemReg lhs) &&& getReg64 stMem (sqlGprToMemReg rhs) =
          (stSql.regs.get lhs &&& stSql.regs.get rhs).toBitVec := by
        rw [hrel.regs_eq, hrel.regs_eq]; rfl
      refine ⟨{ stMem with flags := logicFlags (getReg64 stMem (sqlGprToMemReg lhs) &&& getReg64 stMem (sqlGprToMemReg rhs)) },
        rfl, ?_, rfl, rfl, rfl⟩
      refine ⟨fun q => by have h := hrel.regs_eq q; cases q <;> exact h, ?_, ?_, ?_, hrel.mem_eq,
        hrel.rspDirty_ok, hrel.stack_empty, hrel.stackAlloc_0, hrel.fault_ok⟩
      · rw [hand, ← hfl]; rfl
      · rw [hand, ← hfl]; rfl
      · intro _; rw [hand, ← hfl]
  | test32Imm32 lhs imm =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hfl := sql_logicFlags32_eq_x86MemSem ((stSql.regs.get lhs).toUInt32 &&& imm)
      have himm : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 imm.toNat) = imm.toBitVec := by
        apply BitVec.eq_of_toNat_eq
        rw [extractLsb'_toNat_eq, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
        have hlt : imm.toNat < 2 ^ 32 := imm.toBitVec.isLt
        rw [Nat.mod_eq_of_lt (by omega : imm.toNat < 2 ^ 64), Nat.mod_eq_of_lt hlt]
        rfl
      have hand : getReg32 stMem (sqlGprToMemReg lhs) &&& BitVec.extractLsb' 0 32 (BitVec.ofNat 64 imm.toNat) =
          ((stSql.regs.get lhs).toUInt32 &&& imm).toBitVec := by
        rw [getReg32, hrel.regs_eq, ← uint64_toUInt32_toBitVec, himm]; rfl
      refine ⟨{ stMem with flags := logicFlags (getReg32 stMem (sqlGprToMemReg lhs) &&& BitVec.extractLsb' 0 32 (BitVec.ofNat 64 imm.toNat)) },
        rfl, ?_, rfl, rfl, rfl⟩
      refine ⟨fun q => by have h := hrel.regs_eq q; cases q <;> exact h, ?_, ?_, ?_, hrel.mem_eq,
        hrel.rspDirty_ok, hrel.stack_empty, hrel.stackAlloc_0, hrel.fault_ok⟩
      · rw [hand, ← hfl]; rfl
      · rw [hand, ← hfl]; rfl
      · intro _; rw [hand, ← hfl]
  | cmp64RR lhs rhs =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hfl := sql_cmpFlags64_eq_x86MemSem (stSql.regs.get lhs) (stSql.regs.get rhs)
      refine ⟨{ stMem with flags := subFlags (getReg64 stMem (sqlGprToMemReg lhs)) (getReg64 stMem (sqlGprToMemReg rhs)) },
        rfl, ?_, rfl, rfl, rfl⟩
      refine ⟨fun q => by have h := hrel.regs_eq q; cases q <;> exact h, ?_, ?_, ?_, hrel.mem_eq,
        hrel.rspDirty_ok, hrel.stack_empty, hrel.stackAlloc_0, hrel.fault_ok⟩
      · rw [hrel.regs_eq, hrel.regs_eq, ← hfl]; rfl
      · rw [hrel.regs_eq, hrel.regs_eq, ← hfl]; rfl
      · intro _; rw [hrel.regs_eq, hrel.regs_eq, ← hfl]
  | cmp64Imm8 lhs imm =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hfl := sql_cmpFlags64_eq_x86MemSem (stSql.regs.get lhs) (imm64OfInt imm)
      rw [imm64OfInt_toBitVec] at hfl
      refine ⟨{ stMem with flags := subFlags (getReg64 stMem (sqlGprToMemReg lhs)) (BitVec.ofInt 64 imm) },
        rfl, ?_, rfl, rfl, rfl⟩
      refine ⟨fun q => by have h := hrel.regs_eq q; cases q <;> exact h, ?_, ?_, ?_, hrel.mem_eq,
        hrel.rspDirty_ok, hrel.stack_empty, hrel.stackAlloc_0, hrel.fault_ok⟩
      · rw [hrel.regs_eq, ← hfl]; rfl
      · rw [hrel.regs_eq, ← hfl]; rfl
      · intro _; rw [hrel.regs_eq, ← hfl]
  | add64RR dst src =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      have hfl := sql_addFlags64_eq_x86MemSem (stSql.regs.get dst) (stSql.regs.get src)
      refine ⟨_, rfl, ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
      · intro q
        have hq := setReg64_regs_rel hrel.regs_eq dst (stSql.regs.get dst + stSql.regs.get src) q
        have hadd : getReg64 stMem (sqlGprToMemReg dst) + getReg64 stMem (sqlGprToMemReg src) =
            (stSql.regs.get dst + stSql.regs.get src).toBitVec := by
          rw [hrel.regs_eq, hrel.regs_eq]; rfl
        have hq' : getReg64 { setReg64 stMem (sqlGprToMemReg dst) (getReg64 stMem (sqlGprToMemReg dst) + getReg64 stMem (sqlGprToMemReg src)) with
            flags := addFlags (getReg64 stMem (sqlGprToMemReg dst)) (getReg64 stMem (sqlGprToMemReg src)) } (sqlGprToMemReg q) =
            getReg64 (setReg64 stMem (sqlGprToMemReg dst) (stSql.regs.get dst + stSql.regs.get src).toBitVec) (sqlGprToMemReg q) := by
          rw [hadd]; cases q <;> rfl
        exact hq'.trans hq
      · simp only [aluEval, hrel.regs_eq, ← hfl]; rfl
      · simp only [aluEval, hrel.regs_eq, ← hfl]; rfl
      · intro _; simp only [aluEval, hrel.regs_eq, ← hfl]
      · intro a; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | add32RR dst src =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      let a := (stSql.regs.get dst).toUInt32
      let b := (stSql.regs.get src).toUInt32
      have hfl := sql_addFlags32_eq_x86MemSem a b
      have ha : getReg32 stMem (sqlGprToMemReg dst) = a.toBitVec := by
        rw [getReg32, hrel.regs_eq, ← uint64_toUInt32_toBitVec]
      have hb : getReg32 stMem (sqlGprToMemReg src) = b.toBitVec := by
        rw [getReg32, hrel.regs_eq, ← uint64_toUInt32_toBitVec]
      refine ⟨_, rfl, ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
      · intro q
        have hq := setReg64_regs_rel hrel.regs_eq dst (a + b).toUInt64 q
        have hq' : getReg64 { setReg32 stMem (sqlGprToMemReg dst) (getReg32 stMem (sqlGprToMemReg dst) + getReg32 stMem (sqlGprToMemReg src)) with
            flags := addFlags (getReg32 stMem (sqlGprToMemReg dst)) (getReg32 stMem (sqlGprToMemReg src)) } (sqlGprToMemReg q) =
            getReg64 (setReg64 stMem (sqlGprToMemReg dst) (a + b).toUInt64.toBitVec) (sqlGprToMemReg q) := by
          rw [setReg32, ha, hb, ← uint32_add_toBitVec, ← uint32_toUInt64_toBitVec]; cases q <;> rfl
        exact hq'.trans hq
      · simp only [aluEval, ha, hb, ← hfl]; rfl
      · simp only [aluEval, ha, hb, ← hfl]; rfl
      · intro _; simp only [aluEval, ha, hb, ← hfl]; rfl
      · intro addr; dsimp only; unfold setReg32; rw [(hmeta _).2.1]; exact hrel.mem_eq addr
  | add64Imm8 dst imm =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      have hfl := sql_addFlags64_eq_x86MemSem (stSql.regs.get dst) (imm64OfInt imm)
      rw [imm64OfInt_toBitVec] at hfl
      have hmemStep : execMemInstr stMem (.aluRI .w64 .add (sqlGprToMemReg dst) (BitVec.ofInt 64 imm)) =
          some { setReg64 stMem (sqlGprToMemReg dst) (getReg64 stMem (sqlGprToMemReg dst) + BitVec.ofInt 64 imm) with
                 flags := addFlags (getReg64 stMem (sqlGprToMemReg dst)) (BitVec.ofInt 64 imm) } := by
        cases dst <;> first | exact absurd rfl hdNe | rfl
      refine ⟨_, hmemStep, ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
      · intro q
        have hq := setReg64_regs_rel hrel.regs_eq dst (stSql.regs.get dst + imm64OfInt imm) q
        have hadd : getReg64 stMem (sqlGprToMemReg dst) + BitVec.ofInt 64 imm =
            (stSql.regs.get dst + imm64OfInt imm).toBitVec := by
          rw [hrel.regs_eq, ← imm64OfInt_toBitVec]; rfl
        have hq' : getReg64 { setReg64 stMem (sqlGprToMemReg dst) (getReg64 stMem (sqlGprToMemReg dst) + BitVec.ofInt 64 imm) with
            flags := addFlags (getReg64 stMem (sqlGprToMemReg dst)) (BitVec.ofInt 64 imm) } (sqlGprToMemReg q) =
            getReg64 (setReg64 stMem (sqlGprToMemReg dst) (stSql.regs.get dst + imm64OfInt imm).toBitVec) (sqlGprToMemReg q) := by
          rw [hadd]; cases q <;> rfl
        exact hq'.trans hq
      · simp only [hrel.regs_eq, ← hfl]; rfl
      · simp only [hrel.regs_eq, ← hfl]; rfl
      · intro _; simp only [hrel.regs_eq, ← hfl]
      · intro a; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | sub64RR dst src =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      have hfl := sql_cmpFlags64_eq_x86MemSem (stSql.regs.get dst) (stSql.regs.get src)
      cases hEq : regEqb (sqlGprToMemReg dst) (sqlGprToMemReg src) with
      | true =>
          have hdstsrc : dst = src := sqlGpr_inj ((regEqb_eq_iff _ _).mp hEq)
          subst hdstsrc
          have hsub0 : stSql.regs.get dst - stSql.regs.get dst = 0 := by
            apply UInt64.eq_of_toBitVec_eq; simp
          have hflSelf := sub64_self_flags (stSql.regs.get dst).toBitVec
          have hstep : execMemInstr stMem (.aluRR .w64 .sub (sqlGprToMemReg dst) (sqlGprToMemReg dst)) =
              some { setReg64 stMem (sqlGprToMemReg dst) 0#64 with
                     flags := { zf := some true, sf := some false, of := some false, cf := some false } } := by
            unfold execMemInstr; dsimp only; rw [hEq]
          refine ⟨_, hstep, ?_, rfl, (hmeta 0#64).2.2.2.2.2.2.1, (hmeta 0#64).2.2.2.2.2.2.2⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta 0#64).2.2.1.trans hrel.rspDirty_ok,
            (hmeta 0#64).2.2.2.1.trans hrel.stack_empty,
            (hmeta 0#64).2.2.2.2.1.trans hrel.stackAlloc_0,
            (hmeta 0#64).2.2.2.2.2.1.trans hrel.fault_ok⟩
          · intro q
            have hq := setReg64_regs_rel hrel.regs_eq dst 0 q
            rw [hsub0]
            have hq' : getReg64 { setReg64 stMem (sqlGprToMemReg dst) 0#64 with
                flags := { zf := some true, sf := some false, of := some false, cf := some false } } (sqlGprToMemReg q) =
                getReg64 (setReg64 stMem (sqlGprToMemReg dst) 0#64) (sqlGprToMemReg q) := by cases q <;> rfl
            exact hq'.trans hq
          · rw [← hflSelf, ← hfl]; rfl
          · rw [← hflSelf, ← hfl]; rfl
          · intro _; rw [← hflSelf, ← hfl]
          · intro a; rw [(hmeta 0#64).2.1]; exact hrel.mem_eq a
      | false =>
          have hstep : execMemInstr stMem (.aluRR .w64 .sub (sqlGprToMemReg dst) (sqlGprToMemReg src)) =
              some { setReg64 stMem (sqlGprToMemReg dst) (getReg64 stMem (sqlGprToMemReg dst) - getReg64 stMem (sqlGprToMemReg src)) with
                     flags := subFlags (getReg64 stMem (sqlGprToMemReg dst)) (getReg64 stMem (sqlGprToMemReg src)) } := by
            unfold execMemInstr; dsimp only; rw [hEq]; rfl
          refine ⟨_, hstep, ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
            (hmeta _).2.2.2.1.trans hrel.stack_empty,
            (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
            (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
          · intro q
            have hq := setReg64_regs_rel hrel.regs_eq dst (stSql.regs.get dst - stSql.regs.get src) q
            have hsub : getReg64 stMem (sqlGprToMemReg dst) - getReg64 stMem (sqlGprToMemReg src) =
                (stSql.regs.get dst - stSql.regs.get src).toBitVec := by
              rw [hrel.regs_eq, hrel.regs_eq]; rfl
            have hq' : getReg64 { setReg64 stMem (sqlGprToMemReg dst) (getReg64 stMem (sqlGprToMemReg dst) - getReg64 stMem (sqlGprToMemReg src)) with
                flags := subFlags (getReg64 stMem (sqlGprToMemReg dst)) (getReg64 stMem (sqlGprToMemReg src)) } (sqlGprToMemReg q) =
                getReg64 (setReg64 stMem (sqlGprToMemReg dst) (stSql.regs.get dst - stSql.regs.get src).toBitVec) (sqlGprToMemReg q) := by
              rw [hsub]; cases q <;> rfl
            exact hq'.trans hq
          · simp only [aluEval, hrel.regs_eq, ← hfl]; rfl
          · simp only [aluEval, hrel.regs_eq, ← hfl]; rfl
          · intro _; simp only [aluEval, hrel.regs_eq, ← hfl]
          · intro a; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | sub64Imm8 dst imm =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      have hfl := sql_cmpFlags64_eq_x86MemSem (stSql.regs.get dst) (imm64OfInt imm)
      rw [imm64OfInt_toBitVec] at hfl
      have hmemStep : execMemInstr stMem (.aluRI .w64 .sub (sqlGprToMemReg dst) (BitVec.ofInt 64 imm)) =
          some { setReg64 stMem (sqlGprToMemReg dst) (getReg64 stMem (sqlGprToMemReg dst) - BitVec.ofInt 64 imm) with
                 flags := subFlags (getReg64 stMem (sqlGprToMemReg dst)) (BitVec.ofInt 64 imm) } := by
        cases dst <;> first | exact absurd rfl hdNe | rfl
      refine ⟨_, hmemStep, ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
      · intro q
        have hq := setReg64_regs_rel hrel.regs_eq dst (stSql.regs.get dst - imm64OfInt imm) q
        have hsub : getReg64 stMem (sqlGprToMemReg dst) - BitVec.ofInt 64 imm =
            (stSql.regs.get dst - imm64OfInt imm).toBitVec := by
          rw [hrel.regs_eq, ← imm64OfInt_toBitVec]; rfl
        have hq' : getReg64 { setReg64 stMem (sqlGprToMemReg dst) (getReg64 stMem (sqlGprToMemReg dst) - BitVec.ofInt 64 imm) with
            flags := subFlags (getReg64 stMem (sqlGprToMemReg dst)) (BitVec.ofInt 64 imm) } (sqlGprToMemReg q) =
            getReg64 (setReg64 stMem (sqlGprToMemReg dst) (stSql.regs.get dst - imm64OfInt imm).toBitVec) (sqlGprToMemReg q) := by
          rw [hsub]; cases q <;> rfl
        exact hq'.trans hq
      · simp only [hrel.regs_eq, ← hfl]; rfl
      · simp only [hrel.regs_eq, ← hfl]; rfl
      · intro _; simp only [hrel.regs_eq, ← hfl]
      · intro a; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | and32Imm8 dst imm =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      let res32 := (stSql.regs.get dst).toUInt32 &&& imm32OfInt imm
      have hfl := sql_logicFlags32_eq_x86MemSem res32
      have hbv : getReg32 stMem (sqlGprToMemReg dst) &&& BitVec.extractLsb' 0 32 (BitVec.ofInt 64 imm) =
          res32.toBitVec := by
        rw [getReg32, hrel.regs_eq, ← uint64_toUInt32_toBitVec, ← imm32OfInt_toBitVec]; rfl
      refine ⟨_, rfl, ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
      · intro q
        have hq := setReg64_regs_rel hrel.regs_eq dst res32.toUInt64 q
        have hq' : getReg64 { setReg32 stMem (sqlGprToMemReg dst) (getReg32 stMem (sqlGprToMemReg dst) &&& BitVec.extractLsb' 0 32 (BitVec.ofInt 64 imm)) with
            flags := logicFlags (getReg32 stMem (sqlGprToMemReg dst) &&& BitVec.extractLsb' 0 32 (BitVec.ofInt 64 imm)) } (sqlGprToMemReg q) =
            getReg64 (setReg64 stMem (sqlGprToMemReg dst) res32.toUInt64.toBitVec) (sqlGprToMemReg q) := by
          rw [setReg32, hbv, ← uint32_toUInt64_toBitVec]; cases q <;> rfl
        exact hq'.trans hq
      · simp only [aluEval, hbv, ← hfl]; rfl
      · simp only [aluEval, hbv, ← hfl]; rfl
      · intro _; simp only [aluEval, hbv, ← hfl]; rfl
      · intro a; dsimp only; unfold setReg32; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | or64RR dst src =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      let res := stSql.regs.get dst ||| stSql.regs.get src
      have hfl := sql_logicFlags64_eq_x86MemSem res
      have hbv : getReg64 stMem (sqlGprToMemReg dst) ||| getReg64 stMem (sqlGprToMemReg src) = res.toBitVec := by
        rw [hrel.regs_eq, hrel.regs_eq]; rfl
      refine ⟨_, rfl, ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
      · intro q
        have hq := setReg64_regs_rel hrel.regs_eq dst res q
        have hq' : getReg64 { setReg64 stMem (sqlGprToMemReg dst) (getReg64 stMem (sqlGprToMemReg dst) ||| getReg64 stMem (sqlGprToMemReg src)) with
            flags := logicFlags (getReg64 stMem (sqlGprToMemReg dst) ||| getReg64 stMem (sqlGprToMemReg src)) } (sqlGprToMemReg q) =
            getReg64 (setReg64 stMem (sqlGprToMemReg dst) res.toBitVec) (sqlGprToMemReg q) := by
          rw [hbv]; cases q <;> rfl
        exact hq'.trans hq
      · simp only [aluEval, hbv, ← hfl]; rfl
      · simp only [aluEval, hbv, ← hfl]; rfl
      · intro _; simp only [aluEval, hbv, ← hfl]; rfl
      · intro a; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | shr64Imm8 dst imm =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      have hmNe : imm.toNat % 64 ≠ 0 := by
        simp only [opShiftCountOk, bne_iff_ne, ne_eq] at hShOk; exact hShOk
      let res := (stSql.regs.get dst) >>> (UInt64.ofNat (imm.toNat % 64))
      have hbv := bv64_ushiftRight_uint64 (stSql.regs.get dst) imm.toNat
      have hnextDirty : nextCfDirty (.shr64Imm8 dst imm) cfOfDirty = true := rfl
      rw [hnextDirty]
      cases hm : Nat.mod imm.toNat 64 with
      | zero => exact absurd hm hmNe
      | succ k =>
          cases k with
          | zero =>
              have hresEq : getReg64 stMem (sqlGprToMemReg dst) >>> 1#64 = res.toBitVec := by
                rw [hrel.regs_eq]; change _ = ((stSql.regs.get dst) >>> (UInt64.ofNat (imm.toNat % 64))).toBitVec
                rw [hbv]; change _ = (stSql.regs.get dst).toBitVec >>> BitVec.ofNat 64 (Nat.mod imm.toNat 64)
                rw [hm]
              let fl : Flags := { zf := some (res.toBitVec == 0#64), sf := some res.toBitVec.msb, of := some (getReg64 stMem (sqlGprToMemReg dst)).msb, cf := some ((getReg64 stMem (sqlGprToMemReg dst)).getLsbD 0) }
              have hsh : execShift64 .shr (getReg64 stMem (sqlGprToMemReg dst)) (.imm imm.toNat) stMem = (res.toBitVec, fl) := by
                unfold execShift64; dsimp only; rw [hm]; change (getReg64 stMem (sqlGprToMemReg dst) >>> 1#64, _) = (res.toBitVec, fl); rw [hresEq]
              refine ⟨{ setReg64 stMem (sqlGprToMemReg dst) res.toBitVec with flags := fl },
                by unfold execMemInstr; dsimp only; rw [hsh], ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
              refine ⟨?_, ?_, ?_, fun h => absurd h (by decide), ?_,
                (hmeta _).2.2.1.trans hrel.rspDirty_ok,
                (hmeta _).2.2.2.1.trans hrel.stack_empty,
                (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
                (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
              · intro q; have hq := setReg64_regs_rel hrel.regs_eq dst res q; cases q <;> exact hq
              · have hzf : (res == 0) = (res.toBitVec == 0#64) := by cases res; rfl
                change some (res.toBitVec == 0#64) = some (res == 0); rw [hzf]
              · have hsf : res.toBitVec.msb = decide (sqlPow63 ≤ res.toNat) := by
                  rw [BitVec.msb_eq_decide]; rfl
                change some res.toBitVec.msb = some (decide (sqlPow63 ≤ res.toNat)); rw [hsf]
              · intro a; rw [(hmeta _).2.1]; exact hrel.mem_eq a
          | succ k' =>
              have hresEq : getReg64 stMem (sqlGprToMemReg dst) >>> BitVec.ofNat 64 (k' + 2) = res.toBitVec := by
                rw [hrel.regs_eq]; change _ = ((stSql.regs.get dst) >>> (UInt64.ofNat (imm.toNat % 64))).toBitVec
                rw [hbv]; change _ = (stSql.regs.get dst).toBitVec >>> BitVec.ofNat 64 (Nat.mod imm.toNat 64)
                rw [hm]
              let fl : Flags := { zf := some (res.toBitVec == 0#64), sf := some res.toBitVec.msb, of := none, cf := some ((getReg64 stMem (sqlGprToMemReg dst) >>> (BitVec.ofNat 64 (k' + 2) - 1#64)).getLsbD 0) }
              have hsh : execShift64 .shr (getReg64 stMem (sqlGprToMemReg dst)) (.imm imm.toNat) stMem = (res.toBitVec, fl) := by
                unfold execShift64; dsimp only; rw [hm]; change (getReg64 stMem (sqlGprToMemReg dst) >>> BitVec.ofNat 64 (k' + 2), _) = (res.toBitVec, fl); rw [hresEq]
              refine ⟨{ setReg64 stMem (sqlGprToMemReg dst) res.toBitVec with flags := fl },
                by unfold execMemInstr; dsimp only; rw [hsh], ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
              refine ⟨?_, ?_, ?_, fun h => absurd h (by decide), ?_,
                (hmeta _).2.2.1.trans hrel.rspDirty_ok,
                (hmeta _).2.2.2.1.trans hrel.stack_empty,
                (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
                (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
              · intro q; have hq := setReg64_regs_rel hrel.regs_eq dst res q; cases q <;> exact hq
              · have hzf : (res == 0) = (res.toBitVec == 0#64) := by cases res; rfl
                change some (res.toBitVec == 0#64) = some (res == 0); rw [hzf]
              · have hsf : res.toBitVec.msb = decide (sqlPow63 ≤ res.toNat) := by
                  rw [BitVec.msb_eq_decide]; rfl
                change some res.toBitVec.msb = some (decide (sqlPow63 ≤ res.toNat)); rw [hsf]
              · intro a; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | shl64Imm8 dst imm =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      have hmNe : imm.toNat % 64 ≠ 0 := by
        simp only [opShiftCountOk, bne_iff_ne, ne_eq] at hShOk; exact hShOk
      let res := (stSql.regs.get dst) <<< (UInt64.ofNat (imm.toNat % 64))
      have hbv := bv64_shiftLeft_uint64 (stSql.regs.get dst) imm.toNat
      have hnextDirty : nextCfDirty (.shl64Imm8 dst imm) cfOfDirty = true := rfl
      rw [hnextDirty]
      cases hm : Nat.mod imm.toNat 64 with
      | zero => exact absurd hm hmNe
      | succ k =>
          cases k with
          | zero =>
              have hresEq : getReg64 stMem (sqlGprToMemReg dst) <<< 1#64 = res.toBitVec := by
                rw [hrel.regs_eq]; change _ = ((stSql.regs.get dst) <<< (UInt64.ofNat (imm.toNat % 64))).toBitVec
                rw [hbv]; change _ = (stSql.regs.get dst).toBitVec <<< BitVec.ofNat 64 (Nat.mod imm.toNat 64)
                rw [hm]
              let fl : Flags := { zf := some (res.toBitVec == 0#64), sf := some res.toBitVec.msb, of := some (res.toBitVec.msb != (getReg64 stMem (sqlGprToMemReg dst)).msb), cf := some (getReg64 stMem (sqlGprToMemReg dst)).msb }
              have hsh : execShift64 .shl (getReg64 stMem (sqlGprToMemReg dst)) (.imm imm.toNat) stMem = (res.toBitVec, fl) := by
                unfold execShift64; dsimp only; rw [hm]; change (getReg64 stMem (sqlGprToMemReg dst) <<< 1#64, _) = (res.toBitVec, fl); rw [hresEq]
              refine ⟨{ setReg64 stMem (sqlGprToMemReg dst) res.toBitVec with flags := fl },
                by unfold execMemInstr; dsimp only; rw [hsh], ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
              refine ⟨?_, ?_, ?_, fun h => absurd h (by decide), ?_,
                (hmeta _).2.2.1.trans hrel.rspDirty_ok,
                (hmeta _).2.2.2.1.trans hrel.stack_empty,
                (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
                (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
              · intro q; have hq := setReg64_regs_rel hrel.regs_eq dst res q; cases q <;> exact hq
              · have hzf : (res == 0) = (res.toBitVec == 0#64) := by cases res; rfl
                change some (res.toBitVec == 0#64) = some (res == 0); rw [hzf]
              · have hsf : res.toBitVec.msb = decide (sqlPow63 ≤ res.toNat) := by
                  rw [BitVec.msb_eq_decide]; rfl
                change some res.toBitVec.msb = some (decide (sqlPow63 ≤ res.toNat)); rw [hsf]
              · intro a; rw [(hmeta _).2.1]; exact hrel.mem_eq a
          | succ k' =>
              have hresEq : getReg64 stMem (sqlGprToMemReg dst) <<< BitVec.ofNat 64 (k' + 2) = res.toBitVec := by
                rw [hrel.regs_eq]; change _ = ((stSql.regs.get dst) <<< (UInt64.ofNat (imm.toNat % 64))).toBitVec
                rw [hbv]; change _ = (stSql.regs.get dst).toBitVec <<< BitVec.ofNat 64 (Nat.mod imm.toNat 64)
                rw [hm]
              let fl : Flags := { zf := some (res.toBitVec == 0#64), sf := some res.toBitVec.msb, of := none, cf := some ((getReg64 stMem (sqlGprToMemReg dst) >>> (64#64 - BitVec.ofNat 64 (k' + 2))).getLsbD 0) }
              have hsh : execShift64 .shl (getReg64 stMem (sqlGprToMemReg dst)) (.imm imm.toNat) stMem = (res.toBitVec, fl) := by
                unfold execShift64; dsimp only; rw [hm]; change (getReg64 stMem (sqlGprToMemReg dst) <<< BitVec.ofNat 64 (k' + 2), _) = (res.toBitVec, fl); rw [hresEq]
              refine ⟨{ setReg64 stMem (sqlGprToMemReg dst) res.toBitVec with flags := fl },
                by unfold execMemInstr; dsimp only; rw [hsh], ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
              refine ⟨?_, ?_, ?_, fun h => absurd h (by decide), ?_,
                (hmeta _).2.2.1.trans hrel.rspDirty_ok,
                (hmeta _).2.2.2.1.trans hrel.stack_empty,
                (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
                (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
              · intro q; have hq := setReg64_regs_rel hrel.regs_eq dst res q; cases q <;> exact hq
              · have hzf : (res == 0) = (res.toBitVec == 0#64) := by cases res; rfl
                change some (res.toBitVec == 0#64) = some (res == 0); rw [hzf]
              · have hsf : res.toBitVec.msb = decide (sqlPow63 ≤ res.toNat) := by
                  rw [BitVec.msb_eq_decide]; rfl
                change some res.toBitVec.msb = some (decide (sqlPow63 ≤ res.toNat)); rw [hsf]
              · intro a; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | not64 dst =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      refine ⟨_, rfl, ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
      · intro q
        have hq := setReg64_regs_rel hrel.regs_eq dst (~~~stSql.regs.get dst) q
        have hnot : ~~~getReg64 stMem (sqlGprToMemReg dst) = (~~~stSql.regs.get dst).toBitVec := by
          rw [hrel.regs_eq]; rfl
        rw [hnot]; exact hq
      · rw [(hmeta _).1]; exact hrel.zf_eq
      · rw [(hmeta _).1]; exact hrel.sf_eq
      · intro h0; rw [(hmeta _).1]; exact hrel.cfOf_clean h0
      · intro a; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | cmov64RR c dst src =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      have hec := sql_evalCond_sim hrel c (fun hd => by simpa [opReadsCfOrOf] using hCfSafe hd)
      refine ⟨_, by unfold execMemInstr; dsimp only; rw [hec], ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
      · cases hb : c.eval stSql.flags with
        | true =>
            intro q
            have hq := setReg64_regs_rel hrel.regs_eq dst (stSql.regs.get src) q
            simpa only [Bool.cond_true, hb, ↓reduceIte, hrel.regs_eq] using hq
        | false =>
            intro q
            simp only [Bool.cond_false, hb, Bool.false_eq_true, ↓reduceIte]
            rw [getReg64_setReg64_sql]
            split
            · rename_i hq; rw [beq_iff_eq] at hq; subst hq; exact hrel.regs_eq q
            · exact hrel.regs_eq q
      · rw [(hmeta _).1]; exact hrel.zf_eq
      · rw [(hmeta _).1]; exact hrel.sf_eq
      · intro h0; rw [(hmeta _).1]; exact hrel.cfOf_clean h0
      · intro a; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | lea64Disp8 dst base disp =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      have hea : evalMemAddr stMem { base := some (sqlGprToMemReg base), index := none, disp := sqlDispToOptBv disp } =
          (stSql.regs.get base + imm64OfInt disp).toBitVec := by
        unfold evalMemAddr; dsimp only
        rw [hrel.regs_eq]; unfold sqlDispToOptBv; by_cases hd : disp = 0
        · subst hd; simp [imm64OfInt]; rfl
        · simp only [beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte, ← imm64OfInt_toBitVec]; rfl
      refine ⟨_, rfl, ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
      · intro q; rw [hea]; exact setReg64_regs_rel hrel.regs_eq dst (stSql.regs.get base + imm64OfInt disp) q
      · rw [(hmeta _).1]; exact hrel.zf_eq
      · rw [(hmeta _).1]; exact hrel.sf_eq
      · intro h0; rw [(hmeta _).1]; exact hrel.cfOf_clean h0
      · intro a; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | lea32BaseIdx dst base idx =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      have hmeta := setReg64_preserves_meta stMem dst hdNe
      let ea : MemAddr := { base := some (sqlGprToMemReg base), index := some (sqlGprToMemReg idx, 0), disp := none }
      have hea : BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 (evalMemAddr stMem ea)) =
          (((stSql.regs.get base).toUInt32 + (stSql.regs.get idx).toUInt32).toUInt64).toBitVec := by
        rw [uint32_toUInt64_toBitVec]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [ea, evalMemAddr, hrel.regs_eq]
        rw [extractLsb'_toNat_eq, Nat.pow_zero, Nat.div_one, BitVec.toNat_add,
            uint32_add_toBitVec, BitVec.toNat_add, uint64_toUInt32_toBitVec, uint64_toUInt32_toBitVec,
            extractLsb'_toNat_eq, extractLsb'_toNat_eq, Nat.pow_zero, Nat.div_one, Nat.div_one]
        have hdvd : (2 ^ 32 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]
      refine ⟨_, rfl, ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1.trans hrel.fault_ok⟩
      · intro q
        have hq := setReg64_regs_rel hrel.regs_eq dst ((stSql.regs.get base).toUInt32 + (stSql.regs.get idx).toUInt32).toUInt64 q
        change getReg64 (setReg64 stMem (sqlGprToMemReg dst) (BitVec.zeroExtend 64 (BitVec.extractLsb' 0 32 (evalMemAddr stMem ea)))) (sqlGprToMemReg q) = _
        rw [hea]; exact hq
      · unfold setReg32; rw [(hmeta _).1]; exact hrel.zf_eq
      · unfold setReg32; rw [(hmeta _).1]; exact hrel.sf_eq
      · intro h0; unfold setReg32; rw [(hmeta _).1]; exact hrel.cfOf_clean h0
      · intro a; unfold setReg32; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | load64Indexed8 dst base idx =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      rcases hMemAuth with ⟨hnw, hcan⟩
      let ea : MemAddr := { base := some (sqlGprToMemReg base), index := some (sqlGprToMemReg idx, 3), disp := none }
      have hea : evalMemAddr stMem ea = (stSql.regs.get base + stSql.regs.get idx * 8).toBitVec := by
        simp only [ea, evalMemAddr, hrel.regs_eq, bv64_shl3_eq_mul8]; rfl
      have hcanB : canReadCaller stMem (stSql.regs.get base + stSql.regs.get idx * 8).toBitVec 8 = true := by
        unfold canReadCaller; rcases hcan with h | h <;> simp only [h, Bool.true_or, Bool.or_true]
      have hrd := readMemU64_eq_readU64 hrel.mem_eq (stSql.regs.get base + stSql.regs.get idx * 8).toBitVec hnw
      have hrdC : readMem64Checked stMem (evalMemAddr stMem ea) =
          ((readMemU64 stSql.mem (stSql.regs.get base + stSql.regs.get idx * 8).toNat).toBitVec, { stMem with fault := false }) := by
        simp only [readMem64Checked, hrel.stackAlloc_0, hea, hcanB, hrel.fault_ok, Bool.not_true, Bool.or_false]
        rw [← hrd]
        rfl
      have hmeta := setReg64_preserves_meta { stMem with fault := false } dst hdNe
      refine ⟨_, by unfold execMemInstr; change some (let p := readMem64Checked stMem (evalMemAddr stMem ea); setReg64 p.2 (sqlGprToMemReg dst) p.1) = _; rw [hrdC], ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1⟩
      · exact setReg64_regs_rel (stMem := { stMem with fault := false })
          (fun q => by have h := hrel.regs_eq q; cases q <;> exact h) dst (readMemU64 stSql.mem (stSql.regs.get base + stSql.regs.get idx * 8).toNat)
      · rw [(hmeta _).1]; exact hrel.zf_eq
      · rw [(hmeta _).1]; exact hrel.sf_eq
      · intro h0; rw [(hmeta _).1]; exact hrel.cfOf_clean h0
      · intro a; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | store64Indexed8 base idx src =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      rcases hMemAuth with ⟨hnw, hwr⟩
      let ea : MemAddr := { base := some (sqlGprToMemReg base), index := some (sqlGprToMemReg idx, 3), disp := none }
      have hea : evalMemAddr stMem ea = (stSql.regs.get base + stSql.regs.get idx * 8).toBitVec := by
        simp only [ea, evalMemAddr, hrel.regs_eq, bv64_shl3_eq_mul8]; rfl
      have hwrC : writeMem64Checked stMem (evalMemAddr stMem ea) (getReg64 stMem (sqlGprToMemReg src)) =
          { stMem with mem := writeU64 stMem.mem (stSql.regs.get base + stSql.regs.get idx * 8).toBitVec (stSql.regs.get src).toBitVec, fault := false } := by
        simp only [writeMem64Checked, hrel.stackAlloc_0, hea, hwr, hrel.fault_ok, Bool.not_true, Bool.or_false,
          writeU64Cond_true, hrel.regs_eq]
      refine ⟨{ stMem with mem := writeU64 stMem.mem (stSql.regs.get base + stSql.regs.get idx * 8).toBitVec (stSql.regs.get src).toBitVec, fault := false },
        by unfold execMemInstr; change some (writeMem64Checked stMem (evalMemAddr stMem ea) (getReg64 stMem (sqlGprToMemReg src))) = _; rw [hwrC], ?_, rfl, rfl, rfl⟩
      refine ⟨fun q => by have h := hrel.regs_eq q; cases q <;> exact h, hrel.zf_eq, hrel.sf_eq, hrel.cfOf_clean,
        writeMemU64_eq_writeU64 hrel.mem_eq _ (stSql.regs.get src) hnw,
        hrel.rspDirty_ok, hrel.stack_empty, hrel.stackAlloc_0, rfl⟩
  | loadU8Indexed1 dst base idx =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      let ea : MemAddr := { base := some (sqlGprToMemReg base), index := some (sqlGprToMemReg idx, 0), disp := none }
      have hea : evalMemAddr stMem ea = (stSql.regs.get base + stSql.regs.get idx).toBitVec := by
        simp only [ea, evalMemAddr, hrel.regs_eq]; rfl
      have hcanB : canReadCaller stMem (stSql.regs.get base + stSql.regs.get idx).toBitVec 1 = true := by
        unfold canReadCaller; rcases hMemAuth with h | h <;> simp only [h, Bool.true_or, Bool.or_true]
      have hrdC : readMem8Checked stMem (evalMemAddr stMem ea) =
          ((stSql.mem (stSql.regs.get base + stSql.regs.get idx).toNat).toBitVec, { stMem with fault := false }) := by
        simp only [readMem8Checked, hrel.stackAlloc_0, hea, hcanB, hrel.fault_ok, Bool.not_true, Bool.or_false,
          readU8Bv, hrel.mem_eq]
        rfl
      have hmeta := setReg64_preserves_meta { stMem with fault := false } dst hdNe
      refine ⟨_, by unfold execMemInstr; change some (let p := readMem8Checked stMem (evalMemAddr stMem ea); setReg64 p.2 (sqlGprToMemReg dst) (BitVec.zeroExtend 64 p.1)) = _; rw [hrdC], ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1⟩
      · intro q
        have hq := setReg64_regs_rel (stMem := { stMem with fault := false })
          (fun q => by have h := hrel.regs_eq q; cases q <;> exact h) dst (stSql.mem (stSql.regs.get base + stSql.regs.get idx).toNat).toUInt64 q
        simpa only [← uint8_toUInt64_toBitVec] using hq
      · rw [(hmeta _).1]; exact hrel.zf_eq
      · rw [(hmeta _).1]; exact hrel.sf_eq
      · intro h0; rw [(hmeta _).1]; exact hrel.cfOf_clean h0
      · intro a; rw [(hmeta _).2.1]; exact hrel.mem_eq a
  | add32MemDisp dst base disp =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      rcases hMemAuth with ⟨hnw, hcan⟩
      let ea : MemAddr := { base := some (sqlGprToMemReg base), index := none, disp := sqlDispToOptBv disp }
      have hea : evalMemAddr stMem ea = (stSql.regs.get base + imm64OfInt disp).toBitVec := by
        unfold evalMemAddr; dsimp only [ea]
        rw [hrel.regs_eq]; unfold sqlDispToOptBv; by_cases hd : disp = 0
        · subst hd; simp [imm64OfInt]; rfl
        · simp only [beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte, ← imm64OfInt_toBitVec]; rfl
      have hcanB : canReadCaller stMem (stSql.regs.get base + imm64OfInt disp).toBitVec 4 = true := by
        unfold canReadCaller; rcases hcan with h | h <;> simp only [h, Bool.true_or, Bool.or_true]
      have hrd := readMemU32_eq_readU32 hrel.mem_eq (stSql.regs.get base + imm64OfInt disp).toBitVec hnw
      let a := (stSql.regs.get dst).toUInt32
      let b := readMemU32 stSql.mem (stSql.regs.get base + imm64OfInt disp).toNat
      have hfl := sql_addFlags32_eq_x86MemSem a b
      have hrdC : readMem32Checked stMem (evalMemAddr stMem ea) = (b.toBitVec, { stMem with fault := false }) := by
        simp only [readMem32Checked, hrel.stackAlloc_0, hea, hcanB, hrel.fault_ok, Bool.not_true, Bool.or_false]
        rw [← hrd]
        rfl
      have ha : getReg32 { stMem with fault := false } (sqlGprToMemReg dst) = a.toBitVec := by
        have hr : getReg64 { stMem with fault := false } (sqlGprToMemReg dst) = (stSql.regs.get dst).toBitVec := by
          have h := hrel.regs_eq dst; cases dst <;> exact h
        rw [getReg32, hr, ← uint64_toUInt32_toBitVec]
      have hmeta := setReg64_preserves_meta { stMem with fault := false } dst hdNe
      refine ⟨{ setReg32 { stMem with fault := false } (sqlGprToMemReg dst) (getReg32 { stMem with fault := false } (sqlGprToMemReg dst) + b.toBitVec) with
                flags := addFlags (getReg32 { stMem with fault := false } (sqlGprToMemReg dst)) b.toBitVec },
        by unfold execMemInstr; change some (let p := readMem32Checked stMem (evalMemAddr stMem ea); let r := aluEval .add (getReg32 p.2 (sqlGprToMemReg dst)) p.1; { setReg32 p.2 (sqlGprToMemReg dst) r.1 with flags := r.2 }) = _; rw [hrdC]; rfl, ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1⟩
      · intro q
        have hq := setReg64_regs_rel (stMem := { stMem with fault := false })
          (fun q => by have h := hrel.regs_eq q; cases q <;> exact h) dst (a + b).toUInt64 q
        have hq' : getReg64 { setReg32 { stMem with fault := false } (sqlGprToMemReg dst) (getReg32 { stMem with fault := false } (sqlGprToMemReg dst) + b.toBitVec) with
            flags := addFlags (getReg32 { stMem with fault := false } (sqlGprToMemReg dst)) b.toBitVec } (sqlGprToMemReg q) =
            getReg64 (setReg64 { stMem with fault := false } (sqlGprToMemReg dst) (a + b).toUInt64.toBitVec) (sqlGprToMemReg q) := by
          rw [setReg32, ha, ← uint32_add_toBitVec, ← uint32_toUInt64_toBitVec]; cases q <;> rfl
        exact hq'.trans hq
      · simp only [aluEval, ha, ← hfl]; rfl
      · simp only [aluEval, ha, ← hfl]; rfl
      · intro _; simp only [aluEval, ha, ← hfl]; rfl
      · intro addr; dsimp only; unfold setReg32; rw [(hmeta _).2.1]; exact hrel.mem_eq addr
  | loadU32BaseDisp dst base disp =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      have hdNe : dst ≠ .rsp := fun h => by simp [opWritesRsp, h] at hNoRsp
      rcases hMemAuth with ⟨hnw, hcan⟩
      let ea : MemAddr := { base := some (sqlGprToMemReg base), index := none, disp := sqlDispToOptBv disp }
      have hea : evalMemAddr stMem ea = (stSql.regs.get base + imm64OfInt disp).toBitVec := by
        unfold evalMemAddr; dsimp only [ea]
        rw [hrel.regs_eq]; unfold sqlDispToOptBv; by_cases hd : disp = 0
        · subst hd; simp [imm64OfInt]; rfl
        · simp only [beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte, ← imm64OfInt_toBitVec]; rfl
      have hcanB : canReadCaller stMem (stSql.regs.get base + imm64OfInt disp).toBitVec 4 = true := by
        unfold canReadCaller; rcases hcan with h | h <;> simp only [h, Bool.true_or, Bool.or_true]
      have hrd := readMemU32_eq_readU32 hrel.mem_eq (stSql.regs.get base + imm64OfInt disp).toBitVec hnw
      let v := readMemU32 stSql.mem (stSql.regs.get base + imm64OfInt disp).toNat
      have hrdC : readMem32Checked stMem (evalMemAddr stMem ea) = (v.toBitVec, { stMem with fault := false }) := by
        simp only [readMem32Checked, hrel.stackAlloc_0, hea, hcanB, hrel.fault_ok, Bool.not_true, Bool.or_false]
        rw [← hrd]
        rfl
      have hmeta := setReg64_preserves_meta { stMem with fault := false } dst hdNe
      refine ⟨setReg32 { stMem with fault := false } (sqlGprToMemReg dst) v.toBitVec,
        by unfold execMemInstr; change some (let p := readMem32Checked stMem (evalMemAddr stMem ea); setReg32 p.2 (sqlGprToMemReg dst) p.1) = _; rw [hrdC], ?_, rfl, (hmeta _).2.2.2.2.2.2.1, (hmeta _).2.2.2.2.2.2.2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, (hmeta _).2.2.1.trans hrel.rspDirty_ok,
        (hmeta _).2.2.2.1.trans hrel.stack_empty,
        (hmeta _).2.2.2.2.1.trans hrel.stackAlloc_0,
        (hmeta _).2.2.2.2.2.1⟩
      · intro q
        have hq := setReg64_regs_rel (stMem := { stMem with fault := false })
          (fun q => by have h := hrel.regs_eq q; cases q <;> exact h) dst v.toUInt64 q
        simpa only [setReg32, ← uint32_toUInt64_toBitVec] using hq
      · unfold setReg32; rw [(hmeta _).1]; exact hrel.zf_eq
      · unfold setReg32; rw [(hmeta _).1]; exact hrel.sf_eq
      · intro h0; unfold setReg32; rw [(hmeta _).1]; exact hrel.cfOf_clean h0
      · intro addr; unfold setReg32; rw [(hmeta _).2.1]; exact hrel.mem_eq addr
  | storeU32BaseDisp base src disp =>
      simp only [sqlOpToMemInstr, Option.some.injEq] at hTr; subst hTr
      simp only [execSqlOp, Option.some.injEq] at hStepSql; subst hStepSql
      rcases hMemAuth with ⟨hnw, hwr⟩
      let ea : MemAddr := { base := some (sqlGprToMemReg base), index := none, disp := sqlDispToOptBv disp }
      have hea : evalMemAddr stMem ea = (stSql.regs.get base + imm64OfInt disp).toBitVec := by
        unfold evalMemAddr; dsimp only [ea]
        rw [hrel.regs_eq]; unfold sqlDispToOptBv; by_cases hd : disp = 0
        · subst hd; simp [imm64OfInt]; rfl
        · simp only [beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte, ← imm64OfInt_toBitVec]; rfl
      have hwrC : writeMem32Checked stMem (evalMemAddr stMem ea) (getReg32 stMem (sqlGprToMemReg src)) =
          { stMem with mem := writeU32 stMem.mem (stSql.regs.get base + imm64OfInt disp).toBitVec (stSql.regs.get src).toUInt32.toBitVec, fault := false } := by
        simp only [writeMem32Checked, hrel.stackAlloc_0, hea, hwr, hrel.fault_ok, Bool.not_true, Bool.or_false,
          writeU32Cond_true, getReg32, hrel.regs_eq, ← uint64_toUInt32_toBitVec]
      refine ⟨{ stMem with mem := writeU32 stMem.mem (stSql.regs.get base + imm64OfInt disp).toBitVec (stSql.regs.get src).toUInt32.toBitVec, fault := false },
        by unfold execMemInstr; change some (writeMem32Checked stMem (evalMemAddr stMem ea) (getReg32 stMem (sqlGprToMemReg src))) = _; rw [hwrC], ?_, rfl, rfl, rfl⟩
      refine ⟨fun q => by have h := hrel.regs_eq q; cases q <;> exact h, hrel.zf_eq, hrel.sf_eq, hrel.cfOf_clean,
        writeMemU32_eq_writeU32 hrel.mem_eq _ (stSql.regs.get src).toUInt32 hnw,
        hrel.rspDirty_ok, hrel.stack_empty, hrel.stackAlloc_0, rfl⟩
  | jccRel32 _ _ => simp [isControlOp] at hNonCtrl
  | jmpRel32 _   => simp [isControlOp] at hNonCtrl
  | ret          => simp [isControlOp] at hNonCtrl

/-! ============================================================================
    SECTION 4: CFG Soundness & Multi-Step Simulation (`execX86Sql` → `execX86MemAbi`)
    ============================================================================ -/

private theorem decodeAllSqlInsts_lookup_sound (code : Nat → Option UInt8) (len : Nat) :
    ∀ (rem pc : Nat) (insts : List (Nat × SqlX86Op × Nat)),
      decodeAllSqlInsts code len rem pc = some insts →
      ∀ (p : Nat) (op : SqlX86Op) (nxt : Nat),
        lookupInst insts p = some (op, nxt) →
        ∃ sz, sz > 0 ∧ nxt = p + sz ∧ decodeX86Sql code p = some (op, sz) := by
  intro rem
  induction rem with
  | zero =>
      intro pc insts hdec p op nxt hlk
      unfold decodeAllSqlInsts at hdec
      split at hdec
      · cases hdec; simp [lookupInst] at hlk
      · cases hdec
  | succ rem ih =>
      intro pc insts hdec p op nxt hlk
      unfold decodeAllSqlInsts at hdec
      split at hdec
      · cases hdec; simp [lookupInst] at hlk
      · split at hdec
        · cases hdec
        · cases hd : decodeX86Sql code pc with
          | none => rw [hd] at hdec; cases hdec
          | some pair =>
              rcases pair with ⟨op0, sz0⟩
              rw [hd] at hdec
              dsimp only at hdec
              split at hdec
              · cases hdec
              · rename_i hszOk
                cases hrec : decodeAllSqlInsts code len rem (pc + sz0) with
                | none => rw [hrec] at hdec; cases hdec
                | some rest =>
                    rw [hrec] at hdec
                    cases hdec
                    unfold lookupInst at hlk
                    by_cases hp : pc = p
                    · subst hp
                      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlk
                      rcases hlk with ⟨rfl, rfl⟩
                      have hpos : sz0 > 0 := by
                        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hszOk; omega
                      exact ⟨sz0, hpos, rfl, hd⟩
                    · have hne : (pc == p) = false := beq_false_of_ne hp
                      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hlk
                      exact ih (pc + sz0) rest hrec p op nxt hlk

private theorem instsMatchMemProg_findInstr (code : Nat → Option UInt8) :
    ∀ (sqlInsts : List (Nat × SqlX86Op × Nat)) (memProg : List DecodedMemInstr),
      instsMatchMemProg code sqlInsts memProg = true →
      ∀ (pc : Nat) (op : SqlX86Op) (nextPc : Nat),
        lookupInst sqlInsts pc = some (op, nextPc) →
        opWritesRsp op = false ∧ opShiftCountOk op = true ∧
        (op = .ret → code pc = some 0xC3) ∧
        ∃ mi, sqlOpToMemInstr nextPc op = some mi ∧
          findInstr memProg pc = some { offset := pc, nextPc := nextPc, instr := mi } := by
  intro sqlInsts
  induction sqlInsts with
  | nil =>
      intro memProg _ pc op nextPc hlk
      simp [lookupInst] at hlk
  | cons hdSql restSql ih =>
      intro memProg hmatch pc op nextPc hlk
      rcases hdSql with ⟨p0, op0, nxt0⟩
      cases memProg with
      | nil => simp [instsMatchMemProg] at hmatch
      | cons di restMem =>
          simp only [instsMatchMemProg, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hmatch
          obtain ⟨⟨⟨⟨⟨⟨hoff, hnxt⟩, hrsp⟩, hsh⟩, hretC3⟩, htr⟩, hrest⟩ := hmatch
          unfold lookupInst at hlk
          by_cases hp : p0 = pc
          · subst hp
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlk
            rcases hlk with ⟨rfl, rfl⟩
            have hRetImp : op0 = .ret → code p0 = some 0xC3 := by
              intro hEq; subst hEq; exact eq_of_beq hretC3
            cases hmi : sqlOpToMemInstr nxt0 op0 with
            | none => rw [hmi] at htr; cases htr
            | some mi =>
                rw [hmi] at htr
                simp only [beq_iff_eq] at htr
                refine ⟨hrsp, hsh, hRetImp, mi, rfl, ?_⟩
                unfold findInstr
                have hbeq : Nat.beq di.offset p0 = true := by rw [hoff]; exact Nat.beq_refl p0
                rw [hbeq]
                cases di; simp only at hoff hnxt htr; subst hoff hnxt htr; rfl
          · have hne : (p0 == pc) = false := beq_false_of_ne hp
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hlk
            obtain ⟨hrsp', hsh', hRetImp', mi, hmi, hfind⟩ := ih restMem hrest pc op nextPc hlk
            refine ⟨hrsp', hsh', hRetImp', mi, hmi, ?_⟩
            unfold findInstr
            have hbeq : Nat.beq di.offset pc = false := by
              rw [hoff]; exact beq_false_of_ne hp
            rw [hbeq]
            exact hfind

/-- Reachability of `(pc, cfOfDirty)` from `(0, false)` along the abstract CFG of `insts`. -/
inductive CfgReach (insts : List (Nat × SqlX86Op × Nat)) : (Nat × Bool) → Prop where
  | init : CfgReach insts (0, false)
  | step {pc nextPc tgt : Nat} {dirty : Bool} {op : SqlX86Op} {succs : List Nat} :
      CfgReach insts (pc, dirty) →
      lookupInst insts pc = some (op, nextPc) →
      opSuccessors op nextPc = some succs →
      tgt ∈ succs →
      CfgReach insts (tgt, nextCfDirty op dirty)

private def CfgVisitedClosed (insts : List (Nat × SqlX86Op × Nat))
    (wl visited : List (Nat × Bool)) : Prop :=
  ∀ s, memStatePair visited s = true →
    ∃ op nextPc succs,
      lookupInst insts s.1 = some (op, nextPc) ∧
      (s.2 = true → opReadsCfOrOf op = false) ∧
      opSuccessors op nextPc = some succs ∧
      ∀ t ∈ succs, memStatePair visited (t, nextCfDirty op s.2) = true ∨ (t, nextCfDirty op s.2) ∈ wl

private theorem memStatePair_iff (xs : List (Nat × Bool)) (s : Nat × Bool) :
    memStatePair xs s = true ↔ s ∈ xs := by
  induction xs with
  | nil => simp [memStatePair]
  | cons x rest ih =>
      unfold memStatePair
      cases x with | mk x1 x2 =>
      cases s with | mk s1 s2 =>
      by_cases h : x1 = s1 ∧ x2 = s2
      · rcases h with ⟨rfl, rfl⟩; simp
      · have hf : ((x1 == s1) && (x2 == s2)) = false := by
          cases hx1 : (x1 == s1) <;> cases hx2 : (x2 == s2)
          · rfl
          · rfl
          · rfl
          · exfalso; exact h ⟨eq_of_beq hx1, eq_of_beq hx2⟩
        have hne : (s1, s2) ≠ (x1, x2) := fun heq => h ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
        simp only [hf, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
        exact ⟨Or.inr, fun hm => hm.elim (fun he => absurd he hne) id⟩

private theorem exploreShiftCfOfSafe_sound (insts : List (Nat × SqlX86Op × Nat)) :
    ∀ (fuel : Nat) (wl visited : List (Nat × Bool)),
      CfgVisitedClosed insts wl visited →
      exploreShiftCfOfSafe insts fuel wl visited = true →
      ∃ visFin,
        (∀ s, s ∈ visited → s ∈ visFin) ∧
        (∀ s, s ∈ wl → s ∈ visFin) ∧
        CfgVisitedClosed insts [] visFin := by
  intro fuel
  induction fuel with
  | zero =>
      intro wl visited hcl hok
      cases wl with
      | nil => exact ⟨visited, fun _ h => h, (fun _ h => by cases h), hcl⟩
      | cons _ _ => simp [exploreShiftCfOfSafe] at hok
  | succ fuel ih =>
      intro wl visited hcl hok
      cases wl with
      | nil => exact ⟨visited, fun _ h => h, (fun _ h => by cases h), hcl⟩
      | cons cur rest =>
          rcases cur with ⟨pc, dirty⟩
          unfold exploreShiftCfOfSafe at hok
          by_cases hvis : memStatePair visited (pc, dirty) = true
          · simp only [hvis, ↓reduceIte] at hok
            have hcl' : CfgVisitedClosed insts rest visited := by
              intro s hs
              obtain ⟨op, nxt, succs, hlk, hcf, hsuc, hmem⟩ := hcl s hs
              refine ⟨op, nxt, succs, hlk, hcf, hsuc, fun t ht => ?_⟩
              rcases hmem t ht with h1 | h2
              · exact Or.inl h1
              · rcases List.mem_cons.mp h2 with heq | htail
                · left; rw [heq]; exact hvis
                · exact Or.inr htail
            obtain ⟨visFin, hsubV, hsubW, hfin⟩ := ih rest visited hcl' hok
            refine ⟨visFin, hsubV, fun s hs => ?_, hfin⟩
            rcases List.mem_cons.mp hs with rfl | htail
            · exact hsubV _ ((memStatePair_iff visited _).mp hvis)
            · exact hsubW _ htail
          · have hvisF : memStatePair visited (pc, dirty) = false := by
              cases h : memStatePair visited (pc, dirty)
              · rfl
              · exact absurd h hvis
            simp only [hvisF, Bool.false_eq_true, ↓reduceIte] at hok
            cases hlk : lookupInst insts pc with
            | none => rw [hlk] at hok; cases hok
            | some pair =>
                rcases pair with ⟨op, nextPc⟩
                rw [hlk] at hok
                dsimp only at hok
                by_cases hbad : dirty && opReadsCfOrOf op
                · simp only [hbad, ↓reduceIte] at hok; cases hok
                · have hbadF : (dirty && opReadsCfOrOf op) = false := by
                    cases h : (dirty && opReadsCfOrOf op)
                    · rfl
                    · exact absurd h hbad
                  simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hok
                  have hcfCur : dirty = true → opReadsCfOrOf op = false := by
                    intro hd; rw [hd, Bool.true_and] at hbadF; exact hbadF
                  cases hsuc : opSuccessors op nextPc with
                  | none => rw [hsuc] at hok; cases hok
                  | some succs =>
                      rw [hsuc] at hok
                      dsimp only at hok
                      let wl' := succs.map (fun s => (s, nextCfDirty op dirty)) ++ rest
                      let vis' := (pc, dirty) :: visited
                      have hcl' : CfgVisitedClosed insts wl' vis' := by
                        intro s hs
                        have hsMem := (memStatePair_iff vis' s).mp hs
                        rcases List.mem_cons.mp hsMem with rfl | hOld
                        · refine ⟨op, nextPc, succs, hlk, hcfCur, hsuc, fun t ht => Or.inr ?_⟩
                          exact List.mem_append_left rest (List.mem_map_of_mem ht)
                        · obtain ⟨op1, nxt1, sc1, hlk1, hcf1, hsuc1, hmem1⟩ :=
                            hcl s ((memStatePair_iff visited s).mpr hOld)
                          refine ⟨op1, nxt1, sc1, hlk1, hcf1, hsuc1, fun t ht => ?_⟩
                          rcases hmem1 t ht with h1 | h2
                          · left
                            exact (memStatePair_iff vis' _).mpr
                              (List.mem_cons_of_mem _ ((memStatePair_iff visited _).mp h1))
                          · rcases List.mem_cons.mp h2 with heq | htail
                            · left; rw [heq]; exact (memStatePair_iff vis' _).mpr (List.mem_cons_self ..)
                            · right; exact List.mem_append_right _ htail
                      obtain ⟨visFin, hsubV, hsubW, hfin⟩ := ih wl' vis' hcl' hok
                      refine ⟨visFin, fun s hs => hsubV s (List.mem_cons_of_mem _ hs), fun s hs => ?_, hfin⟩
                      rcases List.mem_cons.mp hs with rfl | htail
                      · exact hsubV _ (List.mem_cons_self ..)
                      · exact hsubW _ (List.mem_append_right _ htail)

private theorem cfgReach_safe_of_explore {insts : List (Nat × SqlX86Op × Nat)} {fuel : Nat}
    (hok : exploreShiftCfOfSafe insts fuel [(0, false)] [] = true) :
    ∀ s, CfgReach insts s →
      ∃ op nextPc succs,
        lookupInst insts s.1 = some (op, nextPc) ∧
        (s.2 = true → opReadsCfOrOf op = false) ∧
        opSuccessors op nextPc = some succs := by
  have hcl0 : CfgVisitedClosed insts [(0, false)] [] := fun _ h => by simp [memStatePair] at h
  obtain ⟨visFin, _, hsubW, hfin⟩ := exploreShiftCfOfSafe_sound insts fuel [(0, false)] [] hcl0 hok
  have hreachMem : ∀ s, CfgReach insts s → s ∈ visFin := by
    intro s hr
    induction hr with
    | init => exact hsubW _ (List.mem_cons_self ..)
    | step _ hlk hsuc ht ih =>
        obtain ⟨op', nxt', sc', hlk', _, hsuc', hmem'⟩ := hfin _ ((memStatePair_iff visFin _).mpr ih)
        rw [hlk] at hlk'; cases hlk'
        rw [hsuc] at hsuc'; cases hsuc'
        rcases hmem' _ ht with hin | hnil
        · exact (memStatePair_iff visFin _).mp hin
        · cases hnil
  intro s hr
  obtain ⟨op, nxt, sc, hlk, hcf, hsuc, _⟩ := hfin s ((memStatePair_iff visFin s).mpr (hreachMem s hr))
  exact ⟨op, nxt, sc, hlk, hcf, hsuc⟩

/-- Recursive memory-authorization predicate along an actual `execX86Sql` execution trace. -/
def SqlTraceMemSafe (code : Nat → Option UInt8) (readable writable : List MemRange) :
    Nat → X86SqlState → Prop
  | 0, _ => True
  | fuel + 1, st =>
      if code st.rip == some 0xC3 then True
      else
        match decodeX86Sql code st.rip with
        | none => True
        | some (op, len) =>
            sqlOpMemAuthorized readable writable st op ∧
            match execSqlOp st op len with
            | none => True
            | some st' => SqlTraceMemSafe code readable writable fuel st'

private theorem resolveRelTarget_eq_some {nextPc tgt : Nat} {rel : Int}
    (h : resolveRelTarget nextPc rel = some tgt) :
    (nextPc : Int) + rel = (tgt : Int) := by
  unfold resolveRelTarget at h
  dsimp only at h
  by_cases hge : (nextPc : Int) + rel ≥ 0
  · simp only [hge, ↓reduceIte, Option.some.injEq] at h
    omega
  · simp only [hge, ↓reduceIte] at h
    cases h

private theorem execMemLoop_of_execX86Sql
    {bs : List UInt8} {sqlInsts : List (Nat × SqlX86Op × Nat)} {memProg : List DecodedMemInstr}
    (hDecSql : decodeAllSqlInsts (codeMapOfList bs) bs.length (bs.length + 1) 0 = some sqlInsts)
    (hMatch : instsMatchMemProg (codeMapOfList bs) sqlInsts memProg = true)
    (hCfg : exploreShiftCfOfSafe sqlInsts (2 * bs.length + 32) [(0, false)] [] = true) :
    ∀ (fuel : Nat) (cfOfDirty : Bool) (stSql stSqlFin : X86SqlState) (stMem : MemState) (retAddr : BitVec 64),
      CfgReach sqlInsts (stSql.rip, cfOfDirty) →
      SqlMemStateRel cfOfDirty stSql stMem →
      SqlTraceMemSafe (codeMapOfList bs) stMem.readable stMem.writable fuel stSql →
      execX86Sql fuel (codeMapOfList bs) stSql = some stSqlFin →
      ∃ post,
        execMemLoop (fuel + 1) memProg stSql.rip retAddr stMem = some post ∧
        post.rax = stSqlFin.regs.rax.toBitVec ∧
        post.rbx = stSqlFin.regs.rbx.toBitVec ∧
        post.rbp = stSqlFin.regs.rbp.toBitVec ∧
        post.r12 = stSqlFin.regs.r12.toBitVec ∧
        post.r13 = stSqlFin.regs.r13.toBitVec ∧
        post.r14 = stSqlFin.regs.r14.toBitVec ∧
        post.r15 = stSqlFin.regs.r15.toBitVec ∧
        post.rsp = stSqlFin.regs.rsp.toBitVec + 8#64 ∧
        post.retPc = retAddr ∧
        (∀ a : BitVec 64, post.mem a = stSqlFin.mem a.toNat) := by
  intro fuel
  induction fuel with
  | zero =>
      intro cfOfDirty stSql stSqlFin stMem retAddr hReach hRel _ hExec
      unfold execX86Sql at hExec
      split at hExec
      · rename_i hRet
        cases hExec
        have hRetEq : codeMapOfList bs stSql.rip = some 0xC3 := eq_of_beq hRet
        obtain ⟨op, nextPc, succs, hlk, _, _⟩ := cfgReach_safe_of_explore hCfg _ hReach
        obtain ⟨sz, _, hnxt, hdec⟩ := decodeAllSqlInsts_lookup_sound _ _ _ _ _ hDecSql _ _ _ hlk
        have hOpRet : op = .ret := by
          unfold decodeX86Sql at hdec
          rw [hRetEq] at hdec
          cases hdec; rfl
        subst hOpRet
        obtain ⟨_, _, _, mi, hmi, hfind⟩ := instsMatchMemProg_findInstr (codeMapOfList bs) sqlInsts memProg hMatch _ _ _ hlk
        simp only [sqlOpToMemInstr, Option.some.injEq] at hmi; subst hmi
        let post : MemAbiPostState :=
          { rax := stMem.rax, rbx := stMem.rbx, rbp := stMem.rbp,
            r12 := stMem.r12, r13 := stMem.r13, r14 := stMem.r14, r15 := stMem.r15,
            rsp := stMem.rsp + 8#64, retPc := retAddr, flags := stMem.flags, mem := stMem.mem }
        refine ⟨post, ?_, hRel.regs_eq .rax, hRel.regs_eq .rbx, hRel.regs_eq .rbp,
          hRel.regs_eq .r12, hRel.regs_eq .r13, hRel.regs_eq .r14, hRel.regs_eq .r15,
          by change stMem.rsp + 8#64 = _; rw [show stMem.rsp = (stSql.regs.rsp).toBitVec from hRel.regs_eq .rsp],
          rfl, hRel.mem_eq⟩
        simp only [execMemLoop, hfind, hRel.rspDirty_ok, hRel.stack_empty, hRel.stackAlloc_0,
          hRel.fault_ok, Bool.cond_false, post]
      · cases hExec
  | succ fuel ih =>
      intro cfOfDirty stSql stSqlFin stMem retAddr hReach hRel hSafe hExec
      obtain ⟨op, nextPc, succs, hlk, hCfSafe, hSuc⟩ := cfgReach_safe_of_explore hCfg _ hReach
      obtain ⟨sz, _, hnxt, hdec⟩ := decodeAllSqlInsts_lookup_sound _ _ _ _ _ hDecSql _ _ _ hlk
      obtain ⟨hNoRsp, hShOk, hRetC3, mi, hmi, hfind⟩ := instsMatchMemProg_findInstr (codeMapOfList bs) sqlInsts memProg hMatch _ _ _ hlk
      unfold execX86Sql at hExec
      by_cases hRet : (codeMapOfList bs stSql.rip == some 0xC3) = true
      · simp only [hRet, ↓reduceIte, Option.some.injEq] at hExec
        subst hExec
        have hRetEq : codeMapOfList bs stSql.rip = some 0xC3 := eq_of_beq hRet
        have hOpRet : op = .ret := by
          unfold decodeX86Sql at hdec
          rw [hRetEq] at hdec
          cases hdec; rfl
        subst hOpRet
        simp only [sqlOpToMemInstr, Option.some.injEq] at hmi; subst hmi
        let post : MemAbiPostState :=
          { rax := stMem.rax, rbx := stMem.rbx, rbp := stMem.rbp,
            r12 := stMem.r12, r13 := stMem.r13, r14 := stMem.r14, r15 := stMem.r15,
            rsp := stMem.rsp + 8#64, retPc := retAddr, flags := stMem.flags, mem := stMem.mem }
        refine ⟨post, ?_, hRel.regs_eq .rax, hRel.regs_eq .rbx, hRel.regs_eq .rbp,
          hRel.regs_eq .r12, hRel.regs_eq .r13, hRel.regs_eq .r14, hRel.regs_eq .r15,
          by change stMem.rsp + 8#64 = _; rw [show stMem.rsp = (stSql.regs.rsp).toBitVec from hRel.regs_eq .rsp],
          rfl, hRel.mem_eq⟩
        simp only [execMemLoop, hfind, hRel.rspDirty_ok, hRel.stack_empty, hRel.stackAlloc_0,
          hRel.fault_ok, Bool.cond_false, post]
      · have hRetF : (codeMapOfList bs stSql.rip == some 0xC3) = false := by
          cases h : (codeMapOfList bs stSql.rip == some 0xC3)
          · rfl
          · exact absurd h hRet
        simp only [hRetF, Bool.false_eq_true, ↓reduceIte, stepX86Sql, hdec] at hExec
        cases hStep : execSqlOp stSql op sz with
        | none => rw [hStep] at hExec; cases hExec
        | some stSql1 =>
            rw [hStep] at hExec
            unfold SqlTraceMemSafe at hSafe
            simp only [hRetF, Bool.false_eq_true, ↓reduceIte, hdec, hStep] at hSafe
            rcases hSafe with ⟨hAuth, hSafe1⟩
            cases hCtrl : isControlOp op with
            | false =>
                rw [hnxt] at hmi
                obtain ⟨stMem1, hMemStep, hRel1, hRip1, hRd1, hWr1⟩ :=
                  execSqlOp_simulates_execMemInstr hRel hCtrl hNoRsp hShOk hCfSafe hAuth hmi hStep
                have hMiNotCtrl : (match mi with | .ret | .jmp _ | .jcc _ _ => true | _ => false) = false := by
                  cases op <;> simp [isControlOp] at hCtrl <;> simp [sqlOpToMemInstr] at hmi <;> subst hmi <;> rfl
                have hNextIn : nextPc ∈ succs := by
                  cases op <;> simp [isControlOp] at hCtrl <;> simp [opSuccessors] at hSuc <;> subst hSuc <;> exact List.mem_cons_self ..
                have hReach1 : CfgReach sqlInsts (stSql1.rip, nextCfDirty op cfOfDirty) := by
                  rw [hRip1, ← hnxt]
                  exact CfgReach.step hReach hlk hSuc hNextIn
                rw [← hRd1, ← hWr1] at hSafe1
                obtain ⟨post, hLoop1, hPost⟩ := ih (nextCfDirty op cfOfDirty) stSql1 stSqlFin stMem1 retAddr hReach1 hRel1 hSafe1 hExec
                refine ⟨post, ?_, hPost⟩
                conv => lhs; unfold execMemLoop
                rw [hfind]
                cases mi with
                | ret | jmp _ | jcc _ _ => simp at hMiNotCtrl
                | _ =>
                    dsimp only
                    rw [hMemStep, hnxt, ← hRip1]
                    exact hLoop1
            | true =>
                cases op with
                | ret =>
                    exfalso
                    have hc3 := hRetC3 rfl
                    rw [hc3] at hRetF
                    simp at hRetF
                | jmpRel32 rel =>
                    have hSucOrig := hSuc
                    simp only [sqlOpToMemInstr, opSuccessors] at hmi hSuc
                    cases hRes : resolveRelTarget nextPc rel with
                    | none => rw [hRes] at hmi; cases hmi
                    | some tgt =>
                        rw [hRes] at hmi hSuc
                        cases hmi; cases hSuc
                        have hTgtEq : ((stSql.rip + sz : Nat) : Int) + rel = (tgt : Int) := by
                          rw [← hnxt]; exact resolveRelTarget_eq_some hRes
                        have hStep1 : stSql1 = { stSql with rip := tgt } := by
                          unfold execSqlOp at hStep
                          dsimp only at hStep
                          rw [hTgtEq] at hStep
                          simp only [Int.natCast_nonneg, ↓reduceIte, Option.some.injEq] at hStep
                          exact hStep.symm
                        subst hStep1
                        have hReach1 : CfgReach sqlInsts (tgt, nextCfDirty (.jmpRel32 rel) cfOfDirty) :=
                          CfgReach.step hReach hlk hSucOrig (List.mem_cons_self ..)
                        have hRel1 : SqlMemStateRel (nextCfDirty (.jmpRel32 rel) cfOfDirty) { stSql with rip := tgt } stMem :=
                          ⟨hRel.regs_eq, hRel.zf_eq, hRel.sf_eq, hRel.cfOf_clean, hRel.mem_eq,
                           hRel.rspDirty_ok, hRel.stack_empty, hRel.stackAlloc_0, hRel.fault_ok⟩
                        obtain ⟨post, hLoop1, hPost⟩ := ih _ { stSql with rip := tgt } stSqlFin stMem retAddr hReach1 hRel1 hSafe1 hExec
                        refine ⟨post, ?_, hPost⟩
                        conv => lhs; unfold execMemLoop
                        rw [hfind]; exact hLoop1
                | jccRel32 c rel =>
                    have hSucOrig := hSuc
                    simp only [sqlOpToMemInstr, opSuccessors] at hmi hSuc
                    cases hRes : resolveRelTarget nextPc rel with
                    | none => rw [hRes] at hmi; cases hmi
                    | some tgt =>
                        rw [hRes] at hmi hSuc
                        cases hmi; cases hSuc
                        have hEval := sql_evalCond_sim hRel c (fun hd => by simpa [opReadsCfOrOf] using hCfSafe hd)
                        cases hCond : c.eval stSql.flags with
                        | true =>
                            have hTgtEq : ((stSql.rip + sz : Nat) : Int) + rel = (tgt : Int) := by
                              rw [← hnxt]; exact resolveRelTarget_eq_some hRes
                            have hStep1 : stSql1 = { stSql with rip := tgt } := by
                              unfold execSqlOp at hStep
                              dsimp only at hStep
                              rw [hCond, hTgtEq] at hStep
                              simp only [↓reduceIte, Int.natCast_nonneg, Option.some.injEq] at hStep
                              exact hStep.symm
                            subst hStep1
                            have hReach1 : CfgReach sqlInsts (tgt, nextCfDirty (.jccRel32 c rel) cfOfDirty) :=
                              CfgReach.step hReach hlk hSucOrig (by simp)
                            have hRel1 : SqlMemStateRel (nextCfDirty (.jccRel32 c rel) cfOfDirty) { stSql with rip := tgt } stMem :=
                              ⟨hRel.regs_eq, hRel.zf_eq, hRel.sf_eq, hRel.cfOf_clean, hRel.mem_eq,
                               hRel.rspDirty_ok, hRel.stack_empty, hRel.stackAlloc_0, hRel.fault_ok⟩
                            obtain ⟨post, hLoop1, hPost⟩ := ih _ { stSql with rip := tgt } stSqlFin stMem retAddr hReach1 hRel1 hSafe1 hExec
                            refine ⟨post, ?_, hPost⟩
                            conv => lhs; unfold execMemLoop
                            rw [hfind]; dsimp only; rw [hEval, hCond]; exact hLoop1
                        | false =>
                            have hStep1 : stSql1 = { stSql with rip := nextPc } := by
                              unfold execSqlOp at hStep
                              dsimp only at hStep
                              rw [hCond, ← hnxt] at hStep
                              simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
                              exact hStep.symm
                            subst hStep1
                            have hReach1 : CfgReach sqlInsts (nextPc, nextCfDirty (.jccRel32 c rel) cfOfDirty) :=
                              CfgReach.step hReach hlk hSucOrig (List.mem_cons_self ..)
                            have hRel1 : SqlMemStateRel (nextCfDirty (.jccRel32 c rel) cfOfDirty) { stSql with rip := nextPc } stMem :=
                              ⟨hRel.regs_eq, hRel.zf_eq, hRel.sf_eq, hRel.cfOf_clean, hRel.mem_eq,
                               hRel.rspDirty_ok, hRel.stack_empty, hRel.stackAlloc_0, hRel.fault_ok⟩
                            obtain ⟨post, hLoop1, hPost⟩ := ih _ { stSql with rip := nextPc } stSqlFin stMem retAddr hReach1 hRel1 hSafe1 hExec
                            refine ⟨post, ?_, hPost⟩
                            conv => lhs; unfold execMemLoop
                            rw [hfind]; dsimp only; rw [hEval, hCond]; exact hLoop1
                | _ => simp [isControlOp] at hCtrl

/-- Build a shared `X86_64MemSem.MemAbiInitState` from an `X86SqlState` (at `rip = 0`)
    plus arbitrary caller `retAddr` and `readable` slice frame. -/
def memAbiInitOfSqlState (stSql : X86SqlState) (retAddr : BitVec 64)
    (readable : List MemRange) : MemAbiInitState where
  rdi      := stSql.regs.rdi.toBitVec
  rsi      := stSql.regs.rsi.toBitVec
  rdx      := stSql.regs.rdx.toBitVec
  rcx      := stSql.regs.rcx.toBitVec
  rax0     := stSql.regs.rax.toBitVec
  r8_0     := stSql.regs.r8.toBitVec
  r9_0     := stSql.regs.r9.toBitVec
  r10_0    := stSql.regs.r10.toBitVec
  r11_0    := stSql.regs.r11.toBitVec
  rbx0     := stSql.regs.rbx.toBitVec
  rbp0     := stSql.regs.rbp.toBitVec
  r12_0    := stSql.regs.r12.toBitVec
  r13_0    := stSql.regs.r13.toBitVec
  r14_0    := stSql.regs.r14.toBitVec
  r15_0    := stSql.regs.r15.toBitVec
  rsp0     := stSql.regs.rsp.toBitVec
  retAddr  := retAddr
  zf0      := some stSql.flags.zf
  sf0      := some stSql.flags.sf
  of0      := some stSql.flags.of
  cf0      := some stSql.flags.cf
  mem0     := fun a => stSql.mem a.toNat
  readable := readable

private theorem initMemStateFromAbi_rel (stSql : X86SqlState) (retAddr : BitVec 64)
    (readable writable : List MemRange) :
    SqlMemStateRel false stSql (initMemStateFromAbi writable (memAbiInitOfSqlState stSql retAddr readable)) := by
  refine ⟨fun r => by cases r <;> rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩

/-- **Top-Level Multi-Step Simulation Theorem (`execX86Sql_simulates_execX86MemAbi`)**:
    For ANY x86-64 byte image `bs` verified by `verifySqlMemSimImage bs = true`, ANY `stSql0`
    at `rip = 0`, ANY `retAddr`, ANY `readable`/`writable` frames, and ANY authorized execution
    `execX86Sql fuel (codeMapOfList bs) stSql0 = some stSqlFin`:
    `X86_64MemSem.execX86MemAbi bs writable (fuel + 1) (memAbiInitOfSqlState stSql0 retAddr readable)`
    halts cleanly with `some post` matching `stSqlFin` bit-for-bit on `RAX`, ALL 6 System V
    callee-saved GPRs, balanced `RSP' = RSP + 8`, `retPc = retAddr`, exact memory across all
    `2^64` addresses, AND universal caller-memory frame preservation! -/
theorem execX86Sql_simulates_execX86MemAbi
    (bs : List UInt8) (hVer : verifySqlMemSimImage bs = true)
    (fuel : Nat) (stSql0 stSqlFin : X86SqlState) (hRip0 : stSql0.rip = 0)
    (retAddr : BitVec 64) (readable writable : List MemRange)
    (hSafe : SqlTraceMemSafe (codeMapOfList bs) readable writable fuel stSql0)
    (hExec : execX86Sql fuel (codeMapOfList bs) stSql0 = some stSqlFin) :
    let init := memAbiInitOfSqlState stSql0 retAddr readable
    ∃ post,
      execX86MemAbi bs writable (fuel + 1) init = some post ∧
      post.rax = stSqlFin.regs.rax.toBitVec ∧
      post.rbx = stSqlFin.regs.rbx.toBitVec ∧
      post.rbp = stSqlFin.regs.rbp.toBitVec ∧
      post.r12 = stSqlFin.regs.r12.toBitVec ∧
      post.r13 = stSqlFin.regs.r13.toBitVec ∧
      post.r14 = stSqlFin.regs.r14.toBitVec ∧
      post.r15 = stSqlFin.regs.r15.toBitVec ∧
      post.rsp = stSqlFin.regs.rsp.toBitVec + 8#64 ∧
      post.retPc = retAddr ∧
      (∀ a : BitVec 64, post.mem a = stSqlFin.mem a.toNat) ∧
      memFramePreserved init.mem0 post.mem writable := by
  unfold verifySqlMemSimImage at hVer
  cases hDecSql : decodeAllSqlInsts (codeMapOfList bs) bs.length (bs.length + 1) 0 with
  | none => rw [hDecSql] at hVer; cases hVer
  | some sqlInsts =>
      cases hDecMem : X86_64MemSem.decodeProgram bs with
      | none => rw [hDecSql, hDecMem] at hVer; cases hVer
      | some memProg =>
          rw [hDecSql, hDecMem] at hVer
          simp only [Bool.and_eq_true] at hVer
          rcases hVer with ⟨hMatch, hCfg⟩
          let init := memAbiInitOfSqlState stSql0 retAddr readable
          have hRel0 := initMemStateFromAbi_rel stSql0 retAddr readable writable
          have hReach0 : CfgReach sqlInsts (stSql0.rip, false) := by rw [hRip0]; exact .init
          obtain ⟨post, hLoop, hRax, hRbx, hRbp, hR12, hR13, hR14, hR15, hRsp, hRet, hMem⟩ :=
            execMemLoop_of_execX86Sql hDecSql hMatch hCfg fuel false stSql0 stSqlFin
              (initMemStateFromAbi writable init) retAddr hReach0 hRel0 hSafe hExec
          have hAbi : execX86MemAbi bs writable (fuel + 1) init = some post := by
            simp only [execX86MemAbi, hDecMem, execDecodedMemAbi]
            rw [← hRip0]
            exact hLoop
          exact ⟨post, hAbi, hRax, hRbx, hRbp, hR12, hR13, hR14, hR15, hRsp, hRet, hMem,
                 execX86MemAbi_frame_preserved hAbi⟩

/-! ============================================================================
    SECTION 5: All 3 Verbatim Shipped SQLite Images Corollaries & Negative Controls
    ============================================================================ -/

/-- **Verbatim `sql_btree_bsearch_x86` (`86 B`) Multi-Step Simulation into `X86_64MemSem.execX86MemAbi`**. -/
theorem sqlBtreeBsearch_x86_simulates_execX86MemAbi
    (fuel : Nat) (stSql0 stSqlFin : X86SqlState) (hRip0 : stSql0.rip = 0)
    (retAddr : BitVec 64) (readable : List MemRange)
    (hSafe : SqlTraceMemSafe (codeMapOfList sqlBtreeBsearchX86Bytes) readable [] fuel stSql0)
    (hExec : execX86Sql fuel (codeMapOfList sqlBtreeBsearchX86Bytes) stSql0 = some stSqlFin) :
    let init := memAbiInitOfSqlState stSql0 retAddr readable
    ∃ post,
      execX86MemAbi sqlBtreeBsearchX86Bytes [] (fuel + 1) init = some post ∧
      post.rax = stSqlFin.regs.rax.toBitVec ∧
      post.rbx = stSqlFin.regs.rbx.toBitVec ∧
      post.rbp = stSqlFin.regs.rbp.toBitVec ∧
      post.r12 = stSqlFin.regs.r12.toBitVec ∧
      post.r13 = stSqlFin.regs.r13.toBitVec ∧
      post.r14 = stSqlFin.regs.r14.toBitVec ∧
      post.r15 = stSqlFin.regs.r15.toBitVec ∧
      post.rsp = stSqlFin.regs.rsp.toBitVec + 8#64 ∧
      post.retPc = retAddr ∧
      (∀ a : BitVec 64, post.mem a = stSqlFin.mem a.toNat) ∧
      memFramePreserved init.mem0 post.mem [] :=
  execX86Sql_simulates_execX86MemAbi sqlBtreeBsearchX86Bytes
    sql_three_images_decode_and_cfg_sim_verified.1
    fuel stSql0 stSqlFin hRip0 retAddr readable [] hSafe hExec

/-- **Verbatim `sql_wal_checksum_x86` (`150 B`) Multi-Step Simulation into `X86_64MemSem.execX86MemAbi`**. -/
theorem sqlWalChecksum_x86_simulates_execX86MemAbi
    (fuel : Nat) (stSql0 stSqlFin : X86SqlState) (hRip0 : stSql0.rip = 0)
    (retAddr : BitVec 64) (readable writable : List MemRange)
    (hSafe : SqlTraceMemSafe (codeMapOfList sqlWalChecksumX86Bytes) readable writable fuel stSql0)
    (hExec : execX86Sql fuel (codeMapOfList sqlWalChecksumX86Bytes) stSql0 = some stSqlFin) :
    let init := memAbiInitOfSqlState stSql0 retAddr readable
    ∃ post,
      execX86MemAbi sqlWalChecksumX86Bytes writable (fuel + 1) init = some post ∧
      post.rax = stSqlFin.regs.rax.toBitVec ∧
      post.rbx = stSqlFin.regs.rbx.toBitVec ∧
      post.rbp = stSqlFin.regs.rbp.toBitVec ∧
      post.r12 = stSqlFin.regs.r12.toBitVec ∧
      post.r13 = stSqlFin.regs.r13.toBitVec ∧
      post.r14 = stSqlFin.regs.r14.toBitVec ∧
      post.r15 = stSqlFin.regs.r15.toBitVec ∧
      post.rsp = stSqlFin.regs.rsp.toBitVec + 8#64 ∧
      post.retPc = retAddr ∧
      (∀ a : BitVec 64, post.mem a = stSqlFin.mem a.toNat) ∧
      memFramePreserved init.mem0 post.mem writable :=
  execX86Sql_simulates_execX86MemAbi sqlWalChecksumX86Bytes
    sql_three_images_decode_and_cfg_sim_verified.2.1
    fuel stSql0 stSqlFin hRip0 retAddr readable writable hSafe hExec

/-- **Verbatim `sql_varint_batch_x86` (`163 B`) Multi-Step Simulation into `X86_64MemSem.execX86MemAbi`**. -/
theorem sqlVarintBatch_x86_simulates_execX86MemAbi
    (fuel : Nat) (stSql0 stSqlFin : X86SqlState) (hRip0 : stSql0.rip = 0)
    (retAddr : BitVec 64) (readable writable : List MemRange)
    (hSafe : SqlTraceMemSafe (codeMapOfList sqlVarintBatchX86Bytes) readable writable fuel stSql0)
    (hExec : execX86Sql fuel (codeMapOfList sqlVarintBatchX86Bytes) stSql0 = some stSqlFin) :
    let init := memAbiInitOfSqlState stSql0 retAddr readable
    ∃ post,
      execX86MemAbi sqlVarintBatchX86Bytes writable (fuel + 1) init = some post ∧
      post.rax = stSqlFin.regs.rax.toBitVec ∧
      post.rbx = stSqlFin.regs.rbx.toBitVec ∧
      post.rbp = stSqlFin.regs.rbp.toBitVec ∧
      post.r12 = stSqlFin.regs.r12.toBitVec ∧
      post.r13 = stSqlFin.regs.r13.toBitVec ∧
      post.r14 = stSqlFin.regs.r14.toBitVec ∧
      post.r15 = stSqlFin.regs.r15.toBitVec ∧
      post.rsp = stSqlFin.regs.rsp.toBitVec + 8#64 ∧
      post.retPc = retAddr ∧
      (∀ a : BitVec 64, post.mem a = stSqlFin.mem a.toNat) ∧
      memFramePreserved init.mem0 post.mem writable :=
  execX86Sql_simulates_execX86MemAbi sqlVarintBatchX86Bytes
    sql_three_images_decode_and_cfg_sim_verified.2.2
    fuel stSql0 stSqlFin hRip0 retAddr readable writable hSafe hExec

/-! ### Constructive End-to-End `X86_64MemSem.execX86MemAbi` Witnesses on All 3 Shipped Images -/

private def btreeWitnessMem : Mem :=
  let m0 := writeU64 emptyMem 0x1000#64 10#64
  let m1 := writeU64 m0 0x1008#64 20#64
  let m2 := writeU64 m1 0x1010#64 30#64
  writeU64 m2 0x1018#64 40#64

private def walWitnessMem : Mem :=
  let m0 := writeU32 emptyMem 0x2000#64 0x11223344#32
  writeU32 m0 0x2004#64 0x55667788#32

private def varintWitnessMem : Mem :=
  let m0 := writeU8 emptyMem 0x3000#64 0x81
  let m1 := writeU8 m0 0x3001#64 0x00
  writeU8 m1 0x3002#64 0x2A

/-- Constructive end-to-end `X86_64MemSem.execX86MemAbi` non-vacuity witnesses directly on all 3
    verbatim shipped SQLite binaries (`86 B`, `150 B`, `163 B`). -/
theorem sql_three_images_execX86MemAbi_witnesses :
    ((execX86MemAbi sqlBtreeBsearchX86Bytes [] 128
        (defaultMemAbiInit 0x1000#64 4#64 30#64 0#64 btreeWitnessMem [(0x1000#64, 32#64)])).map
        MemAbiPostState.rax = some 2#64) ∧
    ((execX86MemAbi sqlWalChecksumX86Bytes [(0x2100#64, 8#64)] 128
        { defaultMemAbiInit 0x2000#64 1#64 0#64 0#64 walWitnessMem [(0x2000#64, 8#64)] with
          r8_0 := 0x2100#64 }).map
        (fun p => (readU32 p.mem 0x2100#64, readU32 p.mem 0x2104#64)) =
        some (0x11223344#32, 0x6688AACC#32)) ∧
    ((execX86MemAbi sqlVarintBatchX86Bytes [(0x3100#64, 16#64)] 128
        (defaultMemAbiInit 0x3000#64 3#64 0x3100#64 2#64 varintWitnessMem [(0x3000#64, 3#64)])).map
        (fun p => (p.rax, readU64 p.mem 0x3100#64, readU64 p.mem 0x3108#64)) =
        some (2#64, 128#64, 42#64)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### Fail-Closed Negative Controls -/

/-- Negative Control 1: `shr rax, 1; jb +0; ret` is REJECTED by `verifySqlMemSimImage`. -/
theorem neg_shift_into_jb_sim_rejected :
    verifySqlMemSimImage negShiftIntoJbBytes = false := by
  decide +kernel

/-- Negative Control 2: `shl rax, 7; jl +0; ret` (reading Intel-SDM-poisoned `OF` after shift-by-7!)
    is REJECTED by `verifySqlMemSimImage` (`= false`) AND fails closed in `execX86MemAbi` (`= none`)! -/
def negShiftIntoJlBytes : List UInt8 :=
  [0x48, 0xC1, 0xE0, 0x07, 0x0F, 0x8C, 0x00, 0x00, 0x00, 0x00, 0xC3]

theorem neg_shift_into_jl_sim_rejected :
    verifySqlMemSimImage negShiftIntoJlBytes = false ∧
    execX86MemAbi negShiftIntoJlBytes [] 16 (defaultMemAbiInit 1#64 0#64 0#64 0#64) = none := by
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- Negative Control 3: 1-byte tamper in `sqlBtreeBsearchX86Bytes` (`0x48 -> 0xF4` HLT)
    causes strict fail-closed rejection (`verifySqlMemSimImage = false` and `decodeProgram = none`). -/
def negTamperedSqlBtreeBytes : List UInt8 :=
  sqlBtreeBsearchX86Bytes.set 2 0xF4

theorem neg_tampered_sql_byte_rejected :
    verifySqlMemSimImage negTamperedSqlBtreeBytes = false ∧
    X86_64MemSem.decodeProgram negTamperedSqlBtreeBytes = none := by
  exact ⟨by decide +kernel, by decide +kernel⟩

end NobleSqliteX86MemSemSimProof

#print axioms NobleSqliteX86MemSemSimProof.sql_three_images_decode_and_cfg_sim_verified
#print axioms NobleSqliteX86MemSemSimProof.sql_addFlags32_eq_x86MemSem
#print axioms NobleSqliteX86MemSemSimProof.sql_logicFlags32_eq_x86MemSem
#print axioms NobleSqliteX86MemSemSimProof.execSqlOp_simulates_execMemInstr
#print axioms NobleSqliteX86MemSemSimProof.execX86Sql_simulates_execX86MemAbi
#print axioms NobleSqliteX86MemSemSimProof.sqlBtreeBsearch_x86_simulates_execX86MemAbi
#print axioms NobleSqliteX86MemSemSimProof.sqlWalChecksum_x86_simulates_execX86MemAbi
#print axioms NobleSqliteX86MemSemSimProof.sqlVarintBatch_x86_simulates_execX86MemAbi
#print axioms NobleSqliteX86MemSemSimProof.sql_three_images_execX86MemAbi_witnesses
#print axioms NobleSqliteX86MemSemSimProof.neg_shift_into_jb_sim_rejected
#print axioms NobleSqliteX86MemSemSimProof.neg_shift_into_jl_sim_rejected
#print axioms NobleSqliteX86MemSemSimProof.neg_tampered_sql_byte_rejected
