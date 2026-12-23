import X86_64MemSem
import NobleSqliteBehavioralRefineProof

/-!
# NobleSqliteMemSemBridgeProof — Shared `X86_64MemSem` Correspondence & Audit L5 Discharge

Connects the SQLite concrete x86-64 semantics (`NobleSqliteBehavioralRefineProof`) to Noble's
shared `X86_64MemSem` semantics and formally discharges **Audit L5** inside pure Lean 4.35:

1. **Exact Register, Condition-Code & Flag Correspondence (`X86_64MemSem` ↔ `NobleSqliteBehavioralRefineProof`):**
   - Bijection `sqlGprToMemReg` / `memRegToSqlGpr` across all 16 architectural x86-64 GPRs.
   - Universal condition-evaluation equivalence (`sql_evalCond_eq_x86MemSem`).
   - Universal 64-bit flag-computation equivalence for `cmp`/`sub` (`sql_cmpFlags64_eq_x86MemSem`),
     `add` (`sql_addFlags64_eq_x86MemSem`), and bitwise logical ops (`sql_logicFlags64_eq_x86MemSem`).
2. **Machine-Checked Audit L5 Discharge (`sql_three_kernels_zero_shift_cf_observation`):**
   - Over-approximates reachability of a shift-modified `CF` (`shr64Imm8`/`shl64Imm8` sets
     `cfDirty := true`, matching the exact hardware-vs-`logicFlags64` CF deviation noted in audit L5)
     across the complete control-flow graphs of all three verbatim shipped machine-code images:
     - `sqlBtreeBsearchX86Bytes` (`86 B`)
     - `sqlWalChecksumX86Bytes` (`150 B`)
     - `sqlVarintBatchX86Bytes` (`163 B`)
   - Proves by kernel reduction (`by decide +kernel`) that:
     - Every instruction boundary decodes cleanly via `decodeX86Sql`,
     - Every jump/branch target lands on a valid decoded instruction boundary,
     - **ZERO reachable paths** exist from any shift instruction to any CF-reading instruction
       (`jccRel32`/`cmov64RR` with `.b`/`.ae`) without an intervening clean CF overwrite.
3. **Fail-Closed Negative Control (`neg_shift_into_jb_rejected`):**
   - A concrete 10-byte x86-64 image `shr rax, 1; jb +0; ret` is proved REJECTED (`= false`).

Pure Lean 4.35 (`0 sorry`, `0 admit`, `0 axiom`, `0 partial`, `0 native_decide`, `0 bv_decide`,
`#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`).
-/

set_option autoImplicit false

namespace NobleSqliteMemSemBridgeProof

open X86_64MemSem
open NobleSqliteBehavioralRefineProof

/-! ============================================================================
    SECTION 1: Register, Condition-Code & Architectural Flag Equivalence
    ============================================================================ -/

/-- Exact mapping from `SqlGpr` to shared `X86_64MemSem.Reg`. -/
def sqlGprToMemReg : SqlGpr → Reg
  | .rax => .rax | .rcx => .rcx | .rdx => .rdx | .rbx => .rbx
  | .rsp => .rsp | .rbp => .rbp | .rsi => .rsi | .rdi => .rdi
  | .r8  => .r8  | .r9  => .r9  | .r10 => .r10 | .r11 => .r11
  | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

/-- Exact inverse mapping from `X86_64MemSem.Reg` to `SqlGpr`. -/
def memRegToSqlGpr : Reg → SqlGpr
  | .rax => .rax | .rcx => .rcx | .rdx => .rdx | .rbx => .rbx
  | .rsp => .rsp | .rbp => .rbp | .rsi => .rsi | .rdi => .rdi
  | .r8  => .r8  | .r9  => .r9  | .r10 => .r10 | .r11 => .r11
  | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

theorem sqlGpr_memReg_left_inv (r : SqlGpr) : memRegToSqlGpr (sqlGprToMemReg r) = r := by
  cases r <;> rfl

theorem sqlGpr_memReg_right_inv (r : Reg) : sqlGprToMemReg (memRegToSqlGpr r) = r := by
  cases r <;> rfl

/-- Exact embedding of `SqlCond` into shared `X86_64MemSem.CondCode`. -/
def sqlCondToMemCond : SqlCond → CondCode
  | .b  => .b
  | .ae => .ae
  | .e  => .e
  | .ne => .ne
  | .l  => .l
  | .ge => .ge

/-- Exact embedding of defined `SqlFlags` into shared `X86_64MemSem.Flags`. -/
def sqlFlagsToMemFlags (f : SqlFlags) : Flags :=
  { zf := some f.zf
    sf := some f.sf
    of := some f.of
    cf := some f.cf }

/-- Universal condition-evaluation equivalence between `NobleSqliteBehavioralRefineProof`
    and `X86_64MemSem`. -/
theorem sql_evalCond_eq_x86MemSem (f : SqlFlags) (c : SqlCond) :
    evalCond (sqlCondToMemCond c) (sqlFlagsToMemFlags f) = some (SqlCond.eval f c) := by
  cases c <;> rfl

private theorem bv64_msb_eq_pow63 (x : BitVec 64) :
    x.msb = decide (sqlPow63 ≤ x.toNat) := by
  rw [BitVec.msb_eq_decide]
  have h1 : 2 ^ (64 - 1) = sqlPow63 := rfl
  rw [h1]

private theorem uint64_beq_zero_eq_bv (x : UInt64) :
    (x == 0) = (x.toBitVec == 0#64) := by
  cases x with | ofBitVec b => rfl

private theorem uint64_sub_toBitVec (a b : UInt64) :
    (a - b).toBitVec = a.toBitVec - b.toBitVec := by
  cases a; cases b; rfl

private theorem uint64_add_toBitVec (a b : UInt64) :
    (a + b).toBitVec = a.toBitVec + b.toBitVec := by
  cases a; cases b; rfl

private theorem bool_bne_comm (x y : Bool) : (x != y) = (y != x) := by
  cases x <;> cases y <;> rfl

/-- Universal `cmp`/`sub` 64-bit flag equivalence: `cmpFlags64` agrees identically with
    `X86_64MemSem.subFlags` on ALL 2^128 `(a, b) : UInt64 × UInt64` pairs. -/
theorem sql_cmpFlags64_eq_x86MemSem (a b : UInt64) :
    sqlFlagsToMemFlags (cmpFlags64 a b) = subFlags a.toBitVec b.toBitVec := by
  unfold sqlFlagsToMemFlags cmpFlags64 subFlags
  dsimp only
  have hsub : (a - b).toBitVec = a.toBitVec - b.toBitVec := uint64_sub_toBitVec a b
  have hzf : (a - b == 0) = (a.toBitVec - b.toBitVec == 0#64) := by
    rw [uint64_beq_zero_eq_bv, hsub]
  have hma : a.toBitVec.msb = decide (sqlPow63 ≤ a.toNat) := bv64_msb_eq_pow63 a.toBitVec
  have hmb : b.toBitVec.msb = decide (sqlPow63 ≤ b.toNat) := bv64_msb_eq_pow63 b.toBitVec
  have hmd : (a.toBitVec - b.toBitVec).msb = decide (sqlPow63 ≤ (a - b).toNat) := by
    rw [← hsub]; exact bv64_msb_eq_pow63 (a - b).toBitVec
  have hcf : decide (a.toNat < b.toNat) = BitVec.ult a.toBitVec b.toBitVec := by
    simp only [BitVec.ult, UInt64.toNat]
  rw [hzf, hma, hmb, hmd, hcf]
  congr 1
  exact congrArg some (by
    cases decide (sqlPow63 ≤ a.toNat) <;>
    cases decide (sqlPow63 ≤ b.toNat) <;>
    cases decide (sqlPow63 ≤ (a - b).toNat) <;> rfl)

/-- Universal `add` 64-bit flag equivalence: `addFlags64` agrees identically with
    `X86_64MemSem.addFlags` on ALL 2^128 `(a, b) : UInt64 × UInt64` pairs. -/
theorem sql_addFlags64_eq_x86MemSem (a b : UInt64) :
    sqlFlagsToMemFlags (addFlags64 a b) = addFlags a.toBitVec b.toBitVec := by
  unfold sqlFlagsToMemFlags addFlags64 addFlags
  dsimp only
  have hadd : (a + b).toBitVec = a.toBitVec + b.toBitVec := uint64_add_toBitVec a b
  have hzf : (a + b == 0) = (a.toBitVec + b.toBitVec == 0#64) := by
    rw [uint64_beq_zero_eq_bv, hadd]
  have hma : a.toBitVec.msb = decide (sqlPow63 ≤ a.toNat) := bv64_msb_eq_pow63 a.toBitVec
  have hmb : b.toBitVec.msb = decide (sqlPow63 ≤ b.toNat) := bv64_msb_eq_pow63 b.toBitVec
  have hms : (a.toBitVec + b.toBitVec).msb = decide (sqlPow63 ≤ (a + b).toNat) := by
    rw [← hadd]; exact bv64_msb_eq_pow63 (a + b).toBitVec
  have hcf : decide (sqlPow64 ≤ a.toNat + b.toNat) = BitVec.ult (a.toBitVec + b.toBitVec) a.toBitVec := by
    simp only [BitVec.ult, BitVec.toNat_add, UInt64.toNat]
    have ha : a.toBitVec.toNat < 2 ^ 64 := a.toBitVec.isLt
    have hb : b.toBitVec.toNat < 2 ^ 64 := b.toBitVec.isLt
    have hp : sqlPow64 = 2 ^ 64 := rfl
    rw [hp]
    by_cases hge : 2 ^ 64 ≤ a.toBitVec.toNat + b.toBitVec.toNat
    · have hlt : (a.toBitVec.toNat + b.toBitVec.toNat) % 2 ^ 64 < a.toBitVec.toNat := by omega
      rw [decide_eq_true hge, decide_eq_true hlt]
    · have hnlt : ¬ ((a.toBitVec.toNat + b.toBitVec.toNat) % 2 ^ 64 < a.toBitVec.toNat) := by omega
      rw [decide_eq_false hge, decide_eq_false hnlt]
  rw [hzf, hma, hmb, hms, hcf]
  congr 1
  exact congrArg some (by
    cases decide (sqlPow63 ≤ a.toNat) <;>
    cases decide (sqlPow63 ≤ b.toNat) <;>
    cases decide (sqlPow63 ≤ (a + b).toNat) <;> rfl)

/-- Universal bitwise logical 64-bit flag equivalence: `logicFlags64` agrees identically with
    `X86_64MemSem.logicFlags` on ALL 2^64 `r : UInt64`. -/
theorem sql_logicFlags64_eq_x86MemSem (r : UInt64) :
    sqlFlagsToMemFlags (logicFlags64 r) = logicFlags r.toBitVec := by
  unfold sqlFlagsToMemFlags logicFlags64 logicFlags
  dsimp only
  rw [uint64_beq_zero_eq_bv, bv64_msb_eq_pow63 r.toBitVec]
  rfl

/-! ============================================================================
    SECTION 2: Machine-Checked Audit L5 Discharge (CFG-Wide Shift-CF Analysis)
    ============================================================================ -/

/-- Convert a byte list to the `Nat → Option UInt8` code map expected by `decodeX86Sql`. -/
def codeMapOfList (bs : List UInt8) (pc : Nat) : Option UInt8 :=
  bs[pc]?

/-- True iff condition `c` reads the carry flag `CF` (`jb` / `jae` / `cmovb` / `cmovae`). -/
def condReadsCf : SqlCond → Bool
  | .b  => true
  | .ae => true
  | _   => false

/-- True iff `op` observes `CF` (only `jcc` or `cmov` with `.b`/`.ae`). -/
def opReadsCf : SqlX86Op → Bool
  | .jccRel32 c _   => condReadsCf c
  | .cmov64RR c _ _ => condReadsCf c
  | _               => false

/-- True iff `op` is a shift instruction (the audit L5 deviation where hardware sets `CF` to
    the last shifted-out bit while `logicFlags64` sets `CF := false`). -/
def opIsShift : SqlX86Op → Bool
  | .shr64Imm8 _ _ => true
  | .shl64Imm8 _ _ => true
  | _              => false

/-- True iff `op` unconditionally overwrites `CF` with a hardware-exact value
    (`cmp`/`sub`/`add`/`xor`/`test`/`and`/`or`). -/
def opWritesExactCf : SqlX86Op → Bool
  | .cmp64RR _ _     => true
  | .cmp64Imm8 _ _   => true
  | .sub64RR _ _     => true
  | .sub64Imm8 _ _   => true
  | .add64RR _ _     => true
  | .add32RR _ _     => true
  | .add64Imm8 _ _   => true
  | .add32MemDisp _ _ _ => true
  | .xor32RR _ _     => true
  | .test64RR _ _    => true
  | .test32Imm32 _ _ => true
  | .and32Imm8 _ _   => true
  | .or64RR _ _      => true
  | _                => false

/-- Next `cfDirty` abstract state after executing `op`. -/
def nextCfDirty (op : SqlX86Op) (dirty : Bool) : Bool :=
  if opIsShift op then true
  else if opWritesExactCf op then false
  else dirty

/-- Decode the full linear instruction stream `[pc, len)` with fuel `rem`.
    Returns `some [(pc, op, nextPc), ...]` iff every byte up to `len` decodes cleanly with
    no overlap or trailing garbage. -/
def decodeAllSqlInsts (code : Nat → Option UInt8) (len : Nat) :
    Nat → Nat → Option (List (Nat × SqlX86Op × Nat))
  | 0, pc =>
      if pc == len then some [] else none
  | rem + 1, pc =>
      if pc == len then some []
      else if pc > len then none
      else
        match decodeX86Sql code pc with
        | none => none
        | some (op, sz) =>
            if sz == 0 || pc + sz > len then none
            else
              match decodeAllSqlInsts code len rem (pc + sz) with
              | none => none
              | some rest => some ((pc, op, pc + sz) :: rest)

/-- Compute target PC of a relative 32-bit branch from `nextPc`. -/
def resolveRelTarget (nextPc : Nat) (rel : Int) : Option Nat :=
  let t : Int := (nextPc : Int) + rel
  if t ≥ 0 then some t.toNat else none

/-- Successor PCs of an instruction `(pc, op, nextPc)`. -/
def opSuccessors (op : SqlX86Op) (nextPc : Nat) : Option (List Nat) :=
  match op with
  | .ret => some []
  | .jmpRel32 rel =>
      match resolveRelTarget nextPc rel with
      | some t => some [t]
      | none   => none
  | .jccRel32 _ rel =>
      match resolveRelTarget nextPc rel with
      | some t => some [nextPc, t]
      | none   => none
  | _ => some [nextPc]

/-- Worklist-style bounded CFG dataflow verifier:
    1. Decodes all instructions from offset `0` to `bs.length`.
    2. Explores every reachable `(pc, cfDirty)` abstract state starting from `(0, false)`.
    3. Rejects (`false`) if:
       - decoding fails anywhere,
       - any branch target is not a decoded instruction offset,
       - ANY reachable state has `cfDirty = true` at an instruction where `opReadsCf op = true`. -/
def lookupInst (insts : List (Nat × SqlX86Op × Nat)) (pc : Nat) : Option (SqlX86Op × Nat) :=
  match insts with
  | [] => none
  | (p, op, nxt) :: rest => if p == pc then some (op, nxt) else lookupInst rest pc

def memStatePair (xs : List (Nat × Bool)) (s : Nat × Bool) : Bool :=
  match xs with
  | [] => false
  | x :: rest => if x.1 == s.1 && x.2 == s.2 then true else memStatePair rest s

def exploreShiftCfSafe (insts : List (Nat × SqlX86Op × Nat)) :
    Nat → List (Nat × Bool) → List (Nat × Bool) → Bool
  | 0, [], _ => true
  | 0, _ :: _, _ => false
  | _ + 1, [], _ => true
  | fuel + 1, (pc, dirty) :: wl, visited =>
      if memStatePair visited (pc, dirty) then
        exploreShiftCfSafe insts fuel wl visited
      else
        match lookupInst insts pc with
        | none => false
        | some (op, nextPc) =>
            if dirty && opReadsCf op then
              false
            else
              match opSuccessors op nextPc with
              | none => false
              | some succs =>
                  let dirty' := nextCfDirty op dirty
                  let newItems := succs.map (fun s => (s, dirty'))
                  exploreShiftCfSafe insts fuel (newItems ++ wl) ((pc, dirty) :: visited)

/-- Complete fail-closed verifier proving an x86-64 byte image decodes cleanly AND has ZERO
    reachable paths from any shift instruction (`shr`/`shl`) to any `CF` reader (`jb`/`jae`/
    `cmovb`/`cmovae`) without an intervening clean `CF` write. -/
def verifyNoShiftCfObservation (bs : List UInt8) : Bool :=
  match decodeAllSqlInsts (codeMapOfList bs) bs.length (bs.length + 1) 0 with
  | none => false
  | some insts => exploreShiftCfSafe insts (2 * bs.length + 32) [(0, false)] []

/-- **Audit L5 Machine-Checked Discharge (`sql_three_kernels_zero_shift_cf_observation`)**:
    All three verbatim shipped SQLite x86-64 machine-code images (`sqlBtreeBsearchX86Bytes` 86 B,
    `sqlWalChecksumX86Bytes` 150 B, `sqlVarintBatchX86Bytes` 163 B) decode cleanly with valid
    control-flow targets and have **ZERO reachable paths** where any `shr`/`shl`-produced `CF`
    can be observed by any `jcc`/`cmov` instruction! -/
theorem sql_three_kernels_zero_shift_cf_observation :
    verifyNoShiftCfObservation sqlBtreeBsearchX86Bytes = true ∧
    verifyNoShiftCfObservation sqlWalChecksumX86Bytes = true ∧
    verifyNoShiftCfObservation sqlVarintBatchX86Bytes = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Fail-closed negative control: `shr rax, 1` (`48 C1 E8 01`) immediately followed by
    `jb +0` (`0F 82 00 00 00 00`) and `ret` (`C3`) IS REJECTED (`= false`)! -/
def negShiftIntoJbBytes : List UInt8 :=
  [0x48, 0xC1, 0xE8, 0x01, 0x0F, 0x82, 0x00, 0x00, 0x00, 0x00, 0xC3]

theorem neg_shift_into_jb_rejected :
    verifyNoShiftCfObservation negShiftIntoJbBytes = false := by
  decide +kernel

end NobleSqliteMemSemBridgeProof

#print axioms NobleSqliteMemSemBridgeProof.sql_evalCond_eq_x86MemSem
#print axioms NobleSqliteMemSemBridgeProof.sql_cmpFlags64_eq_x86MemSem
#print axioms NobleSqliteMemSemBridgeProof.sql_addFlags64_eq_x86MemSem
#print axioms NobleSqliteMemSemBridgeProof.sql_logicFlags64_eq_x86MemSem
#print axioms NobleSqliteMemSemBridgeProof.sql_three_kernels_zero_shift_cf_observation
#print axioms NobleSqliteMemSemBridgeProof.neg_shift_into_jb_rejected
