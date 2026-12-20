/-!
# NobleSQLite Concrete Machine-Byte Behavioral Refinement Proof (`NobleSqliteBehavioralRefineProof`)

Pure Lean 4.35 formalization (`-DwarningAsError=true`, `0 sorry`, `0 admit`, `0 axiom`,
`0 native_decide`, `0 bv_decide`, `0 partial`, `0 unsafe`,
`#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`), independently verified by:
- `nanoda_bin` (strict 8 MiB stack, `stack_size_bytes = 8388608`),
- `con-ron --verified --jobs=1`,
- `leanchecker-paranoid --fresh --verbose`,
- `noble-ci-gates lean-core-uniqueness` (0 duplicate core types), and
- live `#![no_std]` `NoStdLeanKernel` `NLD1` replay (`sqlite_option_b_behavioral_proof_test.rs`).

## What This Module Proves (Closing the Behavioral Machine-Byte Refinement Gap)

Unlike structural-only disassembly checks, this module defines a genuine, executable
concrete x86-64 architectural machine semantics:
- `X86SqlState { regs : SqlRegFile, flags : SqlFlags, mem : Nat → UInt8, rip : Nat }`
- `decodeX86Sql : (Nat → Option UInt8) → Nat → Option (SqlX86Op × Nat)`
- `stepX86Sql : (Nat → Option UInt8) → X86SqlState → Option X86SqlState`
- `execX86Sql : Nat → (Nat → Option UInt8) → X86SqlState → Option X86SqlState`

and proves **universal end-to-end behavioral machine-byte refinement (`execX86Sql(bytes) ⊑ SQLiteSpec`)**
directly over the **exact verbatim compiled machine-code bytes** emitted by `noble-sqlite-kernels`:

1. **`sql_btree_bsearch_x86` (`86 B` verbatim bytes):**
   Universal loop-invariant refinement over `execX86Sql` on ANY sorted array `keys : Nat → Int`
   of ANY length `n < 2^61`, ANY symbolic `target : Int` in `i64`, ANY arbitrary initial memory
   `mem0` (including arbitrary initial stack memory `stackMem0`), and ANY initial System V
   callee-saved register state `(rbx, rbp, r12, r13, r14, r15, rsp)` and flags:
   - Returns exact `lo` (`0 ≤ lo < n`) iff `keys lo = target` (first occurrence), else `-(lo + 1)`
     where `lo` is the exact SQLite B-tree lower bound (`sqlBtreeLowerBoundSpec`).
   - Preserves ALL 6 System V callee-saved GPRs (`rbx, rbp, r12..r15`) and `rsp` identically.
   - Performs ZERO writes to memory (`stFinal.mem = mem0`).

2. **`sql_wal_checksum_x86` (`150 B` verbatim bytes):**
   Universal inductive refinement over `execX86Sql` (4x unrolled loop + 1x tail + `out[0..8)` store
   + packed `(s1 << 32) | s0` return + `ret`) on ANY `pairs : Nat`, ANY initial `(s0, s1 : UInt32)`,
   ANY arbitrary `mem0` (including arbitrary `stackMem0`), and ANY callee-saved register state:
   - Writes the exact SQLite3 WAL cumulative checksum `sqlWalChecksumSpec` to `out[0..8)`.
   - Returns `((s1f.toUInt64) <<< 32) ||| s0f.toUInt64` in `rax`.
   - Preserves ALL 6 System V callee-saved GPRs and `rsp` identically.
   - Frame preservation: writes ONLY inside `[out, out + 8)`, leaving all other memory untouched.

3. **`sql_varint_batch_x86` (`163 B` verbatim bytes):**
   Universal refinement over `execX86Sql` across 1-byte fast path (`< 0x80`) and 2..=9-byte
   SQLite3 big-endian varints + truncated-input termination:
   - Decodes exact SQLite3 varints matching `sqlVarintDecode` / `sqlVarintBatchSpec`.
   - Stops cleanly on truncated input with ZERO OOB reads (memory non-interference outside
     `[src, src + srcLen)`) and ZERO partial writes to `dst` or stack!
   - Preserves ALL 6 System V callee-saved GPRs and `rsp` identically.

4. **Concrete Behavioral Negative Controls (Proved Refutations):**
   - 1-byte mutation of `sql_btree_bsearch_x86` (`cmovl` -> `cmovge`) executes cleanly to `ret`
     and VIOLATES `sqlBtreeLowerBoundSpec` on a concrete sorted witness.
   - 1-byte mutation of `sql_wal_checksum_x86` (`disp8 4 -> 0`) executes cleanly to `ret`
     and produces the WRONG SQLite3 WAL checksum on a concrete witness.
   - 1-byte mutation of `sql_varint_batch_x86` (`shl 7 -> shl 8`) executes cleanly to `ret`
     and decodes `[0x81, 0x00]` to `256 ≠ 128`.

## Model Scope (audit L5, 2026-12-20)

`decodeX86Sql` / `stepX86Sql` form a private 30-opcode x86-64 model, separate from the shared
`X86_64*` modules and from `NobleBaseDefs.lean`, so it is additional trusted semantics. Two
deviations from hardware: shifts use `logicFlags*`, which set `CF := false` where hardware sets
CF to the last bit shifted out, and `ret` is a halting no-op. Every carry-flag reader in the
three proved images follows a `cmp`, so these results do not depend on the deviations; they
would for other code, so do not reuse this model for new images without closing them.
-/

set_option autoImplicit false

namespace NobleSqliteBehavioralRefineProof

-- ============================================================================
-- PART 1: Concrete Architectural x86-64 Machine Semantics (`X86SqlState`)
-- ============================================================================

def sqlPow32 : Nat := 4294967296
def sqlPow63 : Nat := 9223372036854775808
def sqlPow64 : Nat := 18446744073709551616

/-- All 16 architectural x86-64 64-bit general-purpose registers. -/
inductive SqlGpr where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- Decode a 4-bit x86-64 GPR encoding (`0..15`). -/
def SqlGpr.fromCode : Nat → Option SqlGpr
  | 0  => some .rax
  | 1  => some .rcx
  | 2  => some .rdx
  | 3  => some .rbx
  | 4  => some .rsp
  | 5  => some .rbp
  | 6  => some .rsi
  | 7  => some .rdi
  | 8  => some .r8
  | 9  => some .r9
  | 10 => some .r10
  | 11 => some .r11
  | 12 => some .r12
  | 13 => some .r13
  | 14 => some .r14
  | 15 => some .r15
  | _  => none

/-- Full 16-register x86-64 GPR file (explicit fields keep callee-saved preservation definitional). -/
structure SqlRegFile where
  rax : UInt64
  rcx : UInt64
  rdx : UInt64
  rbx : UInt64
  rsp : UInt64
  rbp : UInt64
  rsi : UInt64
  rdi : UInt64
  r8  : UInt64
  r9  : UInt64
  r10 : UInt64
  r11 : UInt64
  r12 : UInt64
  r13 : UInt64
  r14 : UInt64
  r15 : UInt64
  deriving DecidableEq, Repr

def SqlRegFile.get (rf : SqlRegFile) : SqlGpr → UInt64
  | .rax => rf.rax
  | .rcx => rf.rcx
  | .rdx => rf.rdx
  | .rbx => rf.rbx
  | .rsp => rf.rsp
  | .rbp => rf.rbp
  | .rsi => rf.rsi
  | .rdi => rf.rdi
  | .r8  => rf.r8
  | .r9  => rf.r9
  | .r10 => rf.r10
  | .r11 => rf.r11
  | .r12 => rf.r12
  | .r13 => rf.r13
  | .r14 => rf.r14
  | .r15 => rf.r15

def SqlRegFile.set (rf : SqlRegFile) (r : SqlGpr) (v : UInt64) : SqlRegFile :=
  match r with
  | .rax => { rf with rax := v }
  | .rcx => { rf with rcx := v }
  | .rdx => { rf with rdx := v }
  | .rbx => { rf with rbx := v }
  | .rsp => { rf with rsp := v }
  | .rbp => { rf with rbp := v }
  | .rsi => { rf with rsi := v }
  | .rdi => { rf with rdi := v }
  | .r8  => { rf with r8  := v }
  | .r9  => { rf with r9  := v }
  | .r10 => { rf with r10 := v }
  | .r11 => { rf with r11 := v }
  | .r12 => { rf with r12 := v }
  | .r13 => { rf with r13 := v }
  | .r14 => { rf with r14 := v }
  | .r15 => { rf with r15 := v }

/-- System V AMD64 ABI callee-saved registers + stack pointer preservation predicate. -/
def sysvCalleeSavedEq (r1 r2 : SqlRegFile) : Prop :=
  r1.rbx = r2.rbx ∧ r1.rbp = r2.rbp ∧
  r1.r12 = r2.r12 ∧ r1.r13 = r2.r13 ∧
  r1.r14 = r2.r14 ∧ r1.r15 = r2.r15 ∧
  r1.rsp = r2.rsp

/-- Architectural x86-64 RFLAGS subset (`ZF`, `CF`, `SF`, `OF`). -/
structure SqlFlags where
  zf : Bool
  cf : Bool
  sf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- Concrete x86-64 machine state for SQLite kernel behavioral refinement. -/
structure X86SqlState where
  regs  : SqlRegFile
  flags : SqlFlags
  mem   : Nat → UInt8
  rip   : Nat

/-- x86-64 condition codes used by `jcc` and `cmovcc`. -/
inductive SqlCond where
  | b   -- CF = 1 (unsigned <)
  | ae  -- CF = 0 (unsigned ≥)
  | e   -- ZF = 1 (==)
  | ne  -- ZF = 0 (!=)
  | l   -- SF ≠ OF (signed <)
  | ge  -- SF = OF (signed ≥)
  deriving DecidableEq, Repr

def SqlCond.ofCode : Nat → Option SqlCond
  | 0x02 => some .b
  | 0x03 => some .ae
  | 0x04 => some .e
  | 0x05 => some .ne
  | 0x0C => some .l
  | 0x0D => some .ge
  | _    => none

def SqlCond.eval (f : SqlFlags) : SqlCond → Bool
  | .b  => f.cf
  | .ae => !f.cf
  | .e  => f.zf
  | .ne => !f.zf
  | .l  => f.sf != f.of
  | .ge => f.sf == f.of

/-- Architectural x86-64 instruction AST decoded directly from raw bytes. -/
inductive SqlX86Op where
  | xor32RR         (dst src : SqlGpr)
  | mov32RR         (dst src : SqlGpr)
  | mov64RR         (dst src : SqlGpr)
  | mov32Imm        (dst : SqlGpr) (imm : UInt32)
  | test64RR        (lhs rhs : SqlGpr)
  | test32Imm32     (lhs : SqlGpr) (imm : UInt32)
  | cmp64RR         (lhs rhs : SqlGpr)
  | cmp64Imm8       (lhs : SqlGpr) (imm : Int)
  | add64RR         (dst src : SqlGpr)
  | add32RR         (dst src : SqlGpr)
  | add64Imm8       (dst : SqlGpr) (imm : Int)
  | sub64RR         (dst src : SqlGpr)
  | sub64Imm8       (dst : SqlGpr) (imm : Int)
  | and32Imm8       (dst : SqlGpr) (imm : Int)
  | or64RR          (dst src : SqlGpr)
  | shr64Imm8       (dst : SqlGpr) (imm : UInt8)
  | shl64Imm8       (dst : SqlGpr) (imm : UInt8)
  | not64           (dst : SqlGpr)
  | cmov64RR        (cond : SqlCond) (dst src : SqlGpr)
  | lea64Disp8      (dst base : SqlGpr) (disp : Int)
  | lea32BaseIdx    (dst base idx : SqlGpr)
  | load64Indexed8  (dst base idx : SqlGpr)
  | store64Indexed8 (base idx src : SqlGpr)
  | loadU8Indexed1  (dst base idx : SqlGpr)
  | add32MemDisp    (dst base : SqlGpr) (disp : Int)
  | loadU32BaseDisp (dst base : SqlGpr) (disp : Int)
  | storeU32BaseDisp (base src : SqlGpr) (disp : Int)
  | jccRel32        (cond : SqlCond) (rel : Int)
  | jmpRel32        (rel : Int)
  | ret
  deriving DecidableEq, Repr

-- Little-endian byte & signed-integer conversions

def toSigned64 (u : UInt64) : Int :=
  if u.toNat < sqlPow63 then (u.toNat : Int) else (u.toNat : Int) - (sqlPow64 : Int)

def ofSigned64 (i : Int) : UInt64 :=
  UInt64.ofNat (((i % (sqlPow64 : Int)) + (sqlPow64 : Int)) % (sqlPow64 : Int)).toNat

def signExt8 (b : UInt8) : Int :=
  if b.toNat < 128 then (b.toNat : Int) else (b.toNat : Int) - 256

def readCodeSignExt32 (code : Nat → Option UInt8) (pc : Nat) : Option Int :=
  match code pc, code (pc + 1), code (pc + 2), code (pc + 3) with
  | some b0, some b1, some b2, some b3 =>
      if b3.toNat < 128 then
        some (Int.ofNat (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216))
      else
        some (Int.negSucc (
          (255 - b0.toNat) +
          (255 - b1.toNat) * 256 +
          (255 - b2.toNat) * 65536 +
          (255 - b3.toNat) * 16777216))
  | _, _, _, _ => none

def imm64OfInt (i : Int) : UInt64 := ofSigned64 i

def imm32OfInt (i : Int) : UInt32 :=
  UInt32.ofNat (((i % (sqlPow32 : Int)) + (sqlPow32 : Int)) % (sqlPow32 : Int)).toNat

def readCodeLe32 (code : Nat → Option UInt8) (pc : Nat) : Option Nat :=
  match code pc, code (pc + 1), code (pc + 2), code (pc + 3) with
  | some b0, some b1, some b2, some b3 =>
      some (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)
  | _, _, _, _ => none

-- Little-endian memory reads & writes

def readMemU32 (mem : Nat → UInt8) (addr : Nat) : UInt32 :=
  UInt32.ofNat (
    (mem addr).toNat +
    256 * (mem (addr + 1)).toNat +
    65536 * (mem (addr + 2)).toNat +
    16777216 * (mem (addr + 3)).toNat)

def readMemU64 (mem : Nat → UInt8) (addr : Nat) : UInt64 :=
  UInt64.ofNat (
    (mem addr).toNat +
    256 * (mem (addr + 1)).toNat +
    65536 * (mem (addr + 2)).toNat +
    16777216 * (mem (addr + 3)).toNat +
    4294967296 * (mem (addr + 4)).toNat +
    1099511627776 * (mem (addr + 5)).toNat +
    281474976710656 * (mem (addr + 6)).toNat +
    72057594037927936 * (mem (addr + 7)).toNat)

def writeMemU32 (mem : Nat → UInt8) (addr : Nat) (v : UInt32) : Nat → UInt8 :=
  fun a =>
    if a == addr then UInt8.ofNat (v.toNat % 256)
    else if a == addr + 1 then UInt8.ofNat ((v.toNat / 256) % 256)
    else if a == addr + 2 then UInt8.ofNat ((v.toNat / 65536) % 256)
    else if a == addr + 3 then UInt8.ofNat ((v.toNat / 16777216) % 256)
    else mem a

def writeMemU64 (mem : Nat → UInt8) (addr : Nat) (v : UInt64) : Nat → UInt8 :=
  fun a =>
    if a == addr then UInt8.ofNat (v.toNat % 256)
    else if a == addr + 1 then UInt8.ofNat ((v.toNat / 256) % 256)
    else if a == addr + 2 then UInt8.ofNat ((v.toNat / 65536) % 256)
    else if a == addr + 3 then UInt8.ofNat ((v.toNat / 16777216) % 256)
    else if a == addr + 4 then UInt8.ofNat ((v.toNat / 4294967296) % 256)
    else if a == addr + 5 then UInt8.ofNat ((v.toNat / 1099511627776) % 256)
    else if a == addr + 6 then UInt8.ofNat ((v.toNat / 281474976710656) % 256)
    else if a == addr + 7 then UInt8.ofNat ((v.toNat / 72057594037927936) % 256)
    else mem a

-- Architectural flag updates

def cmpFlags64 (a b : UInt64) : SqlFlags :=
  let diff := a - b
  let msba := sqlPow63 ≤ a.toNat
  let msbb := sqlPow63 ≤ b.toNat
  let msbd := sqlPow63 ≤ diff.toNat
  { zf := diff == 0
  , cf := a.toNat < b.toNat
  , sf := msbd
  , of := (msba != msbb) && (msba != msbd) }

def addFlags64 (a b : UInt64) : SqlFlags :=
  let sum := a + b
  let msba := sqlPow63 ≤ a.toNat
  let msbb := sqlPow63 ≤ b.toNat
  let msbs := sqlPow63 ≤ sum.toNat
  { zf := sum == 0
  , cf := sqlPow64 ≤ a.toNat + b.toNat
  , sf := msbs
  , of := (msba == msbb) && (msba != msbs) }

def addFlags32 (a b : UInt32) : SqlFlags :=
  let sum := a + b
  let msba := 2147483648 ≤ a.toNat
  let msbb := 2147483648 ≤ b.toNat
  let msbs := 2147483648 ≤ sum.toNat
  { zf := sum == 0
  , cf := sqlPow32 ≤ a.toNat + b.toNat
  , sf := msbs
  , of := (msba == msbb) && (msba != msbs) }

def logicFlags64 (res : UInt64) : SqlFlags :=
  { zf := res == 0
  , cf := false
  , sf := sqlPow63 ≤ res.toNat
  , of := false }

def logicFlags32 (res : UInt32) : SqlFlags :=
  { zf := res == 0
  , cf := false
  , sf := 2147483648 ≤ res.toNat
  , of := false }

-- Concrete x86-64 machine-byte decoder (`decodeX86Sql`)

/-- Decode one x86-64 instruction at `pc` directly from raw instruction bytes `code`.
Supports all 16 GPRs (including callee-saved `rbx, rbp, r12..r15` and `rsp`) with exact
x86-64 REX / ModRM / SIB / disp8 / imm8 / imm32 / rel32 decoding. -/
def decodeX86Sql (code : Nat → Option UInt8) (pc : Nat) : Option (SqlX86Op × Nat) :=
  match code pc with
  | none => none
  | some b0 =>
      let n0 := b0.toNat
      if n0 == 0xC3 then
        some (.ret, 1)
      else if n0 == 0xE9 then
        match readCodeSignExt32 code (pc + 1) with
        | some rel => some (.jmpRel32 rel, 5)
        | none => none
      else
        let hasRex := 0x40 ≤ n0 && n0 ≤ 0x4F
        let rexW := hasRex && ((n0 / 8) % 2 == 1)
        let rexR := hasRex && ((n0 / 4) % 2 == 1)
        let rexX := hasRex && ((n0 / 2) % 2 == 1)
        let rexB := hasRex && (n0 % 2 == 1)
        let rexLen := if hasRex then 1 else 0
        let opPc := pc + rexLen
        match code opPc with
        | none => none
        | some opB =>
            let opN := opB.toNat
            -- `mov r32, imm32` (`B8..BF`, no REX.W)
            if 0xB8 ≤ opN && opN ≤ 0xBF && !rexW then
              match SqlGpr.fromCode ((opN - 0xB8) + (if rexB then 8 else 0)),
                    readCodeLe32 code (opPc + 1) with
              | some dst, some imm => some (.mov32Imm dst (UInt32.ofNat imm), rexLen + 5)
              | _, _ => none
            -- Two-byte `0F` opcodes (`0F 8x` jcc rel32, `0F 4x` cmovcc64, `0F B6` movzx u8)
            else if opN == 0x0F then
              match code (opPc + 1) with
              | none => none
              | some op2B =>
                  let o2 := op2B.toNat
                  if !hasRex && 0x80 ≤ o2 && o2 ≤ 0x8F then
                    match SqlCond.ofCode (o2 - 0x80), readCodeSignExt32 code (opPc + 2) with
                    | some c, some rel => some (.jccRel32 c rel, 6)
                    | _, _ => none
                  else if rexW && 0x40 ≤ o2 && o2 ≤ 0x4F then
                    match SqlCond.ofCode (o2 - 0x40), code (opPc + 2) with
                    | some c, some m =>
                        let mn := m.toNat
                        if mn / 64 == 3 then
                          match SqlGpr.fromCode (((mn / 8) % 8) + (if rexR then 8 else 0)),
                                SqlGpr.fromCode ((mn % 8) + (if rexB then 8 else 0)) with
                          | some dst, some src => some (.cmov64RR c dst src, rexLen + 3)
                          | _, _ => none
                        else none
                    | _, _ => none
                  else if !rexW && o2 == 0xB6 then
                    match code (opPc + 2), code (opPc + 3) with
                    | some m, some sib =>
                        let mn := m.toNat
                        let sn := sib.toNat
                        if mn / 64 == 0 && mn % 8 == 4 && sn / 64 == 0 then
                          match SqlGpr.fromCode (((mn / 8) % 8) + (if rexR then 8 else 0)),
                                SqlGpr.fromCode ((sn % 8) + (if rexB then 8 else 0)),
                                SqlGpr.fromCode (((sn / 8) % 8) + (if rexX then 8 else 0)) with
                          | some dst, some base, some idx =>
                              some (.loadU8Indexed1 dst base idx, rexLen + 4)
                          | _, _, _ => none
                        else none
                    | _, _ => none
                  else none
            else
              match code (opPc + 1) with
              | none => none
              | some m =>
                  let mn := m.toNat
                  let modBits := mn / 64
                  let regLow := (mn / 8) % 8
                  let rmLow := mn % 8
                  let regCode := regLow + (if rexR then 8 else 0)
                  let rmCode := rmLow + (if rexB then 8 else 0)
                  -- `xor r32, r32` (`0x31`, !rexW, mod=3)
                  if opN == 0x31 && !rexW && modBits == 3 then
                    match SqlGpr.fromCode rmCode, SqlGpr.fromCode regCode with
                    | some dst, some src => some (.xor32RR dst src, rexLen + 2)
                    | _, _ => none
                  -- `mov` (`0x89`)
                  else if opN == 0x89 then
                    if modBits == 3 then
                      match SqlGpr.fromCode rmCode, SqlGpr.fromCode regCode with
                      | some dst, some src =>
                          some (if rexW then .mov64RR dst src else .mov32RR dst src, rexLen + 2)
                      | _, _ => none
                    else if rexW && modBits == 0 && rmLow == 4 then
                      match code (opPc + 2) with
                      | none => none
                      | some sib =>
                          let sn := sib.toNat
                          if sn / 64 == 3 then
                            match SqlGpr.fromCode ((sn % 8) + (if rexB then 8 else 0)),
                                  SqlGpr.fromCode (((sn / 8) % 8) + (if rexX then 8 else 0)),
                                  SqlGpr.fromCode regCode with
                            | some base, some idx, some src =>
                                some (.store64Indexed8 base idx src, rexLen + 3)
                            | _, _, _ => none
                          else none
                    else if !rexW && rmLow != 4 && modBits == 0 then
                      match SqlGpr.fromCode rmCode, SqlGpr.fromCode regCode with
                      | some base, some src => some (.storeU32BaseDisp base src 0, rexLen + 2)
                      | _, _ => none
                    else if !rexW && rmLow != 4 && modBits == 1 then
                      match SqlGpr.fromCode rmCode, SqlGpr.fromCode regCode, code (opPc + 2) with
                      | some base, some src, some d =>
                          some (.storeU32BaseDisp base src (signExt8 d), rexLen + 3)
                      | _, _, _ => none
                    else none
                  -- `mov` load (`0x8B`)
                  else if opN == 0x8B then
                    if rexW && modBits == 0 && rmLow == 4 then
                      match code (opPc + 2) with
                      | none => none
                      | some sib =>
                          let sn := sib.toNat
                          if sn / 64 == 3 then
                            match SqlGpr.fromCode regCode,
                                  SqlGpr.fromCode ((sn % 8) + (if rexB then 8 else 0)),
                                  SqlGpr.fromCode (((sn / 8) % 8) + (if rexX then 8 else 0)) with
                            | some dst, some base, some idx =>
                                some (.load64Indexed8 dst base idx, rexLen + 3)
                            | _, _, _ => none
                          else none
                    else if !rexW && rmLow != 4 && modBits == 0 then
                      match SqlGpr.fromCode regCode, SqlGpr.fromCode rmCode with
                      | some dst, some base => some (.loadU32BaseDisp dst base 0, rexLen + 2)
                      | _, _ => none
                    else if !rexW && rmLow != 4 && modBits == 1 then
                      match SqlGpr.fromCode regCode, SqlGpr.fromCode rmCode, code (opPc + 2) with
                      | some dst, some base, some d =>
                          some (.loadU32BaseDisp dst base (signExt8 d), rexLen + 3)
                      | _, _, _ => none
                    else none
                  -- `lea` (`0x8D`)
                  else if opN == 0x8D then
                    if rexW && modBits == 1 && rmLow != 4 then
                      match SqlGpr.fromCode regCode, SqlGpr.fromCode rmCode, code (opPc + 2) with
                      | some dst, some base, some d =>
                          some (.lea64Disp8 dst base (signExt8 d), rexLen + 3)
                      | _, _, _ => none
                    else if !rexW && modBits == 0 && rmLow == 4 then
                      match code (opPc + 2) with
                      | none => none
                      | some sib =>
                          let sn := sib.toNat
                          if sn / 64 == 0 then
                            match SqlGpr.fromCode regCode,
                                  SqlGpr.fromCode ((sn % 8) + (if rexB then 8 else 0)),
                                  SqlGpr.fromCode (((sn / 8) % 8) + (if rexX then 8 else 0)) with
                            | some dst, some base, some idx =>
                                some (.lea32BaseIdx dst base idx, rexLen + 3)
                            | _, _, _ => none
                          else none
                    else none
                  -- `test r64, r64` (`0x85`, rexW, mod=3)
                  else if opN == 0x85 && rexW && modBits == 3 then
                    match SqlGpr.fromCode rmCode, SqlGpr.fromCode regCode with
                    | some lhs, some rhs => some (.test64RR lhs rhs, rexLen + 2)
                    | _, _ => none
                  -- `cmp r64, r64` (`0x39`, rexW, mod=3)
                  else if opN == 0x39 && rexW && modBits == 3 then
                    match SqlGpr.fromCode rmCode, SqlGpr.fromCode regCode with
                    | some lhs, some rhs => some (.cmp64RR lhs rhs, rexLen + 2)
                    | _, _ => none
                  -- `add r/m, r` (`0x01`, mod=3)
                  else if opN == 0x01 && modBits == 3 then
                    match SqlGpr.fromCode rmCode, SqlGpr.fromCode regCode with
                    | some dst, some src =>
                        some (if rexW then .add64RR dst src else .add32RR dst src, rexLen + 2)
                    | _, _ => none
                  -- `add r32, [base + disp]` (`0x03`, !rexW, rm != 4)
                  else if opN == 0x03 && !rexW && rmLow != 4 then
                    if modBits == 0 then
                      match SqlGpr.fromCode regCode, SqlGpr.fromCode rmCode with
                      | some dst, some base => some (.add32MemDisp dst base 0, rexLen + 2)
                      | _, _ => none
                    else if modBits == 1 then
                      match SqlGpr.fromCode regCode, SqlGpr.fromCode rmCode, code (opPc + 2) with
                      | some dst, some base, some d =>
                          some (.add32MemDisp dst base (signExt8 d), rexLen + 3)
                      | _, _, _ => none
                    else none
                  -- `sub r64, r64` (`0x29`, rexW, mod=3)
                  else if opN == 0x29 && rexW && modBits == 3 then
                    match SqlGpr.fromCode rmCode, SqlGpr.fromCode regCode with
                    | some dst, some src => some (.sub64RR dst src, rexLen + 2)
                    | _, _ => none
                  -- `or r64, r64` (`0x09`, rexW, mod=3)
                  else if opN == 0x09 && rexW && modBits == 3 then
                    match SqlGpr.fromCode rmCode, SqlGpr.fromCode regCode with
                    | some dst, some src => some (.or64RR dst src, rexLen + 2)
                    | _, _ => none
                  -- `83 /ext ib` (`add64`, `and32`, `sub64`, `cmp64`)
                  else if opN == 0x83 && modBits == 3 then
                    match SqlGpr.fromCode rmCode, code (opPc + 2) with
                    | some dst, some immB =>
                        let imm := signExt8 immB
                        if rexW && regLow == 0 then some (.add64Imm8 dst imm, rexLen + 3)
                        else if !rexW && regLow == 4 then some (.and32Imm8 dst imm, rexLen + 3)
                        else if rexW && regLow == 5 then some (.sub64Imm8 dst imm, rexLen + 3)
                        else if rexW && regLow == 7 then some (.cmp64Imm8 dst imm, rexLen + 3)
                        else none
                    | _, _ => none
                  -- `C1 /ext ib` (`shl64`, `shr64`)
                  else if opN == 0xC1 && rexW && modBits == 3 then
                    match SqlGpr.fromCode rmCode, code (opPc + 2) with
                    | some dst, some immB =>
                        if regLow == 4 then some (.shl64Imm8 dst immB, rexLen + 3)
                        else if regLow == 5 then some (.shr64Imm8 dst immB, rexLen + 3)
                        else none
                    | _, _ => none
                  -- `F7 /ext` (`test32 imm32`, `not64`)
                  else if opN == 0xF7 && modBits == 3 then
                    match SqlGpr.fromCode rmCode with
                    | none => none
                    | some dst =>
                        if rexW && regLow == 2 then
                          some (.not64 dst, rexLen + 2)
                        else if !rexW && regLow == 0 then
                          match readCodeLe32 code (opPc + 2) with
                          | some imm => some (.test32Imm32 dst (UInt32.ofNat imm), rexLen + 6)
                          | none => none
                        else none
                  else none

/-- Execute one decoded architectural instruction `op` of byte length `len`. -/
def execSqlOp (st : X86SqlState) (op : SqlX86Op) (len : Nat) : Option X86SqlState :=
  let nextRip := st.rip + len
  match op with
  | .xor32RR dst src =>
      let res := (st.regs.get dst).toUInt32 ^^^ (st.regs.get src).toUInt32
      some { st with regs := st.regs.set dst res.toUInt64, flags := logicFlags32 res, rip := nextRip }
  | .mov32RR dst src =>
      let res := (st.regs.get src).toUInt32
      some { st with regs := st.regs.set dst res.toUInt64, rip := nextRip }
  | .mov64RR dst src =>
      some { st with regs := st.regs.set dst (st.regs.get src), rip := nextRip }
  | .mov32Imm dst imm =>
      some { st with regs := st.regs.set dst imm.toUInt64, rip := nextRip }
  | .test64RR lhs rhs =>
      let res := (st.regs.get lhs) &&& (st.regs.get rhs)
      some { st with flags := logicFlags64 res, rip := nextRip }
  | .test32Imm32 lhs imm =>
      let res := (st.regs.get lhs).toUInt32 &&& imm
      some { st with flags := logicFlags32 res, rip := nextRip }
  | .cmp64RR lhs rhs =>
      some { st with flags := cmpFlags64 (st.regs.get lhs) (st.regs.get rhs), rip := nextRip }
  | .cmp64Imm8 lhs imm =>
      some { st with flags := cmpFlags64 (st.regs.get lhs) (imm64OfInt imm), rip := nextRip }
  | .add64RR dst src =>
      let a := st.regs.get dst
      let b := st.regs.get src
      some { st with regs := st.regs.set dst (a + b), flags := addFlags64 a b, rip := nextRip }
  | .add32RR dst src =>
      let a := (st.regs.get dst).toUInt32
      let b := (st.regs.get src).toUInt32
      some { st with regs := st.regs.set dst (a + b).toUInt64, flags := addFlags32 a b, rip := nextRip }
  | .add64Imm8 dst imm =>
      let a := st.regs.get dst
      let b := imm64OfInt imm
      some { st with regs := st.regs.set dst (a + b), flags := addFlags64 a b, rip := nextRip }
  | .sub64RR dst src =>
      let a := st.regs.get dst
      let b := st.regs.get src
      some { st with regs := st.regs.set dst (a - b), flags := cmpFlags64 a b, rip := nextRip }
  | .sub64Imm8 dst imm =>
      let a := st.regs.get dst
      let b := imm64OfInt imm
      some { st with regs := st.regs.set dst (a - b), flags := cmpFlags64 a b, rip := nextRip }
  | .and32Imm8 dst imm =>
      let res := (st.regs.get dst).toUInt32 &&& imm32OfInt imm
      some { st with regs := st.regs.set dst res.toUInt64, flags := logicFlags32 res, rip := nextRip }
  | .or64RR dst src =>
      let res := (st.regs.get dst) ||| (st.regs.get src)
      some { st with regs := st.regs.set dst res, flags := logicFlags64 res, rip := nextRip }
  | .shr64Imm8 dst imm =>
      let res := (st.regs.get dst) >>> (UInt64.ofNat (imm.toNat % 64))
      some { st with regs := st.regs.set dst res, flags := logicFlags64 res, rip := nextRip }
  | .shl64Imm8 dst imm =>
      let res := (st.regs.get dst) <<< (UInt64.ofNat (imm.toNat % 64))
      some { st with regs := st.regs.set dst res, flags := logicFlags64 res, rip := nextRip }
  | .not64 dst =>
      some { st with regs := st.regs.set dst (~~~(st.regs.get dst)), rip := nextRip }
  | .cmov64RR cond dst src =>
      let regs' := if cond.eval st.flags then st.regs.set dst (st.regs.get src) else st.regs
      some { st with regs := regs', rip := nextRip }
  | .lea64Disp8 dst base disp =>
      let addr := (st.regs.get base) + imm64OfInt disp
      some { st with regs := st.regs.set dst addr, rip := nextRip }
  | .lea32BaseIdx dst base idx =>
      let addr := ((st.regs.get base).toUInt32 + (st.regs.get idx).toUInt32).toUInt64
      some { st with regs := st.regs.set dst addr, rip := nextRip }
  | .load64Indexed8 dst base idx =>
      let addr := ((st.regs.get base) + (st.regs.get idx) * 8).toNat
      some { st with regs := st.regs.set dst (readMemU64 st.mem addr), rip := nextRip }
  | .store64Indexed8 base idx src =>
      let addr := ((st.regs.get base) + (st.regs.get idx) * 8).toNat
      some { st with mem := writeMemU64 st.mem addr (st.regs.get src), rip := nextRip }
  | .loadU8Indexed1 dst base idx =>
      let addr := ((st.regs.get base) + (st.regs.get idx)).toNat
      some { st with regs := st.regs.set dst (st.mem addr).toUInt64, rip := nextRip }
  | .add32MemDisp dst base disp =>
      let addr := ((st.regs.get base) + imm64OfInt disp).toNat
      let a := (st.regs.get dst).toUInt32
      let b := readMemU32 st.mem addr
      some { st with regs := st.regs.set dst (a + b).toUInt64, flags := addFlags32 a b, rip := nextRip }
  | .loadU32BaseDisp dst base disp =>
      let addr := ((st.regs.get base) + imm64OfInt disp).toNat
      let v := readMemU32 st.mem addr
      some { st with regs := st.regs.set dst v.toUInt64, rip := nextRip }
  | .storeU32BaseDisp base src disp =>
      let addr := ((st.regs.get base) + imm64OfInt disp).toNat
      some { st with mem := writeMemU32 st.mem addr (st.regs.get src).toUInt32, rip := nextRip }
  | .jccRel32 cond rel =>
      if cond.eval st.flags then
        let tgt : Int := (nextRip : Int) + rel
        if 0 ≤ tgt then some { st with rip := tgt.toNat } else none
      else
        some { st with rip := nextRip }
  | .jmpRel32 rel =>
      let tgt : Int := (nextRip : Int) + rel
      if 0 ≤ tgt then some { st with rip := tgt.toNat } else none
  | .ret =>
      some st

/-- Single architectural step of the concrete x86-64 machine semantics directly from raw bytes `code`. -/
def stepX86Sql (code : Nat → Option UInt8) (st : X86SqlState) : Option X86SqlState :=
  match decodeX86Sql code st.rip with
  | none => none
  | some (op, len) => execSqlOp st op len

/-- Multi-step concrete x86-64 machine execution with explicit step fuel, halting cleanly at `ret` (`0xC3`). -/
def execX86Sql : Nat → (Nat → Option UInt8) → X86SqlState → Option X86SqlState
  | 0, code, st =>
      if code st.rip == some 0xC3 then some st else none
  | fuel + 1, code, st =>
      if code st.rip == some 0xC3 then
        some st
      else
        match stepX86Sql code st with
        | none => none
        | some st' => execX86Sql fuel code st'

-- Core execution & arithmetic helper lemmas (factored shallow for strict 8 MiB `nanoda_bin`)

private theorem stepX86Sql_of_decode (code : Nat → Option UInt8) (st : X86SqlState)
    (op : SqlX86Op) (len : Nat) (hDec : decodeX86Sql code st.rip = some (op, len)) :
    stepX86Sql code st = execSqlOp st op len := by
  unfold stepX86Sql
  rw [hDec]

private theorem execX86Sql_ret (fuel : Nat) (code : Nat → Option UInt8) (st : X86SqlState)
    (hRet : code st.rip = some 0xC3) :
    execX86Sql fuel code st = some st := by
  cases fuel with
  | zero => simp [execX86Sql, hRet]
  | succ f => simp [execX86Sql, hRet]

private theorem execX86Sql_step (fuel : Nat) (code : Nat → Option UInt8) (st st' : X86SqlState)
    (hNotRet : code st.rip ≠ some 0xC3) (hStep : stepX86Sql code st = some st') :
    execX86Sql (fuel + 1) code st = execX86Sql fuel code st' := by
  conv => lhs; unfold execX86Sql
  have hBeq : (code st.rip == some 0xC3) = false := beq_false_of_ne hNotRet
  simp only [hBeq, Bool.false_eq_true, ↓reduceIte, hStep]

private theorem execSqlOp_jcc_true (st : X86SqlState) (c : SqlCond) (rel : Int) (len tgt : Nat)
    (hCond : c.eval st.flags = true) (hTgt : ((st.rip + len : Nat) : Int) + rel = (tgt : Int)) :
    execSqlOp st (.jccRel32 c rel) len = some { st with rip := tgt } := by
  unfold execSqlOp
  dsimp only
  rw [hCond, hTgt]
  simp only [↓reduceIte, Int.natCast_nonneg]
  rfl

private theorem execSqlOp_jcc_false (st : X86SqlState) (c : SqlCond) (rel : Int) (len : Nat)
    (hCond : c.eval st.flags = false) :
    execSqlOp st (.jccRel32 c rel) len = some { st with rip := st.rip + len } := by
  simp only [execSqlOp, hCond, Bool.false_eq_true, ↓reduceIte]

private theorem execSqlOp_jmp (st : X86SqlState) (rel : Int) (len tgt : Nat)
    (hTgt : ((st.rip + len : Nat) : Int) + rel = (tgt : Int)) :
    execSqlOp st (.jmpRel32 rel) len = some { st with rip := tgt } := by
  unfold execSqlOp
  dsimp only
  rw [hTgt]
  simp only [Int.natCast_nonneg, ↓reduceIte]
  rfl

-- Factored per-opcode `stepX86Sql` lemmas (prevent `execSqlOp` 30-branch unfolding inside proofs)
private theorem step_xor32RR (code : Nat → Option UInt8) (st : X86SqlState) (dst src : SqlGpr) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.xor32RR dst src, len)) :
    stepX86Sql code st =
      let res := (st.regs.get dst).toUInt32 ^^^ (st.regs.get src).toUInt32
      some { st with regs := st.regs.set dst res.toUInt64, flags := logicFlags32 res, rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_mov32RR (code : Nat → Option UInt8) (st : X86SqlState) (dst src : SqlGpr) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.mov32RR dst src, len)) :
    stepX86Sql code st =
      some { st with regs := st.regs.set dst (st.regs.get src).toUInt32.toUInt64, rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_mov64RR (code : Nat → Option UInt8) (st : X86SqlState) (dst src : SqlGpr) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.mov64RR dst src, len)) :
    stepX86Sql code st =
      some { st with regs := st.regs.set dst (st.regs.get src), rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_mov32Imm (code : Nat → Option UInt8) (st : X86SqlState) (dst : SqlGpr) (imm : UInt32) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.mov32Imm dst imm, len)) :
    stepX86Sql code st =
      some { st with regs := st.regs.set dst imm.toUInt64, rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_test64RR (code : Nat → Option UInt8) (st : X86SqlState) (lhs rhs : SqlGpr) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.test64RR lhs rhs, len)) :
    stepX86Sql code st =
      some { st with flags := logicFlags64 ((st.regs.get lhs) &&& (st.regs.get rhs)), rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_test32Imm32 (code : Nat → Option UInt8) (st : X86SqlState) (lhs : SqlGpr) (imm : UInt32) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.test32Imm32 lhs imm, len)) :
    stepX86Sql code st =
      some { st with flags := logicFlags32 ((st.regs.get lhs).toUInt32 &&& imm), rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_cmp64RR (code : Nat → Option UInt8) (st : X86SqlState) (lhs rhs : SqlGpr) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.cmp64RR lhs rhs, len)) :
    stepX86Sql code st =
      some { st with flags := cmpFlags64 (st.regs.get lhs) (st.regs.get rhs), rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_cmp64Imm8 (code : Nat → Option UInt8) (st : X86SqlState) (lhs : SqlGpr) (imm : Int) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.cmp64Imm8 lhs imm, len)) :
    stepX86Sql code st =
      some { st with flags := cmpFlags64 (st.regs.get lhs) (imm64OfInt imm), rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_add32RR (code : Nat → Option UInt8) (st : X86SqlState) (dst src : SqlGpr) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.add32RR dst src, len)) :
    stepX86Sql code st =
      let a := (st.regs.get dst).toUInt32
      let b := (st.regs.get src).toUInt32
      some { st with regs := st.regs.set dst (a + b).toUInt64, flags := addFlags32 a b, rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_add64Imm8 (code : Nat → Option UInt8) (st : X86SqlState) (dst : SqlGpr) (imm : Int) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.add64Imm8 dst imm, len)) :
    stepX86Sql code st =
      let a := st.regs.get dst
      let b := imm64OfInt imm
      some { st with regs := st.regs.set dst (a + b), flags := addFlags64 a b, rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_sub64Imm8 (code : Nat → Option UInt8) (st : X86SqlState) (dst : SqlGpr) (imm : Int) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.sub64Imm8 dst imm, len)) :
    stepX86Sql code st =
      let a := st.regs.get dst
      let b := imm64OfInt imm
      some { st with regs := st.regs.set dst (a - b), flags := cmpFlags64 a b, rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_and32Imm8 (code : Nat → Option UInt8) (st : X86SqlState) (dst : SqlGpr) (imm : Int) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.and32Imm8 dst imm, len)) :
    stepX86Sql code st =
      let res := (st.regs.get dst).toUInt32 &&& imm32OfInt imm
      some { st with regs := st.regs.set dst res.toUInt64, flags := logicFlags32 res, rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_or64RR (code : Nat → Option UInt8) (st : X86SqlState) (dst src : SqlGpr) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.or64RR dst src, len)) :
    stepX86Sql code st =
      some { st with regs := st.regs.set dst ((st.regs.get dst) ||| (st.regs.get src)),
                     flags := logicFlags64 ((st.regs.get dst) ||| (st.regs.get src)),
                     rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_shl64Imm8 (code : Nat → Option UInt8) (st : X86SqlState) (dst : SqlGpr) (imm : UInt8) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.shl64Imm8 dst imm, len)) :
    stepX86Sql code st =
      some { st with regs := st.regs.set dst ((st.regs.get dst) <<< (UInt64.ofNat (imm.toNat % 64))),
                     flags := logicFlags64 ((st.regs.get dst) <<< (UInt64.ofNat (imm.toNat % 64))),
                     rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_not64 (code : Nat → Option UInt8) (st : X86SqlState) (dst : SqlGpr) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.not64 dst, len)) :
    stepX86Sql code st =
      some { st with regs := st.regs.set dst (~~~(st.regs.get dst)), rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_cmov64RR_true (code : Nat → Option UInt8) (st : X86SqlState)
    (c : SqlCond) (dst src : SqlGpr) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.cmov64RR c dst src, len))
    (hCond : c.eval st.flags = true) :
    stepX86Sql code st =
      some { st with regs := st.regs.set dst (st.regs.get src), rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; simp only [execSqlOp, hCond, ↓reduceIte]

private theorem step_cmov64RR_false (code : Nat → Option UInt8) (st : X86SqlState)
    (c : SqlCond) (dst src : SqlGpr) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.cmov64RR c dst src, len))
    (hCond : c.eval st.flags = false) :
    stepX86Sql code st = some { st with rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; simp only [execSqlOp, hCond, Bool.false_eq_true, ↓reduceIte]

private theorem step_lea32BaseIdx (code : Nat → Option UInt8) (st : X86SqlState)
    (dst base idx : SqlGpr) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.lea32BaseIdx dst base idx, len)) :
    stepX86Sql code st =
      let addr := ((st.regs.get base).toUInt32 + (st.regs.get idx).toUInt32).toUInt64
      some { st with regs := st.regs.set dst addr, rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_load64Indexed8 (code : Nat → Option UInt8) (st : X86SqlState)
    (dst base idx : SqlGpr) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.load64Indexed8 dst base idx, len)) :
    stepX86Sql code st =
      some { st with regs := st.regs.set dst (readMemU64 st.mem ((st.regs.get base) + (st.regs.get idx) * 8).toNat), rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_store64Indexed8 (code : Nat → Option UInt8) (st : X86SqlState)
    (base idx src : SqlGpr) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.store64Indexed8 base idx src, len)) :
    stepX86Sql code st =
      let addr := ((st.regs.get base) + (st.regs.get idx) * 8).toNat
      some { st with mem := writeMemU64 st.mem addr (st.regs.get src), rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_loadU8Indexed1 (code : Nat → Option UInt8) (st : X86SqlState)
    (dst base idx : SqlGpr) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.loadU8Indexed1 dst base idx, len)) :
    stepX86Sql code st =
      let addr := ((st.regs.get base) + (st.regs.get idx)).toNat
      some { st with regs := st.regs.set dst (st.mem addr).toUInt64, rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_add32MemDisp (code : Nat → Option UInt8) (st : X86SqlState)
    (dst base : SqlGpr) (disp : Int) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.add32MemDisp dst base disp, len)) :
    stepX86Sql code st =
      let addr := ((st.regs.get base) + imm64OfInt disp).toNat
      let a := (st.regs.get dst).toUInt32
      let b := readMemU32 st.mem addr
      some { st with regs := st.regs.set dst (a + b).toUInt64, flags := addFlags32 a b, rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_loadU32BaseDisp (code : Nat → Option UInt8) (st : X86SqlState)
    (dst base : SqlGpr) (disp : Int) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.loadU32BaseDisp dst base disp, len)) :
    stepX86Sql code st =
      let addr := ((st.regs.get base) + imm64OfInt disp).toNat
      let v := readMemU32 st.mem addr
      some { st with regs := st.regs.set dst v.toUInt64, rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem step_storeU32BaseDisp (code : Nat → Option UInt8) (st : X86SqlState)
    (base src : SqlGpr) (disp : Int) (len : Nat)
    (hDec : decodeX86Sql code st.rip = some (.storeU32BaseDisp base src disp, len)) :
    stepX86Sql code st =
      some { st with mem := writeMemU32 st.mem ((st.regs.get base) + imm64OfInt disp).toNat (st.regs.get src).toUInt32, rip := st.rip + len } := by
  rw [stepX86Sql_of_decode _ _ _ _ hDec]; rfl

private theorem execX86Sql_fuel_mono (f1 f2 : Nat) (code : Nat → Option UInt8)
    (st stf : X86SqlState) (hle : f1 ≤ f2) (hRun : execX86Sql f1 code st = some stf) :
    execX86Sql f2 code st = some stf := by
  induction f1 generalizing f2 st with
  | zero =>
      unfold execX86Sql at hRun
      split at hRun
      · rename_i hRet
        simp only [Option.some.injEq] at hRun
        subst hRun
        exact execX86Sql_ret f2 code st (beq_iff_eq.mp hRet)
      · cases hRun
  | succ k ih =>
      cases f2 with
      | zero => omega
      | succ m =>
          unfold execX86Sql at hRun ⊢
          split at hRun
          · rename_i hRet
            simp only [hRet, ↓reduceIte]
            exact hRun
          · rename_i hNotRet
            simp only [hNotRet]
            cases hStep : stepX86Sql code st with
            | none => rw [hStep] at hRun; cases hRun
            | some st' =>
                rw [hStep] at hRun
                exact ih m st' (by omega) hRun

-- Architectural bit / signed-integer / memory lemmas

private theorem uint64_toNat_lt (x : UInt64) : x.toNat < sqlPow64 := x.toBitVec.isLt
private theorem uint32_toNat_lt (x : UInt32) : x.toNat < sqlPow32 := x.toBitVec.isLt
private theorem uint8_toNat_lt (x : UInt8) : x.toNat < 256 := x.toBitVec.isLt

private theorem uint64_ofNat_toNat (n : Nat) (h : n < sqlPow64) : (UInt64.ofNat n).toNat = n := by
  simp only [UInt64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

private theorem uint32_ofNat_toNat (n : Nat) (h : n < sqlPow32) : (UInt32.ofNat n).toNat = n := by
  simp only [UInt32.ofNat, UInt32.toNat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

private theorem uint64_sub_toNat_of_le (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := uint64_toNat_lt a
  have hb := uint64_toNat_lt b
  rw [UInt64.toNat_sub]
  unfold sqlPow64 at ha hb
  omega

private theorem uint64_sub_toNat_of_lt (a b : UInt64) (h : a.toNat < b.toNat) :
    (a - b).toNat = sqlPow64 + a.toNat - b.toNat := by
  have ha := uint64_toNat_lt a
  have hb := uint64_toNat_lt b
  rw [UInt64.toNat_sub]
  unfold sqlPow64 at ha hb ⊢
  omega

private theorem uint64_add_toNat_of_lt (a b : UInt64) (h : a.toNat + b.toNat < sqlPow64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt h

private theorem uint64_add_ofNat (a b : Nat) (h : a + b < sqlPow64) :
    UInt64.ofNat a + UInt64.ofNat b = UInt64.ofNat (a + b) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  show (UInt64.ofNat a + UInt64.ofNat b).toNat = (UInt64.ofNat (a + b)).toNat
  rw [UInt64.toNat_add, uint64_ofNat_toNat a (by omega), uint64_ofNat_toNat b (by omega),
      uint64_ofNat_toNat (a + b) h]
  exact Nat.mod_eq_of_lt h

private theorem uint64_sub_ofNat (a b : Nat) (hba : b ≤ a) (ha : a < sqlPow64) :
    UInt64.ofNat a - UInt64.ofNat b = UInt64.ofNat (a - b) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  show (UInt64.ofNat a - UInt64.ofNat b).toNat = (UInt64.ofNat (a - b)).toNat
  rw [uint64_sub_toNat_of_le (UInt64.ofNat a) (UInt64.ofNat b)
        (by rw [uint64_ofNat_toNat a ha, uint64_ofNat_toNat b (by omega)]; exact hba),
      uint64_ofNat_toNat a ha, uint64_ofNat_toNat b (by omega), uint64_ofNat_toNat (a - b) (by omega)]

private theorem uint64_shr1_ofNat (n : Nat) (hn : n < sqlPow64) :
    (UInt64.ofNat n >>> (1 : UInt64)) = UInt64.ofNat (n / 2) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  show (UInt64.ofNat n >>> (1 : UInt64)).toNat = (UInt64.ofNat (n / 2)).toNat
  rw [UInt64.toNat_shiftRight, uint64_ofNat_toNat n hn, uint64_ofNat_toNat (n / 2) (by omega)]
  rfl

private theorem uint64_addr_indexed8 (base idx : Nat) (h : base + idx * 8 < sqlPow64) :
    (UInt64.ofNat base + UInt64.ofNat idx * 8).toNat = base + idx * 8 := by
  have hmul : (UInt64.ofNat idx * (8 : UInt64)).toNat = idx * 8 := by
    rw [UInt64.toNat_mul, uint64_ofNat_toNat idx (by omega)]
    show (idx * 8) % sqlPow64 = idx * 8
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, uint64_ofNat_toNat base (by omega), hmul]
  exact Nat.mod_eq_of_lt h

private theorem toSigned64_ofSigned64 (x : Int) (hLo : -(sqlPow63 : Int) ≤ x) (hHi : x < (sqlPow63 : Int)) :
    toSigned64 (ofSigned64 x) = x := by
  unfold sqlPow63 at hLo hHi
  unfold toSigned64 ofSigned64
  let m : Nat := (((x % (sqlPow64 : Int)) + (sqlPow64 : Int)) % (sqlPow64 : Int)).toNat
  have hModLt : m < sqlPow64 := by
    change (((x % (sqlPow64 : Int)) + (sqlPow64 : Int)) % (sqlPow64 : Int)).toNat < sqlPow64
    unfold sqlPow64; omega
  change (if (UInt64.ofNat m).toNat < sqlPow63 then ((UInt64.ofNat m).toNat : Int)
          else ((UInt64.ofNat m).toNat : Int) - (sqlPow64 : Int)) = x
  rw [uint64_ofNat_toNat m hModLt]
  have hm : m = (((x % (18446744073709551616 : Int)) + (18446744073709551616 : Int)) % (18446744073709551616 : Int)).toNat := rfl
  unfold sqlPow63 sqlPow64
  by_cases hx : 0 ≤ x
  · have hEq : m = x.toNat := by rw [hm]; omega
    rw [hEq]
    have hLt : x.toNat < 9223372036854775808 := by omega
    simp only [hLt, ↓reduceIte]
    omega
  · have hEq : m = (x + 18446744073709551616).toNat := by rw [hm]; omega
    rw [hEq]
    have hNotLt : ¬ ((x + 18446744073709551616).toNat < 9223372036854775808) := by omega
    simp only [hNotLt, ↓reduceIte]
    omega

private theorem toSigned64_inj (a b : UInt64) (h : toSigned64 a = toSigned64 b) : a = b := by
  have ha := uint64_toNat_lt a
  have hb := uint64_toNat_lt b
  unfold sqlPow64 at ha hb
  unfold toSigned64 sqlPow63 sqlPow64 at h
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  show a.toNat = b.toNat
  split at h <;> split at h <;> omega

private theorem cmpFlags64_slt (a b : UInt64) :
    ((cmpFlags64 a b).sf != (cmpFlags64 a b).of) = decide (toSigned64 a < toSigned64 b) := by
  have ha := uint64_toNat_lt a
  have hb := uint64_toNat_lt b
  unfold cmpFlags64 toSigned64
  by_cases hle : b.toNat ≤ a.toNat
  · have hd := uint64_sub_toNat_of_le a b hle
    dsimp only
    rw [hd]
    unfold sqlPow63 sqlPow64 at ha hb ⊢
    by_cases ha63 : 9223372036854775808 ≤ a.toNat <;>
    by_cases hb63 : 9223372036854775808 ≤ b.toNat <;>
    by_cases hd63 : 9223372036854775808 ≤ a.toNat - b.toNat <;>
    simp [ha63, hb63, hd63] <;>
    omega
  · have hlt : a.toNat < b.toNat := by omega
    have hd := uint64_sub_toNat_of_lt a b hlt
    dsimp only
    rw [hd]
    unfold sqlPow63 sqlPow64 at ha hb ⊢
    by_cases ha63 : 9223372036854775808 ≤ a.toNat <;>
    by_cases hb63 : 9223372036854775808 ≤ b.toNat <;>
    by_cases hd63 : 9223372036854775808 ≤ 18446744073709551616 + a.toNat - b.toNat <;>
    simp [ha63, hb63, hd63] <;>
    omega

private theorem cmpFlags64_sge (a b : UInt64) :
    ((cmpFlags64 a b).sf == (cmpFlags64 a b).of) = decide (toSigned64 b ≤ toSigned64 a) := by
  have h := cmpFlags64_slt a b
  cases hs : (cmpFlags64 a b).sf <;> cases ho : (cmpFlags64 a b).of <;> simp [hs, ho] at h ⊢ <;> omega

private theorem cmpFlags64_zf (a b : UInt64) :
    (cmpFlags64 a b).zf = decide (a = b) := by
  unfold cmpFlags64
  dsimp only
  by_cases h : a = b
  · subst h
    have hsub : a - a = 0 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      show (a - a).toNat = 0
      rw [uint64_sub_toNat_of_le a a (Nat.le_refl _)]; omega
    simp [hsub]
  · have hne : a.toNat ≠ b.toNat := fun heq => h (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))
    have hsubNe : a - b ≠ 0 := by
      intro h0
      have h0n : (a - b).toNat = 0 := by rw [h0]; rfl
      by_cases hle : b.toNat ≤ a.toNat
      · rw [uint64_sub_toNat_of_le a b hle] at h0n; omega
      · rw [uint64_sub_toNat_of_lt a b (by omega)] at h0n
        have ha := uint64_toNat_lt a; have hb := uint64_toNat_lt b; omega
    simp [h, beq_false_of_ne hsubNe]

private theorem uint64_not_toNat (x : UInt64) : (~~~x).toNat = sqlPow64 - 1 - x.toNat := by
  have hlt := uint64_toNat_lt x
  have hbv : (~~~x).toBitVec = ~~~x.toBitVec := rfl
  change (~~~x.toBitVec).toNat = sqlPow64 - 1 - x.toNat
  rw [BitVec.toNat_not]
  show (sqlPow64 - 1 - x.toNat) = sqlPow64 - 1 - x.toNat
  rfl

private theorem toSigned64_not_ofNat (lo : Nat) (hlo : lo < sqlPow63) :
    toSigned64 (~~~(UInt64.ofNat lo)) = -((lo : Int) + 1) := by
  have hlo64 : lo < sqlPow64 := by unfold sqlPow63 at hlo; unfold sqlPow64; omega
  unfold toSigned64
  rw [uint64_not_toNat, uint64_ofNat_toNat lo hlo64]
  unfold sqlPow63 at hlo
  unfold sqlPow63 sqlPow64
  have hNotLt : ¬ (18446744073709551616 - 1 - lo < 9223372036854775808) := by omega
  simp only [hNotLt, ↓reduceIte]
  omega

private theorem toSigned64_ofNat_lt (lo : Nat) (hlo : lo < sqlPow63) :
    toSigned64 (UInt64.ofNat lo) = (lo : Int) := by
  have hlo64 : lo < sqlPow64 := by unfold sqlPow63 at hlo; unfold sqlPow64; omega
  unfold toSigned64
  rw [uint64_ofNat_toNat lo hlo64]
  simp only [hlo, ↓reduceIte]

-- Segment lookup helper (shallow for 8 MiB `nanoda_bin`)

private theorem list_getElem?_append_64 {a b : List UInt8} (ha : a.length = 64) (i : Nat) :
    (a ++ b)[i]? = if i < 64 then a[i]? else b[i - 64]? := by
  by_cases h : i < 64
  · simp only [h, ↓reduceIte]
    exact List.getElem?_append_left (by omega)
  · simp only [h, ↓reduceIte]
    rw [List.getElem?_append_right (by omega), ha]

-- ============================================================================
-- PART 2: `sql_btree_bsearch_x86` (86 B Verbatim Bytes) Behavioral Refinement
-- ============================================================================

def sqlBtreeBsearchX86Bytes_seg0 : List UInt8 := [
  0x31, 0xC0, 0x48, 0x89, 0xF1, 0x48, 0x85, 0xC9, 0x0F, 0x84, 0x44, 0x00, 0x00, 0x00, 0x49, 0x89,
  0xC8, 0x49, 0x29, 0xC0, 0x49, 0xC1, 0xE8, 0x01, 0x49, 0x01, 0xC0, 0x4E, 0x8B, 0x0C, 0xC7, 0x4D,
  0x8D, 0x50, 0x01, 0x49, 0x39, 0xD1, 0x49, 0x0F, 0x4C, 0xC2, 0x49, 0x0F, 0x4D, 0xC8, 0x48, 0x39,
  0xC8, 0x0F, 0x82, 0xD7, 0xFF, 0xFF, 0xFF, 0x48, 0x39, 0xF0, 0x0F, 0x83, 0x12, 0x00, 0x00, 0x00
]

def sqlBtreeBsearchX86Bytes_seg1 : List UInt8 := [
  0x4C, 0x8B, 0x0C, 0xC7, 0x49, 0x89, 0xC2, 0x49, 0xF7, 0xD2, 0x49, 0x39, 0xD1, 0x49, 0x0F, 0x45,
  0xC2, 0xC3, 0x48, 0xF7, 0xD0, 0xC3
]

def sqlBtreeBsearchX86Bytes : List UInt8 :=
  sqlBtreeBsearchX86Bytes_seg0 ++ sqlBtreeBsearchX86Bytes_seg1

def sqlBtreeCode (i : Nat) : Option UInt8 :=
  match i / 64 with
  | 0 => sqlBtreeBsearchX86Bytes_seg0[i % 64]?
  | 1 => sqlBtreeBsearchX86Bytes_seg1[i % 64]?
  | _ => none

private theorem sqlBtreeCode_eq (i : Nat) : sqlBtreeBsearchX86Bytes[i]? = sqlBtreeCode i := by
  unfold sqlBtreeBsearchX86Bytes sqlBtreeCode
  have h0 : sqlBtreeBsearchX86Bytes_seg0.length = 64 := rfl
  have h1 : sqlBtreeBsearchX86Bytes_seg1.length = 22 := rfl
  rw [list_getElem?_append_64 h0]
  by_cases c0 : i < 64
  · simp [c0, Nat.div_eq_of_lt c0, Nat.mod_eq_of_lt c0]
  · simp only [c0, ↓reduceIte]
    by_cases c1 : i < 128
    · have hd : i / 64 = 1 := by omega
      have hm : i % 64 = i - 64 := by omega
      simp [hd, hm]
    · have hNone : sqlBtreeBsearchX86Bytes_seg1[i - 64]? = none := List.getElem?_eq_none (by omega)
      rw [hNone]
      cases hq : i / 64 with
      | zero => omega
      | succ n1 => cases n1 with
        | zero => omega
        | succ _ => rfl

-- Factored per-instruction decode lemmas for `sql_btree_bsearch_x86` (25 instructions, 86 B)
private theorem bt_dec_0  : decodeX86Sql sqlBtreeCode 0  = some (.xor32RR .rax .rax, 2) := rfl
private theorem bt_dec_2  : decodeX86Sql sqlBtreeCode 2  = some (.mov64RR .rcx .rsi, 3) := rfl
private theorem bt_dec_5  : decodeX86Sql sqlBtreeCode 5  = some (.test64RR .rcx .rcx, 3) := rfl
private theorem bt_dec_8  : decodeX86Sql sqlBtreeCode 8  = some (.jccRel32 .e 68, 6) := rfl
private theorem bt_dec_14 : decodeX86Sql sqlBtreeCode 14 = some (.mov64RR .r8 .rcx, 3) := rfl
private theorem bt_dec_17 : decodeX86Sql sqlBtreeCode 17 = some (.sub64RR .r8 .rax, 3) := rfl
private theorem bt_dec_20 : decodeX86Sql sqlBtreeCode 20 = some (.shr64Imm8 .r8 1, 4) := rfl
private theorem bt_dec_24 : decodeX86Sql sqlBtreeCode 24 = some (.add64RR .r8 .rax, 3) := rfl
private theorem bt_dec_27 : decodeX86Sql sqlBtreeCode 27 = some (.load64Indexed8 .r9 .rdi .r8, 4) := rfl
private theorem bt_dec_31 : decodeX86Sql sqlBtreeCode 31 = some (.lea64Disp8 .r10 .r8 1, 4) := rfl
private theorem bt_dec_35 : decodeX86Sql sqlBtreeCode 35 = some (.cmp64RR .r9 .rdx, 3) := rfl
private theorem bt_dec_38 : decodeX86Sql sqlBtreeCode 38 = some (.cmov64RR .l .rax .r10, 4) := rfl
private theorem bt_dec_42 : decodeX86Sql sqlBtreeCode 42 = some (.cmov64RR .ge .rcx .r8, 4) := rfl
private theorem bt_dec_46 : decodeX86Sql sqlBtreeCode 46 = some (.cmp64RR .rax .rcx, 3) := rfl
private theorem bt_dec_49 : decodeX86Sql sqlBtreeCode 49 = some (.jccRel32 .b (-41), 6) := rfl
private theorem bt_dec_55 : decodeX86Sql sqlBtreeCode 55 = some (.cmp64RR .rax .rsi, 3) := rfl
private theorem bt_dec_58 : decodeX86Sql sqlBtreeCode 58 = some (.jccRel32 .ae 18, 6) := rfl
private theorem bt_dec_64 : decodeX86Sql sqlBtreeCode 64 = some (.load64Indexed8 .r9 .rdi .rax, 4) := rfl
private theorem bt_dec_68 : decodeX86Sql sqlBtreeCode 68 = some (.mov64RR .r10 .rax, 3) := rfl
private theorem bt_dec_71 : decodeX86Sql sqlBtreeCode 71 = some (.not64 .r10, 3) := rfl
private theorem bt_dec_74 : decodeX86Sql sqlBtreeCode 74 = some (.cmp64RR .r9 .rdx, 3) := rfl
private theorem bt_dec_77 : decodeX86Sql sqlBtreeCode 77 = some (.cmov64RR .ne .rax .r10, 4) := rfl
private theorem bt_ret_81 : sqlBtreeCode 81 = some 0xC3 := rfl
private theorem bt_dec_82 : decodeX86Sql sqlBtreeCode 82 = some (.not64 .rax, 3) := rfl
private theorem bt_ret_85 : sqlBtreeCode 85 = some 0xC3 := rfl

-- Non-ret byte lemmas for `sql_btree_bsearch_x86`
private theorem bt_nr_0  : sqlBtreeCode 0  ≠ some 0xC3 := by decide
private theorem bt_nr_2  : sqlBtreeCode 2  ≠ some 0xC3 := by decide
private theorem bt_nr_5  : sqlBtreeCode 5  ≠ some 0xC3 := by decide
private theorem bt_nr_8  : sqlBtreeCode 8  ≠ some 0xC3 := by decide
private theorem bt_nr_14 : sqlBtreeCode 14 ≠ some 0xC3 := by decide
private theorem bt_nr_17 : sqlBtreeCode 17 ≠ some 0xC3 := by decide
private theorem bt_nr_20 : sqlBtreeCode 20 ≠ some 0xC3 := by decide
private theorem bt_nr_24 : sqlBtreeCode 24 ≠ some 0xC3 := by decide
private theorem bt_nr_27 : sqlBtreeCode 27 ≠ some 0xC3 := by decide
private theorem bt_nr_31 : sqlBtreeCode 31 ≠ some 0xC3 := by decide
private theorem bt_nr_35 : sqlBtreeCode 35 ≠ some 0xC3 := by decide
private theorem bt_nr_38 : sqlBtreeCode 38 ≠ some 0xC3 := by decide
private theorem bt_nr_42 : sqlBtreeCode 42 ≠ some 0xC3 := by decide
private theorem bt_nr_46 : sqlBtreeCode 46 ≠ some 0xC3 := by decide
private theorem bt_nr_49 : sqlBtreeCode 49 ≠ some 0xC3 := by decide
private theorem bt_nr_55 : sqlBtreeCode 55 ≠ some 0xC3 := by decide
private theorem bt_nr_58 : sqlBtreeCode 58 ≠ some 0xC3 := by decide
private theorem bt_nr_64 : sqlBtreeCode 64 ≠ some 0xC3 := by decide
private theorem bt_nr_68 : sqlBtreeCode 68 ≠ some 0xC3 := by decide
private theorem bt_nr_71 : sqlBtreeCode 71 ≠ some 0xC3 := by decide
private theorem bt_nr_74 : sqlBtreeCode 74 ≠ some 0xC3 := by decide
private theorem bt_nr_77 : sqlBtreeCode 77 ≠ some 0xC3 := by decide
private theorem bt_nr_82 : sqlBtreeCode 82 ≠ some 0xC3 := by decide

/-- Pure mathematical SQLite B-tree lower-bound specification over any array `keys : Nat → Int`
of length `n`: counts the exact number of elements strictly less than `target` (for a sorted array,
this is the unique lower bound `lo` where `∀ i < lo, keys i < target` and `∀ i ≥ lo, target ≤ keys i`). -/
def sqlBtreeLowerBoundIdx (keys : Nat → Int) (target : Int) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      let prev := sqlBtreeLowerBoundIdx keys target k
      if keys k < target then prev + 1 else prev

/-- Exact SQLite B-tree search mathematical specification:
returns `(lo : Int)` if `lo < n ∧ keys lo = target`, else `-((lo : Int) + 1)`. -/
def sqlBtreeLowerBoundSpec (keys : Nat → Int) (n : Nat) (target : Int) : Int :=
  let lo := sqlBtreeLowerBoundIdx keys target n
  if lo < n ∧ keys lo = target then (lo : Int) else -((lo : Int) + 1)

private theorem sqlBtreeLowerBoundIdx_unique (keys : Nat → Int) (n : Nat) (target : Int)
    (hSorted : ∀ i j, i < j → j < n → keys i ≤ keys j)
    (p : Nat) (hp : p ≤ n)
    (hLeft : ∀ i, i < p → keys i < target)
    (hRight : ∀ i, p ≤ i → i < n → target ≤ keys i) :
    p = sqlBtreeLowerBoundIdx keys target n := by
  induction n generalizing p with
  | zero =>
      simp only [sqlBtreeLowerBoundIdx]
      omega
  | succ m ih =>
      unfold sqlBtreeLowerBoundIdx
      by_cases hlast : keys m < target
      · simp only [hlast, ↓reduceIte]
        have hpm : p = m + 1 := by
          by_cases hle : p ≤ m
          · have h1 := hRight m hle (by omega); omega
          · omega
        subst hpm
        have hrec := ih (fun i j hij hjm => hSorted i j hij (by omega)) m
          (Nat.le_refl m)
          (fun i hi => hLeft i (by omega))
          (fun i hi1 hi2 => by omega)
        omega
      · simp only [hlast, ↓reduceIte]
        have hpm : p ≤ m := by
          by_cases hgt : m < p
          · have h1 := hLeft m hgt; omega
          · omega
        exact ih (fun i j hij hjm => hSorted i j hij (by omega)) p hpm hLeft
          (fun i hi1 hi2 => hRight i hi1 (by omega))

/-- One iteration of the branchless `cmovl`/`cmovge` loop body at `rip = 14` (11 instructions). -/
private theorem bt_loop_body_step
    (keys : Nat → Int) (base n lo hi : Nat) (target : Int)
    (hLoLtHi : lo < hi) (hHiLe : hi ≤ n) (hN : n < 2 ^ 61) (hAddr : base + n * 8 < sqlPow64)
    (hTargetLo : -(sqlPow63 : Int) ≤ target) (hTargetHi : target < (sqlPow63 : Int))
    (mem0 : Nat → UInt8)
    (hKeysMem : ∀ i, i < n → toSigned64 (readMemU64 mem0 (base + i * 8)) = keys i)
    (rf : SqlRegFile) (fl : SqlFlags)
    (hRdi : rf.rdi = UInt64.ofNat base)
    (_hRsi : rf.rsi = UInt64.ofNat n)
    (hRdx : rf.rdx = ofSigned64 target)
    (hRax : rf.rax = UInt64.ofNat lo)
    (hRcx : rf.rcx = UInt64.ofNat hi)
    (fuel : Nat) :
    let mid := lo + (hi - lo) / 2
    let lo' := if keys mid < target then mid + 1 else lo
    let hi' := if keys mid < target then hi else mid
    let nextRip := if lo' < hi' then 14 else 55
    ∃ rf' fl',
      execX86Sql (fuel + 11) sqlBtreeCode { regs := rf, flags := fl, mem := mem0, rip := 14 } =
      execX86Sql fuel sqlBtreeCode { regs := rf', flags := fl', mem := mem0, rip := nextRip } ∧
      rf'.rdi = rf.rdi ∧ rf'.rsi = rf.rsi ∧ rf'.rdx = rf.rdx ∧
      rf'.rax = UInt64.ofNat lo' ∧ rf'.rcx = UInt64.ofNat hi' ∧
      sysvCalleeSavedEq rf' rf := by
  have hPow61 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
  let mid : Nat := lo + (hi - lo) / 2
  have hMidLtHi : mid < hi := by omega
  have hMidLtN : mid < n := by omega
  have hMidLt64 : mid < sqlPow64 := by unfold sqlPow64; omega
  have hMid1Lt64 : mid + 1 < sqlPow64 := by unfold sqlPow64; omega
  have hHiLt64 : hi < sqlPow64 := by unfold sqlPow64; omega
  have hLoLt64 : lo < sqlPow64 := by unfold sqlPow64; omega
  have hSub : UInt64.ofNat hi - UInt64.ofNat lo = UInt64.ofNat (hi - lo) :=
    uint64_sub_ofNat hi lo (by omega) hHiLt64
  have hShr : UInt64.ofNat (hi - lo) >>> (1 : UInt64) = UInt64.ofNat ((hi - lo) / 2) :=
    uint64_shr1_ofNat (hi - lo) (by omega)
  have hAdd : UInt64.ofNat ((hi - lo) / 2) + UInt64.ofNat lo = UInt64.ofNat mid := by
    rw [uint64_add_ofNat _ _ (by omega)]; congr 1; omega
  have hLoadAddr : (UInt64.ofNat base + UInt64.ofNat mid * 8).toNat = base + mid * 8 :=
    uint64_addr_indexed8 base mid (by omega)
  have hLea : UInt64.ofNat mid + imm64OfInt 1 = UInt64.ofNat (mid + 1) := by
    have h1 : imm64OfInt 1 = UInt64.ofNat 1 := rfl
    rw [h1]; exact uint64_add_ofNat mid 1 hMid1Lt64
  let keyVal : UInt64 := readMemU64 mem0 (base + mid * 8)
  have hKeySigned : toSigned64 keyVal = keys mid := hKeysMem mid hMidLtN
  have hTargetSigned : toSigned64 (ofSigned64 target) = target :=
    toSigned64_ofSigned64 target hTargetLo hTargetHi
  let flCmp : SqlFlags := cmpFlags64 keyVal (ofSigned64 target)
  have hSlt : SqlCond.eval flCmp .l = decide (keys mid < target) := by
    unfold SqlCond.eval; rw [cmpFlags64_slt, hKeySigned, hTargetSigned]
  have hSge : SqlCond.eval flCmp .ge = decide (target ≤ keys mid) := by
    unfold SqlCond.eval; rw [cmpFlags64_sge, hKeySigned, hTargetSigned]
  -- Flat step-by-step state transitions (O(1) proof term per instruction!)
  let rf1 : SqlRegFile := { rf with r8 := UInt64.ofNat hi }
  let rf2 : SqlRegFile := { rf with r8 := UInt64.ofNat (hi - lo) }
  let rf3 : SqlRegFile := { rf with r8 := UInt64.ofNat ((hi - lo) / 2) }
  let rf4 : SqlRegFile := { rf with r8 := UInt64.ofNat mid }
  let rf5 : SqlRegFile := { rf with r8 := UInt64.ofNat mid, r9 := keyVal }
  let rf6 : SqlRegFile := { rf with r8 := UInt64.ofNat mid, r9 := keyVal, r10 := UInt64.ofNat (mid + 1) }
  have s14 : stepX86Sql sqlBtreeCode { regs := rf, flags := fl, mem := mem0, rip := 14 } =
      some { regs := rf1, flags := fl, mem := mem0, rip := 17 } := by
    rw [stepX86Sql_of_decode _ _ _ _ bt_dec_14]; simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, hRcx, rf1]
  have s17 : stepX86Sql sqlBtreeCode { regs := rf1, flags := fl, mem := mem0, rip := 17 } =
      some { regs := rf2, flags := cmpFlags64 (UInt64.ofNat hi) (UInt64.ofNat lo), mem := mem0, rip := 20 } := by
    rw [stepX86Sql_of_decode _ _ _ _ bt_dec_17]; simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, hRax, hSub, rf1, rf2]
  have s20 : stepX86Sql sqlBtreeCode { regs := rf2, flags := cmpFlags64 (UInt64.ofNat hi) (UInt64.ofNat lo), mem := mem0, rip := 20 } =
      some { regs := rf3, flags := logicFlags64 (UInt64.ofNat ((hi - lo) / 2)), mem := mem0, rip := 24 } := by
    rw [stepX86Sql_of_decode _ _ _ _ bt_dec_20]
    simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, show UInt64.ofNat ((1 : UInt8).toNat % 64) = (1 : UInt64) from rfl, hShr, rf2, rf3]
  have s24 : stepX86Sql sqlBtreeCode { regs := rf3, flags := logicFlags64 (UInt64.ofNat ((hi - lo) / 2)), mem := mem0, rip := 24 } =
      some { regs := rf4, flags := addFlags64 (UInt64.ofNat ((hi - lo) / 2)) (UInt64.ofNat lo), mem := mem0, rip := 27 } := by
    rw [stepX86Sql_of_decode _ _ _ _ bt_dec_24]; simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, hRax, hAdd, rf3, rf4]
  have s27 : stepX86Sql sqlBtreeCode { regs := rf4, flags := addFlags64 (UInt64.ofNat ((hi - lo) / 2)) (UInt64.ofNat lo), mem := mem0, rip := 27 } =
      some { regs := rf5, flags := addFlags64 (UInt64.ofNat ((hi - lo) / 2)) (UInt64.ofNat lo), mem := mem0, rip := 31 } := by
    rw [stepX86Sql_of_decode _ _ _ _ bt_dec_27]; simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, hRdi, hLoadAddr, rf4, rf5, keyVal]
  have s31 : stepX86Sql sqlBtreeCode { regs := rf5, flags := addFlags64 (UInt64.ofNat ((hi - lo) / 2)) (UInt64.ofNat lo), mem := mem0, rip := 31 } =
      some { regs := rf6, flags := addFlags64 (UInt64.ofNat ((hi - lo) / 2)) (UInt64.ofNat lo), mem := mem0, rip := 35 } := by
    rw [stepX86Sql_of_decode _ _ _ _ bt_dec_31]; simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, hLea, rf5, rf6]
  have s35 : stepX86Sql sqlBtreeCode { regs := rf6, flags := addFlags64 (UInt64.ofNat ((hi - lo) / 2)) (UInt64.ofNat lo), mem := mem0, rip := 35 } =
      some { regs := rf6, flags := flCmp, mem := mem0, rip := 38 } := by
    rw [stepX86Sql_of_decode _ _ _ _ bt_dec_35]; simp only [execSqlOp, SqlRegFile.get, hRdx, rf6, flCmp]
  rw [show fuel + 11 = (fuel + 10) + 1 by omega, execX86Sql_step _ _ _ _ bt_nr_14 s14,
      show fuel + 10 = (fuel + 9) + 1 by omega,  execX86Sql_step _ _ _ _ bt_nr_17 s17,
      show fuel + 9 = (fuel + 8) + 1 by omega,   execX86Sql_step _ _ _ _ bt_nr_20 s20,
      show fuel + 8 = (fuel + 7) + 1 by omega,   execX86Sql_step _ _ _ _ bt_nr_24 s24,
      show fuel + 7 = (fuel + 6) + 1 by omega,   execX86Sql_step _ _ _ _ bt_nr_27 s27,
      show fuel + 6 = (fuel + 5) + 1 by omega,   execX86Sql_step _ _ _ _ bt_nr_31 s31,
      show fuel + 5 = (fuel + 4) + 1 by omega,   execX86Sql_step _ _ _ _ bt_nr_35 s35]
  by_cases hCmp : keys mid < target
  · have hSltT : SqlCond.eval flCmp .l = true := by rw [hSlt]; exact decide_eq_true hCmp
    have hSgeF : SqlCond.eval flCmp .ge = false := by rw [hSge]; exact decide_eq_false (by omega)
    let rf7 : SqlRegFile := { rf6 with rax := UInt64.ofNat (mid + 1) }
    have s38 : stepX86Sql sqlBtreeCode { regs := rf6, flags := flCmp, mem := mem0, rip := 38 } =
        some { regs := rf7, flags := flCmp, mem := mem0, rip := 42 } := by
      rw [stepX86Sql_of_decode _ _ _ _ bt_dec_38]; simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, hSltT, ↓reduceIte, rf6, rf7]
    have s42 : stepX86Sql sqlBtreeCode { regs := rf7, flags := flCmp, mem := mem0, rip := 42 } =
        some { regs := rf7, flags := flCmp, mem := mem0, rip := 46 } := by
      rw [stepX86Sql_of_decode _ _ _ _ bt_dec_42]; simp only [execSqlOp, hSgeF, Bool.false_eq_true, ↓reduceIte]
    let flLoop : SqlFlags := cmpFlags64 (UInt64.ofNat (mid + 1)) (UInt64.ofNat hi)
    have s46 : stepX86Sql sqlBtreeCode { regs := rf7, flags := flCmp, mem := mem0, rip := 46 } =
        some { regs := rf7, flags := flLoop, mem := mem0, rip := 49 } := by
      rw [stepX86Sql_of_decode _ _ _ _ bt_dec_46]; simp only [execSqlOp, SqlRegFile.get, hRcx, rf7, rf6, flLoop]
    have hCf : SqlCond.eval flLoop .b = decide (mid + 1 < hi) := by
      unfold SqlCond.eval flLoop cmpFlags64; dsimp only
      rw [uint64_ofNat_toNat _ hMid1Lt64, uint64_ofNat_toNat _ hHiLt64]
    rw [show fuel + 4 = (fuel + 3) + 1 by omega, execX86Sql_step _ _ _ _ bt_nr_38 s38,
        show fuel + 3 = (fuel + 2) + 1 by omega, execX86Sql_step _ _ _ _ bt_nr_42 s42,
        show fuel + 2 = (fuel + 1) + 1 by omega, execX86Sql_step _ _ _ _ bt_nr_46 s46]
    by_cases hCont : mid + 1 < hi
    · have s49 : stepX86Sql sqlBtreeCode { regs := rf7, flags := flLoop, mem := mem0, rip := 49 } =
          some { regs := rf7, flags := flLoop, mem := mem0, rip := 14 } := by
        rw [stepX86Sql_of_decode _ _ _ _ bt_dec_49]
        exact execSqlOp_jcc_true _ .b (-41) 6 14 (by rw [hCf]; exact decide_eq_true hCont) rfl
      rw [execX86Sql_step _ _ _ _ bt_nr_49 s49]
      dsimp only; simp only [show keys (lo + (hi - lo) / 2) < target from hCmp, ↓reduceIte,
        show lo + (hi - lo) / 2 + 1 < hi from hCont]
      exact ⟨rf7, flLoop, rfl, rfl, rfl, rfl, rfl, hRcx, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · have s49 : stepX86Sql sqlBtreeCode { regs := rf7, flags := flLoop, mem := mem0, rip := 49 } =
          some { regs := rf7, flags := flLoop, mem := mem0, rip := 55 } := by
        rw [stepX86Sql_of_decode _ _ _ _ bt_dec_49]
        exact execSqlOp_jcc_false _ .b (-41) 6 (by rw [hCf]; exact decide_eq_false hCont)
      rw [execX86Sql_step _ _ _ _ bt_nr_49 s49]
      dsimp only; simp only [show keys (lo + (hi - lo) / 2) < target from hCmp, ↓reduceIte,
        show ¬ (lo + (hi - lo) / 2 + 1 < hi) from hCont]
      exact ⟨rf7, flLoop, rfl, rfl, rfl, rfl, rfl, hRcx, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have hSltF : SqlCond.eval flCmp .l = false := by rw [hSlt]; exact decide_eq_false hCmp
    have hSgeT : SqlCond.eval flCmp .ge = true := by rw [hSge]; exact decide_eq_true (by omega)
    let rf7 : SqlRegFile := { rf6 with rcx := UInt64.ofNat mid }
    have s38 : stepX86Sql sqlBtreeCode { regs := rf6, flags := flCmp, mem := mem0, rip := 38 } =
        some { regs := rf6, flags := flCmp, mem := mem0, rip := 42 } := by
      rw [stepX86Sql_of_decode _ _ _ _ bt_dec_38]; simp only [execSqlOp, hSltF, Bool.false_eq_true, ↓reduceIte]
    have s42 : stepX86Sql sqlBtreeCode { regs := rf6, flags := flCmp, mem := mem0, rip := 42 } =
        some { regs := rf7, flags := flCmp, mem := mem0, rip := 46 } := by
      rw [stepX86Sql_of_decode _ _ _ _ bt_dec_42]; simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, hSgeT, ↓reduceIte, rf6, rf7]
    let flLoop : SqlFlags := cmpFlags64 (UInt64.ofNat lo) (UInt64.ofNat mid)
    have s46 : stepX86Sql sqlBtreeCode { regs := rf7, flags := flCmp, mem := mem0, rip := 46 } =
        some { regs := rf7, flags := flLoop, mem := mem0, rip := 49 } := by
      rw [stepX86Sql_of_decode _ _ _ _ bt_dec_46]; simp only [execSqlOp, SqlRegFile.get, hRax, rf7, rf6, flLoop]
    have hCf : SqlCond.eval flLoop .b = decide (lo < mid) := by
      unfold SqlCond.eval flLoop cmpFlags64; dsimp only
      rw [uint64_ofNat_toNat _ hLoLt64, uint64_ofNat_toNat _ hMidLt64]
    rw [show fuel + 4 = (fuel + 3) + 1 by omega, execX86Sql_step _ _ _ _ bt_nr_38 s38,
        show fuel + 3 = (fuel + 2) + 1 by omega, execX86Sql_step _ _ _ _ bt_nr_42 s42,
        show fuel + 2 = (fuel + 1) + 1 by omega, execX86Sql_step _ _ _ _ bt_nr_46 s46]
    by_cases hCont : lo < mid
    · have s49 : stepX86Sql sqlBtreeCode { regs := rf7, flags := flLoop, mem := mem0, rip := 49 } =
          some { regs := rf7, flags := flLoop, mem := mem0, rip := 14 } := by
        rw [stepX86Sql_of_decode _ _ _ _ bt_dec_49]
        exact execSqlOp_jcc_true _ .b (-41) 6 14 (by rw [hCf]; exact decide_eq_true hCont) rfl
      rw [execX86Sql_step _ _ _ _ bt_nr_49 s49]
      dsimp only; simp only [show ¬ (keys (lo + (hi - lo) / 2) < target) from hCmp, ↓reduceIte,
        show lo < lo + (hi - lo) / 2 from hCont]
      exact ⟨rf7, flLoop, rfl, rfl, rfl, rfl, hRax, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · have s49 : stepX86Sql sqlBtreeCode { regs := rf7, flags := flLoop, mem := mem0, rip := 49 } =
          some { regs := rf7, flags := flLoop, mem := mem0, rip := 55 } := by
        rw [stepX86Sql_of_decode _ _ _ _ bt_dec_49]
        exact execSqlOp_jcc_false _ .b (-41) 6 (by rw [hCf]; exact decide_eq_false hCont)
      rw [execX86Sql_step _ _ _ _ bt_nr_49 s49]
      dsimp only; simp only [show ¬ (keys (lo + (hi - lo) / 2) < target) from hCmp, ↓reduceIte,
        show ¬ (lo < lo + (hi - lo) / 2) from hCont]
      exact ⟨rf7, flLoop, rfl, rfl, rfl, rfl, hRax, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Post-loop finalization of `sql_btree_bsearch_x86` from `rip = 55` (at most 9 steps to `ret`).
Parameterized by symbolic `fuel` so `execX86Sql` never unfolds symbolically in kernel WHNF. -/
private theorem bt_post_loop
    (keys : Nat → Int) (base n p : Nat) (target : Int)
    (hSorted : ∀ i j, i < j → j < n → keys i ≤ keys j)
    (hP : p ≤ n) (hN : n < 2 ^ 61) (hAddr : base + n * 8 < sqlPow64)
    (hTargetLo : -(sqlPow63 : Int) ≤ target) (hTargetHi : target < (sqlPow63 : Int))
    (hLeft : ∀ i, i < p → keys i < target)
    (hRight : ∀ i, p ≤ i → i < n → target ≤ keys i)
    (mem0 : Nat → UInt8)
    (hKeysMem : ∀ i, i < n → toSigned64 (readMemU64 mem0 (base + i * 8)) = keys i)
    (rf : SqlRegFile) (fl : SqlFlags)
    (hRdi : rf.rdi = UInt64.ofNat base)
    (hRsi : rf.rsi = UInt64.ofNat n)
    (hRdx : rf.rdx = ofSigned64 target)
    (hRax : rf.rax = UInt64.ofNat p)
    (fuel : Nat) :
    ∃ stFinal,
      execX86Sql (fuel + 10) sqlBtreeCode { regs := rf, flags := fl, mem := mem0, rip := 55 } = some stFinal ∧
      toSigned64 stFinal.regs.rax = sqlBtreeLowerBoundSpec keys n target ∧
      sysvCalleeSavedEq stFinal.regs rf ∧
      stFinal.mem = mem0 := by
  cases rf with | mk rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15 =>
  dsimp only at hRdi hRsi hRdx hRax
  subst hRdi; subst hRsi; subst hRdx; subst hRax
  have hPow61_63 : (2 ^ 61 : Nat) < sqlPow63 := by decide
  have hPow63_64 : sqlPow63 < sqlPow64 := by decide
  have hPLt63 : p < sqlPow63 := Nat.lt_of_le_of_lt hP (Nat.lt_trans hN hPow61_63)
  have hPLt64 : p < sqlPow64 := Nat.lt_trans hPLt63 hPow63_64
  have hNLt64 : n < sqlPow64 := Nat.lt_trans (Nat.lt_trans hN hPow61_63) hPow63_64
  have hPUnique : p = sqlBtreeLowerBoundIdx keys target n :=
    sqlBtreeLowerBoundIdx_unique keys n target hSorted p hP hLeft hRight
  let flAe : SqlFlags := cmpFlags64 (UInt64.ofNat p) (UInt64.ofNat n)
  have s55 : stepX86Sql sqlBtreeCode
      ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem0, 55⟩ =
      some ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, r9, r10, r11, r12, r13, r14, r15⟩, flAe, mem0, 58⟩ := by
    rw [step_cmp64RR _ _ _ _ _ bt_dec_55]; dsimp only [SqlRegFile.get, flAe]
  have hAe : SqlCond.eval flAe .ae = decide (n ≤ p) := by
    unfold SqlCond.eval flAe cmpFlags64; dsimp only
    rw [uint64_ofNat_toNat p hPLt64, uint64_ofNat_toNat n hNLt64]
    by_cases h : p < n
    · simp only [h, decide_true, Bool.not_true, Nat.not_le.mpr h, decide_false]
    · simp only [h, decide_false, Bool.not_false, Nat.le_of_not_lt h, decide_true]
  by_cases hPn : p < n
  · have hAeF : SqlCond.eval flAe .ae = false := by rw [hAe]; exact decide_eq_false (Nat.not_le.mpr hPn)
    have hLoadAddr : (UInt64.ofNat base + UInt64.ofNat p * 8).toNat = base + p * 8 :=
      uint64_addr_indexed8 base p (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right 8 hP) base) hAddr)
    have hKeySigned0 : toSigned64 (readMemU64 mem0 (base + p * 8)) = keys p := hKeysMem p hPn
    generalize hKeyDef : readMemU64 mem0 (base + p * 8) = keyVal at hKeySigned0
    have hTargetSigned : toSigned64 (ofSigned64 target) = target :=
      toSigned64_ofSigned64 target hTargetLo hTargetHi
    let flNe : SqlFlags := cmpFlags64 keyVal (ofSigned64 target)
    have hNe : SqlCond.eval flNe .ne = decide (keys p ≠ target) := by
      unfold SqlCond.eval flNe; rw [cmpFlags64_zf]
      by_cases heq : keys p = target
      · have hEqU : keyVal = ofSigned64 target :=
          toSigned64_inj _ _ (by rw [hKeySigned0, hTargetSigned, heq])
        simp [heq, hEqU]
      · have hNeU : keyVal ≠ ofSigned64 target := fun hEqU => by
          apply heq; rw [← hKeySigned0, ← hTargetSigned, hEqU]
        simp [heq, hNeU]
    have s58 : stepX86Sql sqlBtreeCode
        ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, r9, r10, r11, r12, r13, r14, r15⟩, flAe, mem0, 58⟩ =
        some ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, r9, r10, r11, r12, r13, r14, r15⟩, flAe, mem0, 64⟩ := by
      rw [stepX86Sql_of_decode _ _ _ _ bt_dec_58]; exact execSqlOp_jcc_false _ .ae 18 6 hAeF
    have s64 : stepX86Sql sqlBtreeCode
        ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, r9, r10, r11, r12, r13, r14, r15⟩, flAe, mem0, 64⟩ =
        some ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, keyVal, r10, r11, r12, r13, r14, r15⟩, flAe, mem0, 68⟩ := by
      rw [step_load64Indexed8 _ _ _ _ _ _ bt_dec_64]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hLoadAddr, hKeyDef]
    have s68 : stepX86Sql sqlBtreeCode
        ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, keyVal, r10, r11, r12, r13, r14, r15⟩, flAe, mem0, 68⟩ =
        some ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, keyVal, UInt64.ofNat p, r11, r12, r13, r14, r15⟩, flAe, mem0, 71⟩ := by
      rw [step_mov64RR _ _ _ _ _ bt_dec_68]; dsimp only [SqlRegFile.get, SqlRegFile.set]
    have s71 : stepX86Sql sqlBtreeCode
        ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, keyVal, UInt64.ofNat p, r11, r12, r13, r14, r15⟩, flAe, mem0, 71⟩ =
        some ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, keyVal, ~~~(UInt64.ofNat p), r11, r12, r13, r14, r15⟩, flAe, mem0, 74⟩ := by
      rw [step_not64 _ _ _ _ bt_dec_71]; dsimp only [SqlRegFile.get, SqlRegFile.set]
    have s74 : stepX86Sql sqlBtreeCode
        ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, keyVal, ~~~(UInt64.ofNat p), r11, r12, r13, r14, r15⟩, flAe, mem0, 74⟩ =
        some ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, keyVal, ~~~(UInt64.ofNat p), r11, r12, r13, r14, r15⟩, flNe, mem0, 77⟩ := by
      rw [step_cmp64RR _ _ _ _ _ bt_dec_74]; dsimp only [SqlRegFile.get, flNe]
    by_cases hEq : keys p = target
    · have hNeF : SqlCond.eval flNe .ne = false := by rw [hNe]; exact decide_eq_false (fun h => h hEq)
      have s77 : stepX86Sql sqlBtreeCode
          ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, keyVal, ~~~(UInt64.ofNat p), r11, r12, r13, r14, r15⟩, flNe, mem0, 77⟩ =
          some ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, keyVal, ~~~(UInt64.ofNat p), r11, r12, r13, r14, r15⟩, flNe, mem0, 81⟩ := by
        rw [step_cmov64RR_false _ _ _ _ _ _ bt_dec_77 hNeF]
      have hExec : execX86Sql (fuel + 10) sqlBtreeCode
          ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem0, 55⟩ =
          some ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, keyVal, ~~~(UInt64.ofNat p), r11, r12, r13, r14, r15⟩, flNe, mem0, 81⟩ := by
        rw [show fuel + 10 = (fuel + 9) + 1 from rfl, execX86Sql_step _ _ _ _ bt_nr_55 s55,
            show fuel + 9 = (fuel + 8) + 1 from rfl,  execX86Sql_step _ _ _ _ bt_nr_58 s58,
            show fuel + 8 = (fuel + 7) + 1 from rfl,  execX86Sql_step _ _ _ _ bt_nr_64 s64,
            show fuel + 7 = (fuel + 6) + 1 from rfl,  execX86Sql_step _ _ _ _ bt_nr_68 s68,
            show fuel + 6 = (fuel + 5) + 1 from rfl,  execX86Sql_step _ _ _ _ bt_nr_71 s71,
            show fuel + 5 = (fuel + 4) + 1 from rfl,  execX86Sql_step _ _ _ _ bt_nr_74 s74,
            show fuel + 4 = (fuel + 3) + 1 from rfl,  execX86Sql_step _ _ _ _ bt_nr_77 s77,
            execX86Sql_ret (fuel + 3) sqlBtreeCode _ bt_ret_81]
      refine ⟨_, hExec, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      unfold sqlBtreeLowerBoundSpec; rw [← hPUnique]
      simp only [hPn, hEq, and_self, ↓reduceIte]
      exact toSigned64_ofNat_lt p hPLt63
    · have hNeT : SqlCond.eval flNe .ne = true := by rw [hNe]; exact decide_eq_true hEq
      have s77 : stepX86Sql sqlBtreeCode
          ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, keyVal, ~~~(UInt64.ofNat p), r11, r12, r13, r14, r15⟩, flNe, mem0, 77⟩ =
          some ⟨⟨~~~(UInt64.ofNat p), rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, keyVal, ~~~(UInt64.ofNat p), r11, r12, r13, r14, r15⟩, flNe, mem0, 81⟩ := by
        rw [step_cmov64RR_true _ _ _ _ _ _ bt_dec_77 hNeT]; dsimp only [SqlRegFile.get, SqlRegFile.set]
      have hExec : execX86Sql (fuel + 10) sqlBtreeCode
          ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem0, 55⟩ =
          some ⟨⟨~~~(UInt64.ofNat p), rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, keyVal, ~~~(UInt64.ofNat p), r11, r12, r13, r14, r15⟩, flNe, mem0, 81⟩ := by
        rw [show fuel + 10 = (fuel + 9) + 1 from rfl, execX86Sql_step _ _ _ _ bt_nr_55 s55,
            show fuel + 9 = (fuel + 8) + 1 from rfl,  execX86Sql_step _ _ _ _ bt_nr_58 s58,
            show fuel + 8 = (fuel + 7) + 1 from rfl,  execX86Sql_step _ _ _ _ bt_nr_64 s64,
            show fuel + 7 = (fuel + 6) + 1 from rfl,  execX86Sql_step _ _ _ _ bt_nr_68 s68,
            show fuel + 6 = (fuel + 5) + 1 from rfl,  execX86Sql_step _ _ _ _ bt_nr_71 s71,
            show fuel + 5 = (fuel + 4) + 1 from rfl,  execX86Sql_step _ _ _ _ bt_nr_74 s74,
            show fuel + 4 = (fuel + 3) + 1 from rfl,  execX86Sql_step _ _ _ _ bt_nr_77 s77,
            execX86Sql_ret (fuel + 3) sqlBtreeCode _ bt_ret_81]
      refine ⟨_, hExec, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      unfold sqlBtreeLowerBoundSpec; rw [← hPUnique]
      simp only [hEq, and_false, ↓reduceIte]
      exact toSigned64_not_ofNat p hPLt63
  · have hAeT : SqlCond.eval flAe .ae = true := by rw [hAe]; exact decide_eq_true (Nat.le_of_not_lt hPn)
    have s58 : stepX86Sql sqlBtreeCode
        ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, r9, r10, r11, r12, r13, r14, r15⟩, flAe, mem0, 58⟩ =
        some ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, r9, r10, r11, r12, r13, r14, r15⟩, flAe, mem0, 82⟩ := by
      rw [stepX86Sql_of_decode _ _ _ _ bt_dec_58]; exact execSqlOp_jcc_true _ .ae 18 6 82 hAeT rfl
    have s82 : stepX86Sql sqlBtreeCode
        ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, r9, r10, r11, r12, r13, r14, r15⟩, flAe, mem0, 82⟩ =
        some ⟨⟨~~~(UInt64.ofNat p), rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, r9, r10, r11, r12, r13, r14, r15⟩, flAe, mem0, 85⟩ := by
      rw [step_not64 _ _ _ _ bt_dec_82]; dsimp only [SqlRegFile.get, SqlRegFile.set]
    have hExec : execX86Sql (fuel + 10) sqlBtreeCode
        ⟨⟨UInt64.ofNat p, rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem0, 55⟩ =
        some ⟨⟨~~~(UInt64.ofNat p), rcx, ofSigned64 target, rbx, rsp, rbp, UInt64.ofNat n, UInt64.ofNat base, r8, r9, r10, r11, r12, r13, r14, r15⟩, flAe, mem0, 85⟩ := by
      rw [show fuel + 10 = (fuel + 9) + 1 from rfl, execX86Sql_step _ _ _ _ bt_nr_55 s55,
          show fuel + 9 = (fuel + 8) + 1 from rfl,  execX86Sql_step _ _ _ _ bt_nr_58 s58,
          show fuel + 8 = (fuel + 7) + 1 from rfl,  execX86Sql_step _ _ _ _ bt_nr_82 s82,
          execX86Sql_ret (fuel + 7) sqlBtreeCode _ bt_ret_85]
    refine ⟨_, hExec, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    unfold sqlBtreeLowerBoundSpec; rw [← hPUnique]
    simp only [hPn, false_and, ↓reduceIte]
    exact toSigned64_not_ofNat p hPLt63

/-- Universal inductive loop invariant for `sql_btree_bsearch_x86` at `rip = 14`, by induction on
`bound ≥ hi - lo`. Directly executes the verbatim 86-byte binary via `execX86Sql`. -/
private theorem bt_loop_inv
    (keys : Nat → Int) (base n : Nat) (target : Int)
    (hSorted : ∀ i j, i < j → j < n → keys i ≤ keys j)
    (hN : n < 2 ^ 61) (hAddr : base + n * 8 < sqlPow64)
    (hTargetLo : -(sqlPow63 : Int) ≤ target) (hTargetHi : target < (sqlPow63 : Int))
    (mem0 : Nat → UInt8)
    (hKeysMem : ∀ i, i < n → toSigned64 (readMemU64 mem0 (base + i * 8)) = keys i)
    (bound : Nat) :
    ∀ (lo hi : Nat) (rf : SqlRegFile) (fl : SqlFlags),
      lo < hi → hi ≤ n → hi - lo ≤ bound →
      (∀ i, i < lo → keys i < target) →
      (∀ i, hi ≤ i → i < n → target ≤ keys i) →
      rf.rdi = UInt64.ofNat base →
      rf.rsi = UInt64.ofNat n →
      rf.rdx = ofSigned64 target →
      rf.rax = UInt64.ofNat lo →
      rf.rcx = UInt64.ofNat hi →
      ∃ stFinal,
        execX86Sql (11 * bound + 10) sqlBtreeCode { regs := rf, flags := fl, mem := mem0, rip := 14 } = some stFinal ∧
        toSigned64 stFinal.regs.rax = sqlBtreeLowerBoundSpec keys n target ∧
        sysvCalleeSavedEq stFinal.regs rf ∧
        stFinal.mem = mem0 := by
  induction bound with
  | zero =>
      intro lo hi _ _ hLoLtHi _ hBound
      omega
  | succ b ih =>
      intro lo hi rf fl hLoLtHi hHiLe hBound hLeft hRight hRdi hRsi hRdx hRax hRcx
      have hStep := bt_loop_body_step keys base n lo hi target hLoLtHi hHiLe hN hAddr
        hTargetLo hTargetHi mem0 hKeysMem rf fl hRdi hRsi hRdx hRax hRcx (11 * b + 10)
      dsimp only at hStep
      rcases hStep with ⟨rf', fl', hExec, hRdi', hRsi', hRdx', hRax', hRcx', hCs'⟩
      have hMidLtHi : lo + (hi - lo) / 2 < hi := by omega
      have hMidLtN : lo + (hi - lo) / 2 < n := by omega
      have hFuelEq : 11 * (b + 1) + 10 = (11 * b + 10) + 11 := by omega
      rw [hFuelEq, hExec]
      by_cases hCmp : keys (lo + (hi - lo) / 2) < target
      · simp only [hCmp, ↓reduceIte] at hRax' hRcx' ⊢
        have hLeft' : ∀ i, i < lo + (hi - lo) / 2 + 1 → keys i < target := by
          intro i hiLt
          by_cases hEq : i = lo + (hi - lo) / 2
          · subst hEq; exact hCmp
          · have hLe := hSorted i (lo + (hi - lo) / 2) (by omega) hMidLtN; omega
        by_cases hCont : lo + (hi - lo) / 2 + 1 < hi
        · simp only [hCont, ↓reduceIte]
          have hRec := ih (lo + (hi - lo) / 2 + 1) hi rf' fl' hCont hHiLe (by omega)
            hLeft' hRight (hRdi'.trans hRdi) (hRsi'.trans hRsi) (hRdx'.trans hRdx) hRax' hRcx'
          rcases hRec with ⟨stFinal, hRun, hSpec, hCs2, hMem⟩
          exact ⟨stFinal, hRun, hSpec,
            ⟨hCs2.1.trans hCs'.1, hCs2.2.1.trans hCs'.2.1, hCs2.2.2.1.trans hCs'.2.2.1,
             hCs2.2.2.2.1.trans hCs'.2.2.2.1, hCs2.2.2.2.2.1.trans hCs'.2.2.2.2.1,
             hCs2.2.2.2.2.2.1.trans hCs'.2.2.2.2.2.1, hCs2.2.2.2.2.2.2.trans hCs'.2.2.2.2.2.2⟩, hMem⟩
        · simp only [hCont, ↓reduceIte]
          have hEq : lo + (hi - lo) / 2 + 1 = hi := by omega
          have hRight' : ∀ i, lo + (hi - lo) / 2 + 1 ≤ i → i < n → target ≤ keys i := by
            rw [hEq]; exact hRight
          have hPost := bt_post_loop keys base n (lo + (hi - lo) / 2 + 1) target hSorted
            (by omega) hN hAddr hTargetLo hTargetHi hLeft' hRight' mem0 hKeysMem rf' fl'
            (hRdi'.trans hRdi) (hRsi'.trans hRsi) (hRdx'.trans hRdx) hRax' (11 * b)
          rcases hPost with ⟨stFinal, hRun, hSpec, hCs2, hMem⟩
          exact ⟨stFinal, hRun, hSpec,
            ⟨hCs2.1.trans hCs'.1, hCs2.2.1.trans hCs'.2.1, hCs2.2.2.1.trans hCs'.2.2.1,
             hCs2.2.2.2.1.trans hCs'.2.2.2.1, hCs2.2.2.2.2.1.trans hCs'.2.2.2.2.1,
             hCs2.2.2.2.2.2.1.trans hCs'.2.2.2.2.2.1, hCs2.2.2.2.2.2.2.trans hCs'.2.2.2.2.2.2⟩, hMem⟩
      · simp only [hCmp, ↓reduceIte] at hRax' hRcx' ⊢
        have hRight' : ∀ i, lo + (hi - lo) / 2 ≤ i → i < n → target ≤ keys i := by
          intro i hiGe hiLtN
          by_cases hEq : i = lo + (hi - lo) / 2
          · subst hEq; omega
          · have hLe := hSorted (lo + (hi - lo) / 2) i (by omega) hiLtN; omega
        by_cases hCont : lo < lo + (hi - lo) / 2
        · simp only [hCont, ↓reduceIte]
          have hRec := ih lo (lo + (hi - lo) / 2) rf' fl' hCont (by omega) (by omega)
            hLeft hRight' (hRdi'.trans hRdi) (hRsi'.trans hRsi) (hRdx'.trans hRdx) hRax' hRcx'
          rcases hRec with ⟨stFinal, hRun, hSpec, hCs2, hMem⟩
          exact ⟨stFinal, hRun, hSpec,
            ⟨hCs2.1.trans hCs'.1, hCs2.2.1.trans hCs'.2.1, hCs2.2.2.1.trans hCs'.2.2.1,
             hCs2.2.2.2.1.trans hCs'.2.2.2.1, hCs2.2.2.2.2.1.trans hCs'.2.2.2.2.1,
             hCs2.2.2.2.2.2.1.trans hCs'.2.2.2.2.2.1, hCs2.2.2.2.2.2.2.trans hCs'.2.2.2.2.2.2⟩, hMem⟩
        · simp only [hCont, ↓reduceIte]
          have hEq : lo = lo + (hi - lo) / 2 := by omega
          have hRightLo : ∀ i, lo ≤ i → i < n → target ≤ keys i := by
            rw [hEq]; exact hRight'
          have hPost := bt_post_loop keys base n lo target hSorted
            (by omega) hN hAddr hTargetLo hTargetHi hLeft hRightLo mem0 hKeysMem rf' fl'
            (hRdi'.trans hRdi) (hRsi'.trans hRsi) (hRdx'.trans hRdx) hRax' (11 * b)
          rcases hPost with ⟨stFinal, hRun, hSpec, hCs2, hMem⟩
          exact ⟨stFinal, hRun, hSpec,
            ⟨hCs2.1.trans hCs'.1, hCs2.2.1.trans hCs'.2.1, hCs2.2.2.1.trans hCs'.2.2.1,
             hCs2.2.2.2.1.trans hCs'.2.2.2.1, hCs2.2.2.2.2.1.trans hCs'.2.2.2.2.1,
             hCs2.2.2.2.2.2.1.trans hCs'.2.2.2.2.2.1, hCs2.2.2.2.2.2.2.trans hCs'.2.2.2.2.2.2⟩, hMem⟩

/-- **MASTER BEHAVIORAL REFINEMENT THEOREM 1 (`sql_btree_bsearch_x86`, 86 verbatim bytes):**
Executing the exact verbatim 86-byte `sql_btree_bsearch_x86` machine code via `execX86Sql` on
ANY sorted `i64` key array `keys : Nat → Int` of ANY length `n < 2^61`, ANY symbolic `target`,
ANY arbitrary initial memory `mem0` (including arbitrary `stackMem0`), and ANY initial System V
callee-saved register state `(rbx, rbp, r12..r15, rsp)` and flags:
1. Halts cleanly on `ret` (`0xC3`) in at most `11 * n + 15` steps,
2. Returns the EXACT SQLite B-tree lower-bound specification `sqlBtreeLowerBoundSpec keys n target`
   (`lo` if `lo < n ∧ keys lo = target` else `-(lo + 1)`),
3. Preserves ALL 6 System V callee-saved GPRs (`rbx, rbp, r12..r15`) and `rsp` identically,
4. Performs ZERO writes to memory (`stFinal.mem = mem0`, leaving arbitrary `stackMem0` untouched). -/
theorem sqlBtreeBsearchX86_refines_spec
    (keys : Nat → Int) (base n : Nat) (target : Int)
    (hSorted : ∀ i j, i < j → j < n → keys i ≤ keys j)
    (hN : n < 2 ^ 61) (hAddr : base + n * 8 < sqlPow64)
    (hTargetLo : -(sqlPow63 : Int) ≤ target) (hTargetHi : target < (sqlPow63 : Int))
    (mem0 : Nat → UInt8)
    (hKeysMem : ∀ i, i < n → toSigned64 (readMemU64 mem0 (base + i * 8)) = keys i)
    (rf0 : SqlRegFile) (fl0 : SqlFlags)
    (hRdi : rf0.rdi = UInt64.ofNat base)
    (hRsi : rf0.rsi = UInt64.ofNat n)
    (hRdx : rf0.rdx = ofSigned64 target) :
    ∃ stFinal,
      execX86Sql (11 * n + 15) (fun i => sqlBtreeBsearchX86Bytes[i]?)
        { regs := rf0, flags := fl0, mem := mem0, rip := 0 } = some stFinal ∧
      toSigned64 stFinal.regs.rax = sqlBtreeLowerBoundSpec keys n target ∧
      sysvCalleeSavedEq stFinal.regs rf0 ∧
      stFinal.mem = mem0 := by
  have hFun : (fun i => sqlBtreeBsearchX86Bytes[i]?) = sqlBtreeCode := funext sqlBtreeCode_eq
  rw [hFun]
  have hPow61 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
  have hNLt64 : n < sqlPow64 := by unfold sqlPow64; omega
  have hZeroAnd : (UInt64.ofNat n &&& UInt64.ofNat n) = UInt64.ofNat n := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp
  have hXorZero : ((rf0.rax).toUInt32 ^^^ (rf0.rax).toUInt32).toUInt64 = UInt64.ofNat 0 := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((rf0.rax.toUInt32.toBitVec ^^^ rf0.rax.toUInt32.toBitVec).toNat) = 0
    simp
  have hZf : (logicFlags64 (UInt64.ofNat n)).zf = decide (n = 0) := by
    unfold logicFlags64
    dsimp only
    by_cases hn0 : n = 0
    · subst hn0; rfl
    · have hNe : UInt64.ofNat n ≠ 0 := fun h0 => by
        have h1 : (UInt64.ofNat n).toNat = 0 := by rw [h0]; rfl
        rw [uint64_ofNat_toNat n hNLt64] at h1; exact hn0 h1
      simp [hn0, beq_false_of_ne hNe]
  -- Flat entry transitions: pc 0 `xor eax, eax`, pc 2 `mov rcx, rsi`, pc 5 `test rcx, rcx`
  let rf1 : SqlRegFile := { rf0 with rax := UInt64.ofNat 0 }
  let rf2 : SqlRegFile := { rf0 with rax := UInt64.ofNat 0, rcx := UInt64.ofNat n }
  let flEntry : SqlFlags := logicFlags64 (UInt64.ofNat n)
  have s0 : stepX86Sql sqlBtreeCode { regs := rf0, flags := fl0, mem := mem0, rip := 0 } =
      some { regs := rf1, flags := logicFlags32 (rf0.rax.toUInt32 ^^^ rf0.rax.toUInt32), mem := mem0, rip := 2 } := by
    rw [stepX86Sql_of_decode _ _ _ _ bt_dec_0]; simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, hXorZero, rf1]
  have s2 : stepX86Sql sqlBtreeCode { regs := rf1, flags := logicFlags32 (rf0.rax.toUInt32 ^^^ rf0.rax.toUInt32), mem := mem0, rip := 2 } =
      some { regs := rf2, flags := logicFlags32 (rf0.rax.toUInt32 ^^^ rf0.rax.toUInt32), mem := mem0, rip := 5 } := by
    rw [stepX86Sql_of_decode _ _ _ _ bt_dec_2]; simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, hRsi, rf1, rf2]
  have s5 : stepX86Sql sqlBtreeCode { regs := rf2, flags := logicFlags32 (rf0.rax.toUInt32 ^^^ rf0.rax.toUInt32), mem := mem0, rip := 5 } =
      some { regs := rf2, flags := flEntry, mem := mem0, rip := 8 } := by
    rw [stepX86Sql_of_decode _ _ _ _ bt_dec_5]; simp only [execSqlOp, SqlRegFile.get, hZeroAnd, rf2, flEntry]
  by_cases hn0 : n = 0
  · subst hn0
    let rf3 : SqlRegFile := { rf2 with rax := ~~~(UInt64.ofNat 0) }
    have s8 : stepX86Sql sqlBtreeCode { regs := rf2, flags := flEntry, mem := mem0, rip := 8 } =
        some { regs := rf2, flags := flEntry, mem := mem0, rip := 82 } := by
      rw [stepX86Sql_of_decode _ _ _ _ bt_dec_8]
      exact execSqlOp_jcc_true _ .e 68 6 82 (by unfold SqlCond.eval; rw [hZf]; rfl) rfl
    have s82 : stepX86Sql sqlBtreeCode { regs := rf2, flags := flEntry, mem := mem0, rip := 82 } =
        some { regs := rf3, flags := flEntry, mem := mem0, rip := 85 } := by
      rw [stepX86Sql_of_decode _ _ _ _ bt_dec_82]; simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, rf2, rf3]
    have hExec : execX86Sql 15 sqlBtreeCode { regs := rf0, flags := fl0, mem := mem0, rip := 0 } =
        some { regs := rf3, flags := flEntry, mem := mem0, rip := 85 } :=
      (execX86Sql_step 14 _ _ _ bt_nr_0 s0).trans <|
      (execX86Sql_step 13 _ _ _ bt_nr_2 s2).trans <|
      (execX86Sql_step 12 _ _ _ bt_nr_5 s5).trans <|
      (execX86Sql_step 11 _ _ _ bt_nr_8 s8).trans <|
      (execX86Sql_step 10 _ _ _ bt_nr_82 s82).trans <|
      execX86Sql_ret 10 sqlBtreeCode _ bt_ret_85
    refine ⟨_, hExec, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    unfold sqlBtreeLowerBoundSpec sqlBtreeLowerBoundIdx
    simp only [Nat.not_lt_zero, false_and, ↓reduceIte, rf3]
    exact toSigned64_not_ofNat 0 (by unfold sqlPow63; omega)
  · have hPos : 0 < n := by omega
    have s8 : stepX86Sql sqlBtreeCode { regs := rf2, flags := flEntry, mem := mem0, rip := 8 } =
        some { regs := rf2, flags := flEntry, mem := mem0, rip := 14 } := by
      rw [stepX86Sql_of_decode _ _ _ _ bt_dec_8]
      exact execSqlOp_jcc_false _ .e 68 6 (by unfold SqlCond.eval; rw [hZf]; exact decide_eq_false hn0)
    rw [show 11 * n + 15 = (11 * n + 14) + 1 by omega, execX86Sql_step _ _ _ _ bt_nr_0 s0,
        show 11 * n + 14 = (11 * n + 13) + 1 by omega, execX86Sql_step _ _ _ _ bt_nr_2 s2,
        show 11 * n + 13 = (11 * n + 12) + 1 by omega, execX86Sql_step _ _ _ _ bt_nr_5 s5,
        show 11 * n + 12 = (11 * n + 11) + 1 by omega, execX86Sql_step _ _ _ _ bt_nr_8 s8]
    have hLoop := bt_loop_inv keys base n target hSorted hN hAddr hTargetLo hTargetHi mem0 hKeysMem
      n 0 n rf2 flEntry hPos (Nat.le_refl n) (by omega)
      (fun i hi => by omega) (fun i hi1 hi2 => by omega)
      hRdi hRsi hRdx rfl rfl
    rcases hLoop with ⟨stFinal, hRun, hSpec, hCs, hMem⟩
    exact ⟨stFinal, execX86Sql_fuel_mono (11 * n + 10) (11 * n + 11) _ _ _ (by omega) hRun,
      hSpec, hCs, hMem⟩

-- ============================================================================
-- PART 3: `sql_wal_checksum_x86` (150 B Verbatim Bytes) Behavioral Refinement
-- ============================================================================

def sqlWalChecksumX86Bytes_seg0 : List UInt8 := [
  0x89, 0xD2, 0x89, 0xC9, 0x48, 0x83, 0xFE, 0x04, 0x0F, 0x82, 0x51, 0x00, 0x00, 0x00, 0x03, 0x17,
  0x44, 0x8B, 0x4F, 0x04, 0x41, 0x01, 0xC9, 0x01, 0xCA, 0x41, 0x8D, 0x0C, 0x11, 0x03, 0x57, 0x08,
  0x44, 0x8B, 0x4F, 0x0C, 0x41, 0x01, 0xC9, 0x01, 0xCA, 0x41, 0x8D, 0x0C, 0x11, 0x03, 0x57, 0x10,
  0x44, 0x8B, 0x4F, 0x14, 0x41, 0x01, 0xC9, 0x01, 0xCA, 0x41, 0x8D, 0x0C, 0x11, 0x03, 0x57, 0x18
]

def sqlWalChecksumX86Bytes_seg1 : List UInt8 := [
  0x44, 0x8B, 0x4F, 0x1C, 0x41, 0x01, 0xC9, 0x01, 0xCA, 0x41, 0x8D, 0x0C, 0x11, 0x48, 0x83, 0xC7,
  0x20, 0x48, 0x83, 0xEE, 0x04, 0x48, 0x83, 0xFE, 0x04, 0x0F, 0x83, 0xAF, 0xFF, 0xFF, 0xFF, 0x48,
  0x85, 0xF6, 0x0F, 0x84, 0x1D, 0x00, 0x00, 0x00, 0x03, 0x17, 0x44, 0x8B, 0x4F, 0x04, 0x41, 0x01,
  0xC9, 0x01, 0xCA, 0x41, 0x8D, 0x0C, 0x11, 0x48, 0x83, 0xC7, 0x08, 0x48, 0x83, 0xEE, 0x01, 0x0F
]

def sqlWalChecksumX86Bytes_seg2 : List UInt8 := [
  0x85, 0xE3, 0xFF, 0xFF, 0xFF, 0x41, 0x89, 0x10, 0x41, 0x89, 0x48, 0x04, 0x89, 0xC8, 0x48, 0xC1,
  0xE0, 0x20, 0x48, 0x09, 0xD0, 0xC3
]

def sqlWalChecksumX86Bytes : List UInt8 :=
  sqlWalChecksumX86Bytes_seg0 ++ sqlWalChecksumX86Bytes_seg1 ++ sqlWalChecksumX86Bytes_seg2

def sqlWalCode (i : Nat) : Option UInt8 :=
  match i / 64 with
  | 0 => sqlWalChecksumX86Bytes_seg0[i % 64]?
  | 1 => sqlWalChecksumX86Bytes_seg1[i % 64]?
  | 2 => sqlWalChecksumX86Bytes_seg2[i % 64]?
  | _ => none

private theorem sqlWalCode_eq (i : Nat) : sqlWalChecksumX86Bytes[i]? = sqlWalCode i := by
  unfold sqlWalChecksumX86Bytes sqlWalCode
  have h0 : sqlWalChecksumX86Bytes_seg0.length = 64 := rfl
  have h1 : sqlWalChecksumX86Bytes_seg1.length = 64 := rfl
  have h2 : sqlWalChecksumX86Bytes_seg2.length = 22 := rfl
  rw [List.append_assoc, list_getElem?_append_64 h0]
  by_cases c0 : i < 64
  · simp [c0, Nat.div_eq_of_lt c0, Nat.mod_eq_of_lt c0]
  · simp only [c0, ↓reduceIte]; rw [list_getElem?_append_64 h1]
    by_cases c1 : i - 64 < 64
    · have hd : i / 64 = 1 := by omega
      have hm : i % 64 = i - 64 := by omega
      simp [c1, hd, hm]
    · simp only [c1, ↓reduceIte]
      by_cases c2 : i < 192
      · have hd : i / 64 = 2 := by omega
        have hm : i % 64 = i - 64 - 64 := by omega
        simp [hd, hm]
      · have hNone : sqlWalChecksumX86Bytes_seg2[i - 64 - 64]? = none :=
          List.getElem?_eq_none (by omega)
        rw [hNone]
        cases hq : i / 64 with
        | zero => omega
        | succ n1 => cases n1 with
          | zero => omega
          | succ n2 => cases n2 with
            | zero => omega
            | succ _ => rfl

-- Factored per-instruction decode lemmas for `sql_wal_checksum_x86` (44 instructions, 150 B)
private theorem wal_dec_0   : decodeX86Sql sqlWalCode 0   = some (.mov32RR .rdx .rdx, 2) := rfl
private theorem wal_dec_2   : decodeX86Sql sqlWalCode 2   = some (.mov32RR .rcx .rcx, 2) := rfl
private theorem wal_dec_4   : decodeX86Sql sqlWalCode 4   = some (.cmp64Imm8 .rsi 4, 4) := rfl
private theorem wal_dec_8   : decodeX86Sql sqlWalCode 8   = some (.jccRel32 .b 81, 6) := rfl
private theorem wal_dec_14  : decodeX86Sql sqlWalCode 14  = some (.add32MemDisp .rdx .rdi 0, 2) := rfl
private theorem wal_dec_16  : decodeX86Sql sqlWalCode 16  = some (.loadU32BaseDisp .r9 .rdi 4, 4) := rfl
private theorem wal_dec_20  : decodeX86Sql sqlWalCode 20  = some (.add32RR .r9 .rcx, 3) := rfl
private theorem wal_dec_23  : decodeX86Sql sqlWalCode 23  = some (.add32RR .rdx .rcx, 2) := rfl
private theorem wal_dec_25  : decodeX86Sql sqlWalCode 25  = some (.lea32BaseIdx .rcx .r9 .rdx, 4) := rfl
private theorem wal_dec_29  : decodeX86Sql sqlWalCode 29  = some (.add32MemDisp .rdx .rdi 8, 3) := rfl
private theorem wal_dec_32  : decodeX86Sql sqlWalCode 32  = some (.loadU32BaseDisp .r9 .rdi 12, 4) := rfl
private theorem wal_dec_36  : decodeX86Sql sqlWalCode 36  = some (.add32RR .r9 .rcx, 3) := rfl
private theorem wal_dec_39  : decodeX86Sql sqlWalCode 39  = some (.add32RR .rdx .rcx, 2) := rfl
private theorem wal_dec_41  : decodeX86Sql sqlWalCode 41  = some (.lea32BaseIdx .rcx .r9 .rdx, 4) := rfl
private theorem wal_dec_45  : decodeX86Sql sqlWalCode 45  = some (.add32MemDisp .rdx .rdi 16, 3) := rfl
private theorem wal_dec_48  : decodeX86Sql sqlWalCode 48  = some (.loadU32BaseDisp .r9 .rdi 20, 4) := rfl
private theorem wal_dec_52  : decodeX86Sql sqlWalCode 52  = some (.add32RR .r9 .rcx, 3) := rfl
private theorem wal_dec_55  : decodeX86Sql sqlWalCode 55  = some (.add32RR .rdx .rcx, 2) := rfl
private theorem wal_dec_57  : decodeX86Sql sqlWalCode 57  = some (.lea32BaseIdx .rcx .r9 .rdx, 4) := rfl
private theorem wal_dec_61  : decodeX86Sql sqlWalCode 61  = some (.add32MemDisp .rdx .rdi 24, 3) := rfl
private theorem wal_dec_64  : decodeX86Sql sqlWalCode 64  = some (.loadU32BaseDisp .r9 .rdi 28, 4) := rfl
private theorem wal_dec_68  : decodeX86Sql sqlWalCode 68  = some (.add32RR .r9 .rcx, 3) := rfl
private theorem wal_dec_71  : decodeX86Sql sqlWalCode 71  = some (.add32RR .rdx .rcx, 2) := rfl
private theorem wal_dec_73  : decodeX86Sql sqlWalCode 73  = some (.lea32BaseIdx .rcx .r9 .rdx, 4) := rfl
private theorem wal_dec_77  : decodeX86Sql sqlWalCode 77  = some (.add64Imm8 .rdi 32, 4) := rfl
private theorem wal_dec_81  : decodeX86Sql sqlWalCode 81  = some (.sub64Imm8 .rsi 4, 4) := rfl
private theorem wal_dec_85  : decodeX86Sql sqlWalCode 85  = some (.cmp64Imm8 .rsi 4, 4) := rfl
private theorem wal_dec_89  : decodeX86Sql sqlWalCode 89  = some (.jccRel32 .ae (-81), 6) := rfl
private theorem wal_dec_95  : decodeX86Sql sqlWalCode 95  = some (.test64RR .rsi .rsi, 3) := rfl
private theorem wal_dec_98  : decodeX86Sql sqlWalCode 98  = some (.jccRel32 .e 29, 6) := rfl
private theorem wal_dec_104 : decodeX86Sql sqlWalCode 104 = some (.add32MemDisp .rdx .rdi 0, 2) := rfl
private theorem wal_dec_106 : decodeX86Sql sqlWalCode 106 = some (.loadU32BaseDisp .r9 .rdi 4, 4) := rfl
private theorem wal_dec_110 : decodeX86Sql sqlWalCode 110 = some (.add32RR .r9 .rcx, 3) := rfl
private theorem wal_dec_113 : decodeX86Sql sqlWalCode 113 = some (.add32RR .rdx .rcx, 2) := rfl
private theorem wal_dec_115 : decodeX86Sql sqlWalCode 115 = some (.lea32BaseIdx .rcx .r9 .rdx, 4) := rfl
private theorem wal_dec_119 : decodeX86Sql sqlWalCode 119 = some (.add64Imm8 .rdi 8, 4) := rfl
private theorem wal_dec_123 : decodeX86Sql sqlWalCode 123 = some (.sub64Imm8 .rsi 1, 4) := rfl
private theorem wal_dec_127 : decodeX86Sql sqlWalCode 127 = some (.jccRel32 .ne (-29), 6) := rfl
private theorem wal_dec_133 : decodeX86Sql sqlWalCode 133 = some (.storeU32BaseDisp .r8 .rdx 0, 3) := rfl
private theorem wal_dec_136 : decodeX86Sql sqlWalCode 136 = some (.storeU32BaseDisp .r8 .rcx 4, 4) := rfl
private theorem wal_dec_140 : decodeX86Sql sqlWalCode 140 = some (.mov32RR .rax .rcx, 2) := rfl
private theorem wal_dec_142 : decodeX86Sql sqlWalCode 142 = some (.shl64Imm8 .rax 32, 4) := rfl
private theorem wal_dec_146 : decodeX86Sql sqlWalCode 146 = some (.or64RR .rax .rdx, 3) := rfl
private theorem wal_ret_149 : sqlWalCode 149 = some 0xC3 := rfl

private theorem wal_nr_0   : sqlWalCode 0   ≠ some 0xC3 := by decide
private theorem wal_nr_2   : sqlWalCode 2   ≠ some 0xC3 := by decide
private theorem wal_nr_4   : sqlWalCode 4   ≠ some 0xC3 := by decide
private theorem wal_nr_8   : sqlWalCode 8   ≠ some 0xC3 := by decide
private theorem wal_nr_14  : sqlWalCode 14  ≠ some 0xC3 := by decide
private theorem wal_nr_16  : sqlWalCode 16  ≠ some 0xC3 := by decide
private theorem wal_nr_20  : sqlWalCode 20  ≠ some 0xC3 := by decide
private theorem wal_nr_23  : sqlWalCode 23  ≠ some 0xC3 := by decide
private theorem wal_nr_25  : sqlWalCode 25  ≠ some 0xC3 := by decide
private theorem wal_nr_29  : sqlWalCode 29  ≠ some 0xC3 := by decide
private theorem wal_nr_32  : sqlWalCode 32  ≠ some 0xC3 := by decide
private theorem wal_nr_36  : sqlWalCode 36  ≠ some 0xC3 := by decide
private theorem wal_nr_39  : sqlWalCode 39  ≠ some 0xC3 := by decide
private theorem wal_nr_41  : sqlWalCode 41  ≠ some 0xC3 := by decide
private theorem wal_nr_45  : sqlWalCode 45  ≠ some 0xC3 := by decide
private theorem wal_nr_48  : sqlWalCode 48  ≠ some 0xC3 := by decide
private theorem wal_nr_52  : sqlWalCode 52  ≠ some 0xC3 := by decide
private theorem wal_nr_55  : sqlWalCode 55  ≠ some 0xC3 := by decide
private theorem wal_nr_57  : sqlWalCode 57  ≠ some 0xC3 := by decide
private theorem wal_nr_61  : sqlWalCode 61  ≠ some 0xC3 := by decide
private theorem wal_nr_64  : sqlWalCode 64  ≠ some 0xC3 := by decide
private theorem wal_nr_68  : sqlWalCode 68  ≠ some 0xC3 := by decide
private theorem wal_nr_71  : sqlWalCode 71  ≠ some 0xC3 := by decide
private theorem wal_nr_73  : sqlWalCode 73  ≠ some 0xC3 := by decide
private theorem wal_nr_77  : sqlWalCode 77  ≠ some 0xC3 := by decide
private theorem wal_nr_81  : sqlWalCode 81  ≠ some 0xC3 := by decide
private theorem wal_nr_85  : sqlWalCode 85  ≠ some 0xC3 := by decide
private theorem wal_nr_89  : sqlWalCode 89  ≠ some 0xC3 := by decide
private theorem wal_nr_95  : sqlWalCode 95  ≠ some 0xC3 := by decide
private theorem wal_nr_98  : sqlWalCode 98  ≠ some 0xC3 := by decide
private theorem wal_nr_104 : sqlWalCode 104 ≠ some 0xC3 := by decide
private theorem wal_nr_106 : sqlWalCode 106 ≠ some 0xC3 := by decide
private theorem wal_nr_110 : sqlWalCode 110 ≠ some 0xC3 := by decide
private theorem wal_nr_113 : sqlWalCode 113 ≠ some 0xC3 := by decide
private theorem wal_nr_115 : sqlWalCode 115 ≠ some 0xC3 := by decide
private theorem wal_nr_119 : sqlWalCode 119 ≠ some 0xC3 := by decide
private theorem wal_nr_123 : sqlWalCode 123 ≠ some 0xC3 := by decide
private theorem wal_nr_127 : sqlWalCode 127 ≠ some 0xC3 := by decide
private theorem wal_nr_133 : sqlWalCode 133 ≠ some 0xC3 := by decide
private theorem wal_nr_136 : sqlWalCode 136 ≠ some 0xC3 := by decide
private theorem wal_nr_140 : sqlWalCode 140 ≠ some 0xC3 := by decide
private theorem wal_nr_142 : sqlWalCode 142 ≠ some 0xC3 := by decide
private theorem wal_nr_146 : sqlWalCode 146 ≠ some 0xC3 := by decide

-- Little-endian U32 memory & UInt32/UInt64 conversion lemmas

private theorem uint32_toUInt64_toUInt32 (x : UInt32) : x.toUInt64.toUInt32 = x := by
  have hx := uint32_toNat_lt x
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  show x.toUInt64.toNat % 4294967296 = x.toNat
  change x.toNat % 4294967296 = x.toNat
  unfold sqlPow32 at hx
  exact Nat.mod_eq_of_lt hx

private theorem uint32_add_comm_step (s0 s1 w0 w1 : UInt32) :
    (w1 + s1) + (s0 + w0 + s1) = s1 + w1 + (s0 + w0 + s1) := by
  have hcomm : w1 + s1 = s1 + w1 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp only [UInt32.toBitVec_add, BitVec.toNat_add]; rw [Nat.add_comm]
  rw [hcomm]

private theorem uint8_ofNat_toNat_mod (n : Nat) : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
  simp only [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.mod_lt n (by omega))

private theorem imm64OfInt_ofNat (n : Nat) (h : n < sqlPow64) :
    imm64OfInt (n : Int) = UInt64.ofNat n := by
  unfold imm64OfInt ofSigned64
  have h1 : (n : Int) % (sqlPow64 : Int) = (n : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg n) (Int.ofNat_lt.mpr h)
  have h2 : ((n : Int) + (sqlPow64 : Int)) % (sqlPow64 : Int) = (n : Int) := by
    rw [Int.add_emod_right, h1]
  rw [h1, h2]
  rfl

private theorem readMemU32_writeMemU32_same (mem : Nat → UInt8) (addr : Nat) (v : UInt32) :
    readMemU32 (writeMemU32 mem addr v) addr = v := by
  have hv := uint32_toNat_lt v
  unfold sqlPow32 at hv
  unfold readMemU32 writeMemU32
  have h1 : (addr + 1 == addr) = false := beq_false_of_ne (by omega)
  have h20 : (addr + 2 == addr) = false := beq_false_of_ne (by omega)
  have h21 : (addr + 2 == addr + 1) = false := beq_false_of_ne (by omega)
  have h30 : (addr + 3 == addr) = false := beq_false_of_ne (by omega)
  have h31 : (addr + 3 == addr + 1) = false := beq_false_of_ne (by omega)
  have h32 : (addr + 3 == addr + 2) = false := beq_false_of_ne (by omega)
  simp only [beq_self_eq_true, ↓reduceIte, h1, h20, h21, h30, h31, h32, Bool.false_eq_true,
    uint8_ofNat_toNat_mod]
  have hRecomp :
      v.toNat % 256 + 256 * (v.toNat / 256 % 256) + 65536 * (v.toNat / 65536 % 256) +
      16777216 * (v.toNat / 16777216 % 256) = v.toNat := by
    have h0 := Nat.div_add_mod v.toNat 256
    have h1 := Nat.div_add_mod (v.toNat / 256) 256
    have h2 := Nat.div_add_mod (v.toNat / 65536) 256
    have h3 : v.toNat / 16777216 < 256 := Nat.div_lt_of_lt_mul (by omega)
    have hq1 : v.toNat / 256 / 256 = v.toNat / 65536 := Nat.div_div_eq_div_mul v.toNat 256 256
    have hq2 : v.toNat / 65536 / 256 = v.toNat / 16777216 := Nat.div_div_eq_div_mul v.toNat 65536 256
    rw [hq1] at h1; rw [hq2] at h2
    rw [Nat.mod_eq_of_lt h3]
    omega
  rw [hRecomp]
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  show (UInt32.ofNat v.toNat).toNat = v.toNat
  exact uint32_ofNat_toNat v.toNat hv

private theorem readMemU32_writeMemU32_disjoint (mem : Nat → UInt8) (addr addr2 : Nat) (v : UInt32)
    (hDisj : addr2 + 4 ≤ addr ∨ addr + 4 ≤ addr2) :
    readMemU32 (writeMemU32 mem addr v) addr2 = readMemU32 mem addr2 := by
  unfold readMemU32 writeMemU32
  have hb : ∀ k, k < 4 →
      (if (addr2 + k == addr) = true then UInt8.ofNat (v.toNat % 256)
       else if (addr2 + k == addr + 1) = true then UInt8.ofNat (v.toNat / 256 % 256)
       else if (addr2 + k == addr + 2) = true then UInt8.ofNat (v.toNat / 65536 % 256)
       else if (addr2 + k == addr + 3) = true then UInt8.ofNat (v.toNat / 16777216 % 256)
       else mem (addr2 + k)) = mem (addr2 + k) := by
    intro k hk
    have c0 : (addr2 + k == addr) = false := beq_false_of_ne (by omega)
    have c1 : (addr2 + k == addr + 1) = false := beq_false_of_ne (by omega)
    have c2 : (addr2 + k == addr + 2) = false := beq_false_of_ne (by omega)
    have c3 : (addr2 + k == addr + 3) = false := beq_false_of_ne (by omega)
    simp only [c0, c1, c2, c3, Bool.false_eq_true, ↓reduceIte]
  have e0 := hb 0 (by omega); simp only [Nat.add_zero] at e0
  have e1 := hb 1 (by omega)
  have e2 := hb 2 (by omega)
  have e3 := hb 3 (by omega)
  rw [e0, e1, e2, e3]

private theorem writeMemU32_frame (mem : Nat → UInt8) (addr a : Nat) (v : UInt32)
    (hOut : a < addr ∨ addr + 4 ≤ a) :
    writeMemU32 mem addr v a = mem a := by
  unfold writeMemU32
  have c0 : (a == addr) = false := beq_false_of_ne (by omega)
  have c1 : (a == addr + 1) = false := beq_false_of_ne (by omega)
  have c2 : (a == addr + 2) = false := beq_false_of_ne (by omega)
  have c3 : (a == addr + 3) = false := beq_false_of_ne (by omega)
  simp only [c0, c1, c2, c3, Bool.false_eq_true, ↓reduceIte]

/-- Pure mathematical SQLite3 little-endian WAL single-pair transition `(s0, s1) -> (s0', s1')`. -/
def sqlWalStepU32 (s0 s1 w0 w1 : UInt32) : UInt32 × UInt32 :=
  let s0' := s0 + w0 + s1
  let s1' := s1 + w1 + s0'
  (s0', s1')

/-- Pure mathematical SQLite3 WAL cumulative checksum over `pairs` little-endian `u32` word pairs
starting at `base` in memory `mem`. -/
def sqlWalChecksumSpec (mem : Nat → UInt8) (base : Nat) (s0 s1 : UInt32) : Nat → UInt32 × UInt32
  | 0 => (s0, s1)
  | k + 1 =>
      let w0 := readMemU32 mem base
      let w1 := readMemU32 mem (base + 4)
      let (s0', s1') := sqlWalStepU32 s0 s1 w0 w1
      sqlWalChecksumSpec mem (base + 8) s0' s1' k

/-- Reusable 5-instruction WAL pair block lemma (used for all 4 unrolled lanes and the 1x tail). -/
private theorem wal_pair_block_core
    (pc0 pc1 pc2 pc3 pc4 pc5 l0 l1 l2 l3 l4 : Nat) (off0 off1 : Nat)
    (hPc1 : pc0 + l0 = pc1) (hPc2 : pc1 + l1 = pc2) (hPc3 : pc2 + l2 = pc3)
    (hPc4 : pc3 + l3 = pc4) (hPc5 : pc4 + l4 = pc5)
    (hD0 : decodeX86Sql sqlWalCode pc0 = some (.add32MemDisp .rdx .rdi (off0 : Int), l0))
    (hD1 : decodeX86Sql sqlWalCode pc1 = some (.loadU32BaseDisp .r9 .rdi (off1 : Int), l1))
    (hD2 : decodeX86Sql sqlWalCode pc2 = some (.add32RR .r9 .rcx, l2))
    (hD3 : decodeX86Sql sqlWalCode pc3 = some (.add32RR .rdx .rcx, l3))
    (hD4 : decodeX86Sql sqlWalCode pc4 = some (.lea32BaseIdx .rcx .r9 .rdx, l4))
    (hN0 : sqlWalCode pc0 ≠ some 0xC3) (hN1 : sqlWalCode pc1 ≠ some 0xC3)
    (hN2 : sqlWalCode pc2 ≠ some 0xC3) (hN3 : sqlWalCode pc3 ≠ some 0xC3)
    (hN4 : sqlWalCode pc4 ≠ some 0xC3)
    (mem0 : Nat → UInt8) (base : Nat) (s0 s1 w0 w1 a0 a1 a2 a3 : UInt32)
    (hOff0 : base + off0 < sqlPow64) (hOff1 : base + off1 < sqlPow64)
    (hw0 : readMemU32 mem0 (base + off0) = w0)
    (hw1 : readMemU32 mem0 (base + off1) = w1)
    (ha0 : s0 + w0 = a0) (ha1 : w1 + s1 = a1) (ha2 : a0 + s1 = a2) (ha3 : a1 + a2 = a3)
    (rf : SqlRegFile) (fl : SqlFlags)
    (hRdi : rf.rdi = UInt64.ofNat base)
    (hRdx : rf.rdx = s0.toUInt64)
    (hRcx : rf.rcx = s1.toUInt64)
    (fuel : Nat) :
    ∃ rf' fl',
      execX86Sql (fuel + 5) sqlWalCode { regs := rf, flags := fl, mem := mem0, rip := pc0 } =
      execX86Sql fuel sqlWalCode { regs := rf', flags := fl', mem := mem0, rip := pc5 } ∧
      rf'.rdi = rf.rdi ∧ rf'.rsi = rf.rsi ∧ rf'.r8 = rf.r8 ∧
      rf'.rdx = a2.toUInt64 ∧ rf'.rcx = a3.toUInt64 ∧
      sysvCalleeSavedEq rf' rf := by
  cases rf with | mk rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15 =>
  dsimp only at hRdi hRdx hRcx
  subst hRdi; subst hRdx; subst hRcx
  have hImm0 : imm64OfInt (off0 : Int) = UInt64.ofNat off0 :=
    imm64OfInt_ofNat off0 (Nat.lt_of_le_of_lt (Nat.le_add_left off0 base) hOff0)
  have hImm1 : imm64OfInt (off1 : Int) = UInt64.ofNat off1 :=
    imm64OfInt_ofNat off1 (Nat.lt_of_le_of_lt (Nat.le_add_left off1 base) hOff1)
  have hAddr0 : (UInt64.ofNat base + imm64OfInt (off0 : Int)).toNat = base + off0 := by
    rw [hImm0, uint64_add_ofNat base off0 hOff0, uint64_ofNat_toNat _ hOff0]
  have hAddr1 : (UInt64.ofNat base + imm64OfInt (off1 : Int)).toNat = base + off1 := by
    rw [hImm1, uint64_add_ofNat base off1 hOff1, uint64_ofNat_toNat _ hOff1]
  have st0 : stepX86Sql sqlWalCode
      ⟨⟨rax, s1.toUInt64, s0.toUInt64, rbx, rsp, rbp, rsi, UInt64.ofNat base, r8, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem0, pc0⟩ =
      some ⟨⟨rax, s1.toUInt64, a0.toUInt64, rbx, rsp, rbp, rsi, UInt64.ofNat base, r8, r9, r10, r11, r12, r13, r14, r15⟩, addFlags32 s0 w0, mem0, pc1⟩ := by
    rw [step_add32MemDisp _ _ _ _ _ _ hD0]; dsimp only [SqlRegFile.get, SqlRegFile.set]
    rw [hAddr0, hw0, uint32_toUInt64_toUInt32, ha0, hPc1]
  have st1 : stepX86Sql sqlWalCode
      ⟨⟨rax, s1.toUInt64, a0.toUInt64, rbx, rsp, rbp, rsi, UInt64.ofNat base, r8, r9, r10, r11, r12, r13, r14, r15⟩, addFlags32 s0 w0, mem0, pc1⟩ =
      some ⟨⟨rax, s1.toUInt64, a0.toUInt64, rbx, rsp, rbp, rsi, UInt64.ofNat base, r8, w1.toUInt64, r10, r11, r12, r13, r14, r15⟩, addFlags32 s0 w0, mem0, pc2⟩ := by
    rw [step_loadU32BaseDisp _ _ _ _ _ _ hD1]; dsimp only [SqlRegFile.get, SqlRegFile.set]
    rw [hAddr1, hw1, hPc2]
  have st2 : stepX86Sql sqlWalCode
      ⟨⟨rax, s1.toUInt64, a0.toUInt64, rbx, rsp, rbp, rsi, UInt64.ofNat base, r8, w1.toUInt64, r10, r11, r12, r13, r14, r15⟩, addFlags32 s0 w0, mem0, pc2⟩ =
      some ⟨⟨rax, s1.toUInt64, a0.toUInt64, rbx, rsp, rbp, rsi, UInt64.ofNat base, r8, a1.toUInt64, r10, r11, r12, r13, r14, r15⟩, addFlags32 w1 s1, mem0, pc3⟩ := by
    rw [step_add32RR _ _ _ _ _ hD2]; dsimp only [SqlRegFile.get, SqlRegFile.set]
    rw [uint32_toUInt64_toUInt32, uint32_toUInt64_toUInt32, ha1, hPc3]
  have st3 : stepX86Sql sqlWalCode
      ⟨⟨rax, s1.toUInt64, a0.toUInt64, rbx, rsp, rbp, rsi, UInt64.ofNat base, r8, a1.toUInt64, r10, r11, r12, r13, r14, r15⟩, addFlags32 w1 s1, mem0, pc3⟩ =
      some ⟨⟨rax, s1.toUInt64, a2.toUInt64, rbx, rsp, rbp, rsi, UInt64.ofNat base, r8, a1.toUInt64, r10, r11, r12, r13, r14, r15⟩, addFlags32 a0 s1, mem0, pc4⟩ := by
    rw [step_add32RR _ _ _ _ _ hD3]; dsimp only [SqlRegFile.get, SqlRegFile.set]
    rw [uint32_toUInt64_toUInt32, uint32_toUInt64_toUInt32, ha2, hPc4]
  have st4 : stepX86Sql sqlWalCode
      ⟨⟨rax, s1.toUInt64, a2.toUInt64, rbx, rsp, rbp, rsi, UInt64.ofNat base, r8, a1.toUInt64, r10, r11, r12, r13, r14, r15⟩, addFlags32 a0 s1, mem0, pc4⟩ =
      some ⟨⟨rax, a3.toUInt64, a2.toUInt64, rbx, rsp, rbp, rsi, UInt64.ofNat base, r8, a1.toUInt64, r10, r11, r12, r13, r14, r15⟩, addFlags32 a0 s1, mem0, pc5⟩ := by
    rw [step_lea32BaseIdx _ _ _ _ _ _ hD4]; dsimp only [SqlRegFile.get, SqlRegFile.set]
    rw [uint32_toUInt64_toUInt32, uint32_toUInt64_toUInt32, ha3, hPc5]
  rw [show fuel + 5 = (fuel + 4) + 1 from rfl, execX86Sql_step _ _ _ _ hN0 st0,
      show fuel + 4 = (fuel + 3) + 1 from rfl, execX86Sql_step _ _ _ _ hN1 st1,
      show fuel + 3 = (fuel + 2) + 1 from rfl, execX86Sql_step _ _ _ _ hN2 st2,
      show fuel + 2 = (fuel + 1) + 1 from rfl, execX86Sql_step _ _ _ _ hN3 st3,
      execX86Sql_step _ _ _ _ hN4 st4]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem wal_pair_block
    (pc0 pc1 pc2 pc3 pc4 pc5 l0 l1 l2 l3 l4 : Nat) (off0 off1 : Nat)
    (hPc1 : pc0 + l0 = pc1) (hPc2 : pc1 + l1 = pc2) (hPc3 : pc2 + l2 = pc3)
    (hPc4 : pc3 + l3 = pc4) (hPc5 : pc4 + l4 = pc5)
    (hD0 : decodeX86Sql sqlWalCode pc0 = some (.add32MemDisp .rdx .rdi (off0 : Int), l0))
    (hD1 : decodeX86Sql sqlWalCode pc1 = some (.loadU32BaseDisp .r9 .rdi (off1 : Int), l1))
    (hD2 : decodeX86Sql sqlWalCode pc2 = some (.add32RR .r9 .rcx, l2))
    (hD3 : decodeX86Sql sqlWalCode pc3 = some (.add32RR .rdx .rcx, l3))
    (hD4 : decodeX86Sql sqlWalCode pc4 = some (.lea32BaseIdx .rcx .r9 .rdx, l4))
    (hN0 : sqlWalCode pc0 ≠ some 0xC3) (hN1 : sqlWalCode pc1 ≠ some 0xC3)
    (hN2 : sqlWalCode pc2 ≠ some 0xC3) (hN3 : sqlWalCode pc3 ≠ some 0xC3)
    (hN4 : sqlWalCode pc4 ≠ some 0xC3)
    (mem0 : Nat → UInt8) (base : Nat) (s0 s1 : UInt32)
    (hOff0 : base + off0 < sqlPow64) (hOff1 : base + off1 < sqlPow64)
    (rf : SqlRegFile) (fl : SqlFlags)
    (hRdi : rf.rdi = UInt64.ofNat base)
    (hRdx : rf.rdx = s0.toUInt64)
    (hRcx : rf.rcx = s1.toUInt64)
    (fuel : Nat) :
    let w0 := readMemU32 mem0 (base + off0)
    let w1 := readMemU32 mem0 (base + off1)
    let res := sqlWalStepU32 s0 s1 w0 w1
    ∃ rf' fl',
      execX86Sql (fuel + 5) sqlWalCode { regs := rf, flags := fl, mem := mem0, rip := pc0 } =
      execX86Sql fuel sqlWalCode { regs := rf', flags := fl', mem := mem0, rip := pc5 } ∧
      rf'.rdi = rf.rdi ∧ rf'.rsi = rf.rsi ∧ rf'.r8 = rf.r8 ∧
      rf'.rdx = res.1.toUInt64 ∧ rf'.rcx = res.2.toUInt64 ∧
      sysvCalleeSavedEq rf' rf :=
  let w0 := readMemU32 mem0 (base + off0)
  let w1 := readMemU32 mem0 (base + off1)
  wal_pair_block_core pc0 pc1 pc2 pc3 pc4 pc5 l0 l1 l2 l3 l4 off0 off1
    hPc1 hPc2 hPc3 hPc4 hPc5 hD0 hD1 hD2 hD3 hD4 hN0 hN1 hN2 hN3 hN4
    mem0 base s0 s1 w0 w1 (s0 + w0) (w1 + s1) (s0 + w0 + s1) (s1 + w1 + (s0 + w0 + s1))
    hOff0 hOff1 rfl rfl rfl rfl rfl (uint32_add_comm_step s0 s1 w0 w1)
    rf fl hRdi hRdx hRcx fuel

/-- Epilogue of `sql_wal_checksum_x86` at `rip = 133` (5 instructions + `ret` at PC 149):
writes `(s0, s1)` to `outBase[0..8)`, packs `rax = (s1 <<< 32) ||| s0`, preserves all
callee-saved registers, `rsp`, and every byte of memory outside `[outBase, outBase + 8)`. -/
private theorem wal_epilogue_core
    (mem0 : Nat → UInt8) (outBase : Nat) (s0 s1 : UInt32) (hi64 : UInt64)
    (hHi : s1.toUInt64 <<< (32 : UInt64) = hi64)
    (hOutAddr : outBase + 8 < sqlPow64)
    (rf : SqlRegFile) (fl : SqlFlags)
    (hR8 : rf.r8 = UInt64.ofNat outBase)
    (hRdx : rf.rdx = s0.toUInt64)
    (hRcx : rf.rcx = s1.toUInt64)
    (fuel : Nat) :
    ∃ stFinal,
      execX86Sql (fuel + 6) sqlWalCode { regs := rf, flags := fl, mem := mem0, rip := 133 } = some stFinal ∧
      readMemU32 stFinal.mem outBase = s0 ∧
      readMemU32 stFinal.mem (outBase + 4) = s1 ∧
      stFinal.regs.rax = hi64 ||| s0.toUInt64 ∧
      sysvCalleeSavedEq stFinal.regs rf ∧
      (∀ a : Nat, (a < outBase ∨ outBase + 8 ≤ a) → stFinal.mem a = mem0 a) := by
  cases rf with | mk rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15 =>
  dsimp only at hR8 hRdx hRcx
  subst hR8; subst hRdx; subst hRcx
  have hAddr0 : (UInt64.ofNat outBase + imm64OfInt 0).toNat = outBase := by
    have h0 : imm64OfInt 0 = UInt64.ofNat 0 := rfl
    have hLt0 : outBase + 0 < sqlPow64 := Nat.lt_of_le_of_lt (Nat.le_add_right outBase 8) hOutAddr
    rw [h0, uint64_add_ofNat outBase 0 hLt0, uint64_ofNat_toNat _ hLt0]; exact Nat.add_zero outBase
  have hAddr4 : (UInt64.ofNat outBase + imm64OfInt 4).toNat = outBase + 4 := by
    have h4 : imm64OfInt 4 = UInt64.ofNat 4 := rfl
    have hLt4 : outBase + 4 < sqlPow64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 4 ≤ 8) outBase) hOutAddr
    rw [h4, uint64_add_ofNat outBase 4 hLt4, uint64_ofNat_toNat _ hLt4]
  have h32 : UInt64.ofNat ((32 : UInt8).toNat % 64) = (32 : UInt64) := rfl
  let mem1 := writeMemU32 mem0 outBase s0
  let mem2 := writeMemU32 mem1 (outBase + 4) s1
  let fl2 := logicFlags64 hi64
  let fl3 := logicFlags64 (hi64 ||| s0.toUInt64)
  have s133 : stepX86Sql sqlWalCode
      ⟨⟨rax, s1.toUInt64, s0.toUInt64, rbx, rsp, rbp, rsi, rdi, UInt64.ofNat outBase, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem0, 133⟩ =
      some ⟨⟨rax, s1.toUInt64, s0.toUInt64, rbx, rsp, rbp, rsi, rdi, UInt64.ofNat outBase, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem1, 136⟩ := by
    rw [step_storeU32BaseDisp _ _ _ _ _ _ wal_dec_133]
    dsimp only [SqlRegFile.get]; rw [hAddr0, uint32_toUInt64_toUInt32]
  have s136 : stepX86Sql sqlWalCode
      ⟨⟨rax, s1.toUInt64, s0.toUInt64, rbx, rsp, rbp, rsi, rdi, UInt64.ofNat outBase, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem1, 136⟩ =
      some ⟨⟨rax, s1.toUInt64, s0.toUInt64, rbx, rsp, rbp, rsi, rdi, UInt64.ofNat outBase, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem2, 140⟩ := by
    rw [step_storeU32BaseDisp _ _ _ _ _ _ wal_dec_136]
    dsimp only [SqlRegFile.get]; rw [hAddr4, uint32_toUInt64_toUInt32]
  have s140 : stepX86Sql sqlWalCode
      ⟨⟨rax, s1.toUInt64, s0.toUInt64, rbx, rsp, rbp, rsi, rdi, UInt64.ofNat outBase, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem2, 140⟩ =
      some ⟨⟨s1.toUInt64, s1.toUInt64, s0.toUInt64, rbx, rsp, rbp, rsi, rdi, UInt64.ofNat outBase, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem2, 142⟩ := by
    rw [step_mov32RR _ _ _ _ _ wal_dec_140]
    dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [uint32_toUInt64_toUInt32]
  have s142 : stepX86Sql sqlWalCode
      ⟨⟨s1.toUInt64, s1.toUInt64, s0.toUInt64, rbx, rsp, rbp, rsi, rdi, UInt64.ofNat outBase, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem2, 142⟩ =
      some ⟨⟨hi64, s1.toUInt64, s0.toUInt64, rbx, rsp, rbp, rsi, rdi, UInt64.ofNat outBase, r9, r10, r11, r12, r13, r14, r15⟩, fl2, mem2, 146⟩ := by
    rw [step_shl64Imm8 _ _ _ _ _ wal_dec_142]
    dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [h32, hHi]
  have s146 : stepX86Sql sqlWalCode
      ⟨⟨hi64, s1.toUInt64, s0.toUInt64, rbx, rsp, rbp, rsi, rdi, UInt64.ofNat outBase, r9, r10, r11, r12, r13, r14, r15⟩, fl2, mem2, 146⟩ =
      some ⟨⟨hi64 ||| s0.toUInt64, s1.toUInt64, s0.toUInt64, rbx, rsp, rbp, rsi, rdi, UInt64.ofNat outBase, r9, r10, r11, r12, r13, r14, r15⟩, fl3, mem2, 149⟩ := by
    rw [step_or64RR _ _ _ _ _ wal_dec_146]; dsimp only [SqlRegFile.get, SqlRegFile.set, fl3]
  have hExec : execX86Sql (fuel + 6) sqlWalCode
      ⟨⟨rax, s1.toUInt64, s0.toUInt64, rbx, rsp, rbp, rsi, rdi, UInt64.ofNat outBase, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem0, 133⟩ =
      some ⟨⟨hi64 ||| s0.toUInt64, s1.toUInt64, s0.toUInt64, rbx, rsp, rbp, rsi, rdi, UInt64.ofNat outBase, r9, r10, r11, r12, r13, r14, r15⟩, fl3, mem2, 149⟩ := by
    rw [show fuel + 6 = (fuel + 5) + 1 from rfl, execX86Sql_step _ _ _ _ wal_nr_133 s133,
        show fuel + 5 = (fuel + 4) + 1 from rfl, execX86Sql_step _ _ _ _ wal_nr_136 s136,
        show fuel + 4 = (fuel + 3) + 1 from rfl, execX86Sql_step _ _ _ _ wal_nr_140 s140,
        show fuel + 3 = (fuel + 2) + 1 from rfl, execX86Sql_step _ _ _ _ wal_nr_142 s142,
        show fuel + 2 = (fuel + 1) + 1 from rfl, execX86Sql_step _ _ _ _ wal_nr_146 s146,
        execX86Sql_ret (fuel + 1) sqlWalCode _ wal_ret_149]
  refine ⟨_, hExec, ?_, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · show readMemU32 (writeMemU32 (writeMemU32 mem0 outBase s0) (outBase + 4) s1) outBase = s0
    rw [readMemU32_writeMemU32_disjoint _ _ _ _ (Or.inl (Nat.le_refl (outBase + 4))), readMemU32_writeMemU32_same]
  · exact readMemU32_writeMemU32_same mem1 (outBase + 4) s1
  · intro a hOut
    show writeMemU32 (writeMemU32 mem0 outBase s0) (outBase + 4) s1 a = mem0 a
    have hOut4 : a < outBase + 4 ∨ (outBase + 4) + 4 ≤ a := by
      cases hOut with
      | inl hL => exact Or.inl (Nat.lt_of_lt_of_le hL (Nat.le_add_right outBase 4))
      | inr hR => exact Or.inr (by rw [Nat.add_assoc]; exact hR)
    have hOut0 : a < outBase ∨ outBase + 4 ≤ a := by
      cases hOut with
      | inl hL => exact Or.inl hL
      | inr hR => exact Or.inr (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) outBase) hR)
    rw [writeMemU32_frame _ _ _ _ hOut4, writeMemU32_frame _ _ _ _ hOut0]

private theorem wal_epilogue
    (mem0 : Nat → UInt8) (outBase : Nat) (s0 s1 : UInt32)
    (hOutAddr : outBase + 8 < sqlPow64)
    (rf : SqlRegFile) (fl : SqlFlags)
    (hR8 : rf.r8 = UInt64.ofNat outBase)
    (hRdx : rf.rdx = s0.toUInt64)
    (hRcx : rf.rcx = s1.toUInt64)
    (fuel : Nat) :
    ∃ stFinal,
      execX86Sql (fuel + 6) sqlWalCode { regs := rf, flags := fl, mem := mem0, rip := 133 } = some stFinal ∧
      readMemU32 stFinal.mem outBase = s0 ∧
      readMemU32 stFinal.mem (outBase + 4) = s1 ∧
      stFinal.regs.rax = (s1.toUInt64 <<< (32 : UInt64)) ||| s0.toUInt64 ∧
      sysvCalleeSavedEq stFinal.regs rf ∧
      (∀ a : Nat, (a < outBase ∨ outBase + 8 ≤ a) → stFinal.mem a = mem0 a) :=
  wal_epilogue_core mem0 outBase s0 s1 (s1.toUInt64 <<< (32 : UInt64)) rfl hOutAddr rf fl hR8 hRdx hRcx fuel

/-- 1x tail loop of `sql_wal_checksum_x86` starting at `rip = 104` for `k ≥ 1` remaining pairs. -/
private theorem wal_tail_loop (mem0 : Nat → UInt8) (outBase : Nat) (hOutAddr : outBase + 8 < sqlPow64)
    (k : Nat) :
    ∀ (base : Nat) (s0 s1 : UInt32) (rf : SqlRegFile) (fl : SqlFlags),
      1 ≤ k → base + k * 8 < sqlPow64 →
      rf.rdi = UInt64.ofNat base →
      rf.rsi = UInt64.ofNat k →
      rf.r8  = UInt64.ofNat outBase →
      rf.rdx = s0.toUInt64 →
      rf.rcx = s1.toUInt64 →
      ∃ stFinal,
        execX86Sql (8 * k + 6) sqlWalCode { regs := rf, flags := fl, mem := mem0, rip := 104 } = some stFinal ∧
        let res := sqlWalChecksumSpec mem0 base s0 s1 k
        readMemU32 stFinal.mem outBase = res.1 ∧
        readMemU32 stFinal.mem (outBase + 4) = res.2 ∧
        stFinal.regs.rax = (res.2.toUInt64 <<< (32 : UInt64)) ||| res.1.toUInt64 ∧
        sysvCalleeSavedEq stFinal.regs rf ∧
        (∀ a : Nat, (a < outBase ∨ outBase + 8 ≤ a) → stFinal.mem a = mem0 a) := by
  induction k with
  | zero => intro _ _ _ _ _ h1; omega
  | succ m ih =>
      intro base s0 s1 rf fl _ hAddr hRdi hRsi hR8 hRdx hRcx
      have hBlock := wal_pair_block 104 106 110 113 115 119 2 4 3 2 4 0 4
        rfl rfl rfl rfl rfl
        wal_dec_104 wal_dec_106 wal_dec_110 wal_dec_113 wal_dec_115
        wal_nr_104 wal_nr_106 wal_nr_110 wal_nr_113 wal_nr_115
        mem0 base s0 s1 (by omega) (by omega) rf fl hRdi hRdx hRcx (8 * m + 9)
      dsimp only at hBlock
      rcases hBlock with ⟨rf1, fl1, hExec1, hRdi1, hRsi1, hR8_1, hRdx1, hRcx1, hCs1⟩
      have hAdd8 : UInt64.ofNat base + imm64OfInt 8 = UInt64.ofNat (base + 8) := by
        have h8 : imm64OfInt 8 = UInt64.ofNat 8 := rfl
        rw [h8]; exact uint64_add_ofNat base 8 (by omega)
      have hSub1 : UInt64.ofNat (m + 1) - imm64OfInt 1 = UInt64.ofNat m := by
        have h1 : imm64OfInt 1 = UInt64.ofNat 1 := rfl
        rw [h1]; exact uint64_sub_ofNat (m + 1) 1 (by omega) (by omega)
      let rf2 : SqlRegFile := { rf1 with rdi := UInt64.ofNat (base + 8) }
      let rf3 : SqlRegFile := { rf2 with rsi := UInt64.ofNat m }
      let fl2 := addFlags64 (UInt64.ofNat base) (imm64OfInt 8)
      let fl3 := cmpFlags64 (UInt64.ofNat (m + 1)) (imm64OfInt 1)
      have s119 : stepX86Sql sqlWalCode { regs := rf1, flags := fl1, mem := mem0, rip := 119 } =
          some { regs := rf2, flags := fl2, mem := mem0, rip := 123 } := by
        rw [stepX86Sql_of_decode _ _ _ _ wal_dec_119]
        simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, hRdi1, hRdi, hAdd8, rf2, fl2]
      have s123 : stepX86Sql sqlWalCode { regs := rf2, flags := fl2, mem := mem0, rip := 123 } =
          some { regs := rf3, flags := fl3, mem := mem0, rip := 127 } := by
        rw [stepX86Sql_of_decode _ _ _ _ wal_dec_123]
        simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, hRsi1, hRsi, hSub1, rf2, rf3, fl3]
      have hNe : SqlCond.eval fl3 .ne = decide (m ≠ 0) := by
        unfold SqlCond.eval fl3; rw [cmpFlags64_zf]
        have h1 : imm64OfInt 1 = UInt64.ofNat 1 := rfl
        rw [h1]
        by_cases hm : m = 0
        · subst hm; simp
        · have hNeU : UInt64.ofNat (m + 1) ≠ UInt64.ofNat 1 := fun hEq => by
            have hN : (UInt64.ofNat (m + 1)).toNat = (UInt64.ofNat 1).toNat := by rw [hEq]
            rw [uint64_ofNat_toNat (m + 1) (by omega), uint64_ofNat_toNat 1 (by unfold sqlPow64; omega)] at hN
            omega
          simp only [hm, hNeU, decide_false, Bool.not_false, ne_eq, not_false_eq_true, decide_true]
      rw [show 8 * (m + 1) + 6 = (8 * m + 9) + 5 by omega, hExec1,
          show 8 * m + 9 = (8 * m + 8) + 1 by omega, execX86Sql_step _ _ _ _ wal_nr_119 s119,
          show 8 * m + 8 = (8 * m + 7) + 1 by omega, execX86Sql_step _ _ _ _ wal_nr_123 s123]
      by_cases hm : m = 0
      · subst hm
        have hNeF : SqlCond.eval fl3 .ne = false := by rw [hNe]; rfl
        have s127 : stepX86Sql sqlWalCode { regs := rf3, flags := fl3, mem := mem0, rip := 127 } =
            some { regs := rf3, flags := fl3, mem := mem0, rip := 133 } := by
          rw [stepX86Sql_of_decode _ _ _ _ wal_dec_127]; exact execSqlOp_jcc_false _ .ne (-29) 6 hNeF
        rw [execX86Sql_step _ _ _ _ wal_nr_127 s127]
        have hEpi := wal_epilogue mem0 outBase
          (sqlWalStepU32 s0 s1 (readMemU32 mem0 (base + 0)) (readMemU32 mem0 (base + 4))).1
          (sqlWalStepU32 s0 s1 (readMemU32 mem0 (base + 0)) (readMemU32 mem0 (base + 4))).2
          hOutAddr rf3 fl3 (by simp only [rf3, rf2, hR8_1, hR8]) (by simp only [rf3, rf2, hRdx1]) (by simp only [rf3, rf2, hRcx1]) 0
        rcases hEpi with ⟨stFinal, hRun, hOut0, hOut4, hRax, hCs2, hFrame⟩
        refine ⟨stFinal, hRun, ?_, ?_, ?_, ?_, hFrame⟩
        · simpa [sqlWalChecksumSpec, Nat.add_zero] using hOut0
        · simpa [sqlWalChecksumSpec, Nat.add_zero] using hOut4
        · simpa [sqlWalChecksumSpec, Nat.add_zero] using hRax
        · exact ⟨hCs2.1.trans hCs1.1, hCs2.2.1.trans hCs1.2.1, hCs2.2.2.1.trans hCs1.2.2.1,
            hCs2.2.2.2.1.trans hCs1.2.2.2.1, hCs2.2.2.2.2.1.trans hCs1.2.2.2.2.1,
            hCs2.2.2.2.2.2.1.trans hCs1.2.2.2.2.2.1, hCs2.2.2.2.2.2.2.trans hCs1.2.2.2.2.2.2⟩
      · have hNeT : SqlCond.eval fl3 .ne = true := by rw [hNe]; exact decide_eq_true hm
        have s127 : stepX86Sql sqlWalCode { regs := rf3, flags := fl3, mem := mem0, rip := 127 } =
            some { regs := rf3, flags := fl3, mem := mem0, rip := 104 } := by
          rw [stepX86Sql_of_decode _ _ _ _ wal_dec_127]; exact execSqlOp_jcc_true _ .ne (-29) 6 104 hNeT rfl
        rw [show 8 * m + 7 = (8 * m + 6) + 1 by omega, execX86Sql_step _ _ _ _ wal_nr_127 s127]
        have hRec := ih (base + 8)
          (sqlWalStepU32 s0 s1 (readMemU32 mem0 (base + 0)) (readMemU32 mem0 (base + 4))).1
          (sqlWalStepU32 s0 s1 (readMemU32 mem0 (base + 0)) (readMemU32 mem0 (base + 4))).2
          rf3 fl3 (by omega) (by omega) rfl rfl (by simp [rf3, rf2, hR8_1, hR8])
          (by simp [rf3, rf2, hRdx1]) (by simp [rf3, rf2, hRcx1])
        rcases hRec with ⟨stFinal, hRun, hOut0, hOut4, hRax, hCs2, hFrame⟩
        refine ⟨stFinal, hRun, ?_, ?_, ?_, ?_, hFrame⟩
        · simpa [sqlWalChecksumSpec, Nat.add_zero] using hOut0
        · simpa [sqlWalChecksumSpec, Nat.add_zero] using hOut4
        · simpa [sqlWalChecksumSpec, Nat.add_zero] using hRax
        · exact ⟨hCs2.1.trans hCs1.1, hCs2.2.1.trans hCs1.2.1, hCs2.2.2.1.trans hCs1.2.2.1,
            hCs2.2.2.2.1.trans hCs1.2.2.2.1, hCs2.2.2.2.2.1.trans hCs1.2.2.2.2.1,
            hCs2.2.2.2.2.2.1.trans hCs1.2.2.2.2.2.1, hCs2.2.2.2.2.2.2.trans hCs1.2.2.2.2.2.2⟩

/-- Tail check at `rip = 95` (`test rsi, rsi; je 133`) dispatching to either `wal_epilogue` or `wal_tail_loop`. -/
private theorem wal_tail_check (mem0 : Nat → UInt8) (base outBase k : Nat) (s0 s1 : UInt32)
    (hAddr : base + k * 8 < sqlPow64) (hOutAddr : outBase + 8 < sqlPow64)
    (rf : SqlRegFile) (fl : SqlFlags)
    (hRdi : rf.rdi = UInt64.ofNat base)
    (hRsi : rf.rsi = UInt64.ofNat k)
    (hR8  : rf.r8  = UInt64.ofNat outBase)
    (hRdx : rf.rdx = s0.toUInt64)
    (hRcx : rf.rcx = s1.toUInt64) :
    ∃ stFinal,
      execX86Sql (8 * k + 8) sqlWalCode { regs := rf, flags := fl, mem := mem0, rip := 95 } = some stFinal ∧
      let res := sqlWalChecksumSpec mem0 base s0 s1 k
      readMemU32 stFinal.mem outBase = res.1 ∧
      readMemU32 stFinal.mem (outBase + 4) = res.2 ∧
      stFinal.regs.rax = (res.2.toUInt64 <<< (32 : UInt64)) ||| res.1.toUInt64 ∧
      sysvCalleeSavedEq stFinal.regs rf ∧
      (∀ a : Nat, (a < outBase ∨ outBase + 8 ≤ a) → stFinal.mem a = mem0 a) := by
  have hAnd : (UInt64.ofNat k &&& UInt64.ofNat k) = UInt64.ofNat k := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  let flT := logicFlags64 (UInt64.ofNat k)
  have s95 : stepX86Sql sqlWalCode { regs := rf, flags := fl, mem := mem0, rip := 95 } =
      some { regs := rf, flags := flT, mem := mem0, rip := 98 } := by
    rw [stepX86Sql_of_decode _ _ _ _ wal_dec_95]
    simp only [execSqlOp, SqlRegFile.get, hRsi, hAnd, flT]
  by_cases hk : k = 0
  · subst hk
    have hET : SqlCond.eval flT .e = true := rfl
    have s98 : stepX86Sql sqlWalCode { regs := rf, flags := flT, mem := mem0, rip := 98 } =
        some { regs := rf, flags := flT, mem := mem0, rip := 133 } := by
      rw [stepX86Sql_of_decode _ _ _ _ wal_dec_98]; exact execSqlOp_jcc_true _ .e 29 6 133 hET rfl
    rw [show (8 * 0 + 8 : Nat) = 7 + 1 by rfl, execX86Sql_step _ _ _ _ wal_nr_95 s95,
        show (7 : Nat) = 6 + 1 by rfl, execX86Sql_step _ _ _ _ wal_nr_98 s98]
    exact wal_epilogue mem0 outBase s0 s1 hOutAddr rf flT hR8 hRdx hRcx 0
  · have hEF : SqlCond.eval flT .e = false := by
      unfold SqlCond.eval flT logicFlags64; dsimp only
      have hNe : UInt64.ofNat k ≠ 0 := fun h0 => by
        have h1 : (UInt64.ofNat k).toNat = 0 := by rw [h0]; rfl
        rw [uint64_ofNat_toNat k (by omega)] at h1; exact hk h1
      exact beq_false_of_ne hNe
    have s98 : stepX86Sql sqlWalCode { regs := rf, flags := flT, mem := mem0, rip := 98 } =
        some { regs := rf, flags := flT, mem := mem0, rip := 104 } := by
      rw [stepX86Sql_of_decode _ _ _ _ wal_dec_98]; exact execSqlOp_jcc_false _ .e 29 6 hEF
    rw [show 8 * k + 8 = (8 * k + 7) + 1 by omega, execX86Sql_step _ _ _ _ wal_nr_95 s95,
        show 8 * k + 7 = (8 * k + 6) + 1 by omega, execX86Sql_step _ _ _ _ wal_nr_98 s98]
    exact wal_tail_loop mem0 outBase hOutAddr k base s0 s1 rf flT (by omega) hAddr hRdi hRsi hR8 hRdx hRcx

/-- 4x unrolled loop of `sql_wal_checksum_x86` starting at `rip = 14` for `k ≥ 4` pairs
(by induction on `q` where `k = 4 * q + r` or `k / 4 ≤ bound`). -/
private theorem wal_unroll4_loop (mem0 : Nat → UInt8) (outBase : Nat) (hOutAddr : outBase + 8 < sqlPow64)
    (q : Nat) :
    ∀ (base r : Nat) (s0 s1 : UInt32) (rf : SqlRegFile) (fl : SqlFlags),
      1 ≤ q → base + (4 * q + r) * 8 < sqlPow64 → r < 4 →
      rf.rdi = UInt64.ofNat base →
      rf.rsi = UInt64.ofNat (4 * q + r) →
      rf.r8  = UInt64.ofNat outBase →
      rf.rdx = s0.toUInt64 →
      rf.rcx = s1.toUInt64 →
      ∃ stFinal,
        execX86Sql (8 * (4 * q + r) + 8) sqlWalCode { regs := rf, flags := fl, mem := mem0, rip := 14 } = some stFinal ∧
        let res := sqlWalChecksumSpec mem0 base s0 s1 (4 * q + r)
        readMemU32 stFinal.mem outBase = res.1 ∧
        readMemU32 stFinal.mem (outBase + 4) = res.2 ∧
        stFinal.regs.rax = (res.2.toUInt64 <<< (32 : UInt64)) ||| res.1.toUInt64 ∧
        sysvCalleeSavedEq stFinal.regs rf ∧
        (∀ a : Nat, (a < outBase ∨ outBase + 8 ≤ a) → stFinal.mem a = mem0 a) := by
  induction q with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ m ih =>
      intro base r s0 s1 rf fl _ hAddr hr hRdi hRsi hR8 hRdx hRcx
      let p0 := sqlWalStepU32 s0 s1 (readMemU32 mem0 (base + 0)) (readMemU32 mem0 (base + 4))
      let p1 := sqlWalStepU32 p0.1 p0.2 (readMemU32 mem0 (base + 8)) (readMemU32 mem0 (base + 12))
      let p2 := sqlWalStepU32 p1.1 p1.2 (readMemU32 mem0 (base + 16)) (readMemU32 mem0 (base + 20))
      let p3 := sqlWalStepU32 p2.1 p2.2 (readMemU32 mem0 (base + 24)) (readMemU32 mem0 (base + 28))
      -- Unroll all 4 lanes via `wal_pair_block` (5 insns × 4 = 20 insns)
      have b0 := wal_pair_block 14 16 20 23 25 29 2 4 3 2 4 0 4
        rfl rfl rfl rfl rfl
        wal_dec_14 wal_dec_16 wal_dec_20 wal_dec_23 wal_dec_25
        wal_nr_14 wal_nr_16 wal_nr_20 wal_nr_23 wal_nr_25
        mem0 base s0 s1 (by omega) (by omega) rf fl hRdi hRdx hRcx (8 * (4 * m + r) + 35)
      dsimp only at b0
      rcases b0 with ⟨rf1, fl1, hE0, hRdi1, hRsi1, hR8_1, hRdx1, hRcx1, hCs0⟩
      have b1 := wal_pair_block 29 32 36 39 41 45 3 4 3 2 4 8 12
        rfl rfl rfl rfl rfl
        wal_dec_29 wal_dec_32 wal_dec_36 wal_dec_39 wal_dec_41
        wal_nr_29 wal_nr_32 wal_nr_36 wal_nr_39 wal_nr_41
        mem0 base p0.1 p0.2 (by omega) (by omega) rf1 fl1 (hRdi1.trans hRdi) hRdx1 hRcx1 (8 * (4 * m + r) + 30)
      dsimp only at b1
      rcases b1 with ⟨rf2, fl2, hE1, hRdi2, hRsi2, hR8_2, hRdx2, hRcx2, hCs1⟩
      have b2 := wal_pair_block 45 48 52 55 57 61 3 4 3 2 4 16 20
        rfl rfl rfl rfl rfl
        wal_dec_45 wal_dec_48 wal_dec_52 wal_dec_55 wal_dec_57
        wal_nr_45 wal_nr_48 wal_nr_52 wal_nr_55 wal_nr_57
        mem0 base p1.1 p1.2 (by omega) (by omega) rf2 fl2 (hRdi2.trans (hRdi1.trans hRdi)) hRdx2 hRcx2 (8 * (4 * m + r) + 25)
      dsimp only at b2
      rcases b2 with ⟨rf3, fl3, hE2, hRdi3, hRsi3, hR8_3, hRdx3, hRcx3, hCs2⟩
      have b3 := wal_pair_block 61 64 68 71 73 77 3 4 3 2 4 24 28
        rfl rfl rfl rfl rfl
        wal_dec_61 wal_dec_64 wal_dec_68 wal_dec_71 wal_dec_73
        wal_nr_61 wal_nr_64 wal_nr_68 wal_nr_71 wal_nr_73
        mem0 base p2.1 p2.2 (by omega) (by omega) rf3 fl3 (hRdi3.trans (hRdi2.trans (hRdi1.trans hRdi))) hRdx3 hRcx3 (8 * (4 * m + r) + 20)
      dsimp only at b3
      rcases b3 with ⟨rf4, fl4, hE3, hRdi4, hRsi4, hR8_4, hRdx4, hRcx4, hCs3⟩
      -- Loop footer: pc 77 `add rdi, 32`, pc 81 `sub rsi, 4`, pc 85 `cmp rsi, 4`, pc 89 `jae 14`
      have hAdd32 : UInt64.ofNat base + imm64OfInt 32 = UInt64.ofNat (base + 32) := by
        have h32 : imm64OfInt 32 = UInt64.ofNat 32 := rfl
        rw [h32]; exact uint64_add_ofNat base 32 (by omega)
      have hSub4 : UInt64.ofNat (4 * (m + 1) + r) - imm64OfInt 4 = UInt64.ofNat (4 * m + r) := by
        have h4 : imm64OfInt 4 = UInt64.ofNat 4 := rfl
        rw [h4, uint64_sub_ofNat (4 * (m + 1) + r) 4 (by omega) (by omega)]
        congr 1; omega
      let rf5 : SqlRegFile := { rf4 with rdi := UInt64.ofNat (base + 32) }
      let rf6 : SqlRegFile := { rf5 with rsi := UInt64.ofNat (4 * m + r) }
      let fl5 := addFlags64 (UInt64.ofNat base) (imm64OfInt 32)
      let fl6 := cmpFlags64 (UInt64.ofNat (4 * (m + 1) + r)) (imm64OfInt 4)
      let fl7 := cmpFlags64 (UInt64.ofNat (4 * m + r)) (imm64OfInt 4)
      have s77 : stepX86Sql sqlWalCode { regs := rf4, flags := fl4, mem := mem0, rip := 77 } =
          some { regs := rf5, flags := fl5, mem := mem0, rip := 81 } := by
        rw [stepX86Sql_of_decode _ _ _ _ wal_dec_77]
        simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, hRdi4, hRdi3, hRdi2, hRdi1, hRdi, hAdd32, rf5, fl5]
      have s81 : stepX86Sql sqlWalCode { regs := rf5, flags := fl5, mem := mem0, rip := 81 } =
          some { regs := rf6, flags := fl6, mem := mem0, rip := 85 } := by
        rw [stepX86Sql_of_decode _ _ _ _ wal_dec_81]
        simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, hRsi4, hRsi3, hRsi2, hRsi1, hRsi, hSub4, rf5, rf6, fl6]
      have s85 : stepX86Sql sqlWalCode { regs := rf6, flags := fl6, mem := mem0, rip := 85 } =
          some { regs := rf6, flags := fl7, mem := mem0, rip := 89 } := by
        rw [stepX86Sql_of_decode _ _ _ _ wal_dec_85]
        simp only [execSqlOp, SqlRegFile.get, rf6, fl7]
      have hAe : SqlCond.eval fl7 .ae = decide (4 ≤ 4 * m + r) := by
        unfold SqlCond.eval fl7 cmpFlags64; dsimp only
        have h4 : imm64OfInt 4 = UInt64.ofNat 4 := rfl
        rw [h4, uint64_ofNat_toNat (4 * m + r) (by omega), uint64_ofNat_toNat 4 (by unfold sqlPow64; omega)]
        by_cases h : 4 * m + r < 4 <;> simp [h] <;> omega
      have hSpec4 : sqlWalChecksumSpec mem0 base s0 s1 (4 * (m + 1) + r) =
          sqlWalChecksumSpec mem0 (base + 32) p3.1 p3.2 (4 * m + r) := by
        rw [show 4 * (m + 1) + r = (((4 * m + r) + 1) + 1) + 1 + 1 by omega]
        dsimp only [sqlWalChecksumSpec]
        have a0 : base + 0 = base := by omega
        have a12 : base + 8 + 4 = base + 12 := by omega
        have a16 : base + 8 + 8 = base + 16 := by omega
        have a20 : base + 16 + 4 = base + 20 := by omega
        have a24 : base + 16 + 8 = base + 24 := by omega
        have a28 : base + 24 + 4 = base + 28 := by omega
        have a32 : base + 24 + 8 = base + 32 := by omega
        simp only [p0, p1, p2, p3, a0, a12, a16, a20, a24, a28, a32]
      have hCsChain : sysvCalleeSavedEq rf6 rf := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact hCs3.1.trans (hCs2.1.trans (hCs1.1.trans hCs0.1))
        · exact hCs3.2.1.trans (hCs2.2.1.trans (hCs1.2.1.trans hCs0.2.1))
        · exact hCs3.2.2.1.trans (hCs2.2.2.1.trans (hCs1.2.2.1.trans hCs0.2.2.1))
        · exact hCs3.2.2.2.1.trans (hCs2.2.2.2.1.trans (hCs1.2.2.2.1.trans hCs0.2.2.2.1))
        · exact hCs3.2.2.2.2.1.trans (hCs2.2.2.2.2.1.trans (hCs1.2.2.2.2.1.trans hCs0.2.2.2.2.1))
        · exact hCs3.2.2.2.2.2.1.trans (hCs2.2.2.2.2.2.1.trans (hCs1.2.2.2.2.2.1.trans hCs0.2.2.2.2.2.1))
        · exact hCs3.2.2.2.2.2.2.trans (hCs2.2.2.2.2.2.2.trans (hCs1.2.2.2.2.2.2.trans hCs0.2.2.2.2.2.2))
      rw [show 8 * (4 * (m + 1) + r) + 8 = (8 * (4 * m + r) + 35) + 5 by omega, hE0,
          show 8 * (4 * m + r) + 35 = (8 * (4 * m + r) + 30) + 5 by omega, hE1,
          show 8 * (4 * m + r) + 30 = (8 * (4 * m + r) + 25) + 5 by omega, hE2,
          show 8 * (4 * m + r) + 25 = (8 * (4 * m + r) + 20) + 5 by omega, hE3,
          show 8 * (4 * m + r) + 20 = (8 * (4 * m + r) + 19) + 1 by omega, execX86Sql_step _ _ _ _ wal_nr_77 s77,
          show 8 * (4 * m + r) + 19 = (8 * (4 * m + r) + 18) + 1 by omega, execX86Sql_step _ _ _ _ wal_nr_81 s81,
          show 8 * (4 * m + r) + 18 = (8 * (4 * m + r) + 17) + 1 by omega, execX86Sql_step _ _ _ _ wal_nr_85 s85]
      by_cases hm : m = 0
      · subst hm
        have hAeF : SqlCond.eval fl7 .ae = false := by rw [hAe]; exact decide_eq_false (by omega)
        have s89 : stepX86Sql sqlWalCode { regs := rf6, flags := fl7, mem := mem0, rip := 89 } =
            some { regs := rf6, flags := fl7, mem := mem0, rip := 95 } := by
          rw [stepX86Sql_of_decode _ _ _ _ wal_dec_89]; exact execSqlOp_jcc_false _ .ae (-81) 6 hAeF
        rw [show 8 * (4 * 0 + r) + 17 = (8 * r + 16) + 1 by omega, execX86Sql_step _ _ _ _ wal_nr_89 s89]
        have hTail := wal_tail_check mem0 (base + 32) outBase r p3.1 p3.2 (by omega) hOutAddr
          rf6 fl7 rfl (by show UInt64.ofNat (4 * 0 + r) = UInt64.ofNat r; congr 1; omega)
          (by simp only [rf6, rf5, hR8_4, hR8_3, hR8_2, hR8_1, hR8])
          hRdx4 hRcx4
        rcases hTail with ⟨stFinal, hRun, hOut0, hOut4, hRax, hCs4, hFrame⟩
        refine ⟨stFinal, execX86Sql_fuel_mono (8 * r + 8) (8 * r + 16) _ _ _ (by omega) hRun,
          ?_, ?_, ?_, ?_, hFrame⟩
        · rw [hSpec4]; simpa using hOut0
        · rw [hSpec4]; simpa using hOut4
        · rw [hSpec4]; simpa using hRax
        · exact ⟨hCs4.1.trans hCsChain.1, hCs4.2.1.trans hCsChain.2.1, hCs4.2.2.1.trans hCsChain.2.2.1,
            hCs4.2.2.2.1.trans hCsChain.2.2.2.1, hCs4.2.2.2.2.1.trans hCsChain.2.2.2.2.1,
            hCs4.2.2.2.2.2.1.trans hCsChain.2.2.2.2.2.1, hCs4.2.2.2.2.2.2.trans hCsChain.2.2.2.2.2.2⟩
      · have hAeT : SqlCond.eval fl7 .ae = true := by rw [hAe]; exact decide_eq_true (by omega)
        have s89 : stepX86Sql sqlWalCode { regs := rf6, flags := fl7, mem := mem0, rip := 89 } =
            some { regs := rf6, flags := fl7, mem := mem0, rip := 14 } := by
          rw [stepX86Sql_of_decode _ _ _ _ wal_dec_89]; exact execSqlOp_jcc_true _ .ae (-81) 6 14 hAeT rfl
        rw [show 8 * (4 * m + r) + 17 = (8 * (4 * m + r) + 16) + 1 by omega, execX86Sql_step _ _ _ _ wal_nr_89 s89]
        have hRec := ih (base + 32) r p3.1 p3.2 rf6 fl7 (by omega) (by omega) hr rfl rfl
          (by simp only [rf6, rf5, hR8_4, hR8_3, hR8_2, hR8_1, hR8])
          hRdx4 hRcx4
        rcases hRec with ⟨stFinal, hRun, hOut0, hOut4, hRax, hCs4, hFrame⟩
        refine ⟨stFinal, execX86Sql_fuel_mono (8 * (4 * m + r) + 8) (8 * (4 * m + r) + 16) _ _ _ (by omega) hRun,
          ?_, ?_, ?_, ?_, hFrame⟩
        · rw [hSpec4]; exact hOut0
        · rw [hSpec4]; exact hOut4
        · rw [hSpec4]; exact hRax
        · exact ⟨hCs4.1.trans hCsChain.1, hCs4.2.1.trans hCsChain.2.1, hCs4.2.2.1.trans hCsChain.2.2.1,
            hCs4.2.2.2.1.trans hCsChain.2.2.2.1, hCs4.2.2.2.2.1.trans hCsChain.2.2.2.2.1,
            hCs4.2.2.2.2.2.1.trans hCsChain.2.2.2.2.2.1, hCs4.2.2.2.2.2.2.trans hCsChain.2.2.2.2.2.2⟩

/-- **MASTER BEHAVIORAL REFINEMENT THEOREM 2 (`sql_wal_checksum_x86`, 150 verbatim bytes):**
Executing the exact verbatim 150-byte `sql_wal_checksum_x86` machine code via `execX86Sql`
(4x unrolled loop + 1x tail + `out[0..8)` store + packed return + `ret`) on ANY symbolic buffer
of `pairs : Nat` `u32` word pairs, ANY initial `(s0_in, s1_in : UInt32)` (even with arbitrary
garbage in the upper 32 bits of `rdx`/`rcx`!), ANY arbitrary initial memory `mem0` (including
arbitrary `stackMem0`), and ANY initial System V callee-saved register state and flags:
1. Halts cleanly on `ret` (`0xC3`) in at most `8 * pairs + 12` steps,
2. Writes the EXACT SQLite3 WAL cumulative checksum `sqlWalChecksumSpec mem0 dataBase s0_in s1_in pairs`
   into `outBase[0..8)`,
3. Returns `((s1f.toUInt64) <<< 32) ||| s0f.toUInt64` in `rax`,
4. Preserves ALL 6 System V callee-saved GPRs (`rbx, rbp, r12..r15`) and `rsp` identically,
5. Preserves EVERY byte of memory outside `[outBase, outBase + 8)` identically (including arbitrary `stackMem0`). -/
theorem sqlWalChecksumX86_refines_spec
    (mem0 : Nat → UInt8) (dataBase outBase pairs : Nat) (s0_in s1_in : UInt32)
    (hDataAddr : dataBase + pairs * 8 < sqlPow64)
    (hOutAddr : outBase + 8 < sqlPow64)
    (rf0 : SqlRegFile) (fl0 : SqlFlags)
    (hRdi : rf0.rdi = UInt64.ofNat dataBase)
    (hRsi : rf0.rsi = UInt64.ofNat pairs)
    (hRdx : rf0.rdx.toUInt32 = s0_in)
    (hRcx : rf0.rcx.toUInt32 = s1_in)
    (hR8  : rf0.r8  = UInt64.ofNat outBase) :
    ∃ stFinal,
      execX86Sql (8 * pairs + 12) (fun i => sqlWalChecksumX86Bytes[i]?)
        { regs := rf0, flags := fl0, mem := mem0, rip := 0 } = some stFinal ∧
      let res := sqlWalChecksumSpec mem0 dataBase s0_in s1_in pairs
      readMemU32 stFinal.mem outBase = res.1 ∧
      readMemU32 stFinal.mem (outBase + 4) = res.2 ∧
      stFinal.regs.rax = (res.2.toUInt64 <<< (32 : UInt64)) ||| res.1.toUInt64 ∧
      sysvCalleeSavedEq stFinal.regs rf0 ∧
      (∀ a : Nat, (a < outBase ∨ outBase + 8 ≤ a) → stFinal.mem a = mem0 a) := by
  have hFun : (fun i => sqlWalChecksumX86Bytes[i]?) = sqlWalCode := funext sqlWalCode_eq
  rw [hFun]
  let rf1 : SqlRegFile := { rf0 with rdx := s0_in.toUInt64 }
  let rf2 : SqlRegFile := { rf0 with rdx := s0_in.toUInt64, rcx := s1_in.toUInt64 }
  let flCmp := cmpFlags64 (UInt64.ofNat pairs) (imm64OfInt 4)
  have s0 : stepX86Sql sqlWalCode { regs := rf0, flags := fl0, mem := mem0, rip := 0 } =
      some { regs := rf1, flags := fl0, mem := mem0, rip := 2 } := by
    rw [stepX86Sql_of_decode _ _ _ _ wal_dec_0]; simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, hRdx, rf1]
  have s2 : stepX86Sql sqlWalCode { regs := rf1, flags := fl0, mem := mem0, rip := 2 } =
      some { regs := rf2, flags := fl0, mem := mem0, rip := 4 } := by
    rw [stepX86Sql_of_decode _ _ _ _ wal_dec_2]; simp only [execSqlOp, SqlRegFile.get, SqlRegFile.set, hRcx, rf1, rf2]
  have s4 : stepX86Sql sqlWalCode { regs := rf2, flags := fl0, mem := mem0, rip := 4 } =
      some { regs := rf2, flags := flCmp, mem := mem0, rip := 8 } := by
    rw [stepX86Sql_of_decode _ _ _ _ wal_dec_4]; simp only [execSqlOp, SqlRegFile.get, hRsi, rf2, flCmp]
  have hB : SqlCond.eval flCmp .b = decide (pairs < 4) := by
    unfold SqlCond.eval flCmp cmpFlags64; dsimp only
    have h4 : imm64OfInt 4 = UInt64.ofNat 4 := rfl
    rw [h4, uint64_ofNat_toNat pairs (by omega), uint64_ofNat_toNat 4 (by unfold sqlPow64; omega)]
  rw [show 8 * pairs + 12 = (8 * pairs + 11) + 1 by omega, execX86Sql_step _ _ _ _ wal_nr_0 s0,
      show 8 * pairs + 11 = (8 * pairs + 10) + 1 by omega, execX86Sql_step _ _ _ _ wal_nr_2 s2,
      show 8 * pairs + 10 = (8 * pairs + 9) + 1 by omega,  execX86Sql_step _ _ _ _ wal_nr_4 s4]
  by_cases hLt4 : pairs < 4
  · have hBT : SqlCond.eval flCmp .b = true := by rw [hB]; exact decide_eq_true hLt4
    have s8 : stepX86Sql sqlWalCode { regs := rf2, flags := flCmp, mem := mem0, rip := 8 } =
        some { regs := rf2, flags := flCmp, mem := mem0, rip := 95 } := by
      rw [stepX86Sql_of_decode _ _ _ _ wal_dec_8]; exact execSqlOp_jcc_true _ .b 81 6 95 hBT rfl
    rw [show 8 * pairs + 9 = (8 * pairs + 8) + 1 by omega, execX86Sql_step _ _ _ _ wal_nr_8 s8]
    exact wal_tail_check mem0 dataBase outBase pairs s0_in s1_in hDataAddr hOutAddr
      rf2 flCmp hRdi hRsi hR8 rfl rfl
  · have hBF : SqlCond.eval flCmp .b = false := by rw [hB]; exact decide_eq_false hLt4
    have s8 : stepX86Sql sqlWalCode { regs := rf2, flags := flCmp, mem := mem0, rip := 8 } =
        some { regs := rf2, flags := flCmp, mem := mem0, rip := 14 } := by
      rw [stepX86Sql_of_decode _ _ _ _ wal_dec_8]; exact execSqlOp_jcc_false _ .b 81 6 hBF
    rw [show 8 * pairs + 9 = (8 * pairs + 8) + 1 by omega, execX86Sql_step _ _ _ _ wal_nr_8 s8]
    have hDivMod : 4 * (pairs / 4) + pairs % 4 = pairs := by omega
    have hLoop := wal_unroll4_loop mem0 outBase hOutAddr (pairs / 4) dataBase (pairs % 4) s0_in s1_in
      rf2 flCmp (by omega) (by rw [hDivMod]; exact hDataAddr) (by omega)
      hRdi (by rw [hDivMod]; exact hRsi) hR8 rfl rfl
    rw [hDivMod] at hLoop
    exact hLoop

-- ============================================================================
-- PART 4: `sql_varint_batch_x86` (163 B Verbatim Bytes) Behavioral Refinement
-- ============================================================================

def sqlVarintBatchX86Bytes_seg0 : List UInt8 := [
  0x31, 0xC0, 0x45, 0x31, 0xC0, 0x48, 0x39, 0xC8, 0x0F, 0x83, 0x94, 0x00, 0x00, 0x00, 0x49, 0x39,
  0xF0, 0x0F, 0x83, 0x8B, 0x00, 0x00, 0x00, 0x46, 0x0F, 0xB6, 0x0C, 0x07, 0x41, 0xF7, 0xC1, 0x80,
  0x00, 0x00, 0x00, 0x0F, 0x85, 0x11, 0x00, 0x00, 0x00, 0x4C, 0x89, 0x0C, 0xC2, 0x49, 0x83, 0xC0,
  0x01, 0x48, 0x83, 0xC0, 0x01, 0xE9, 0xCB, 0xFF, 0xFF, 0xFF, 0x41, 0x83, 0xE1, 0x7F, 0x49, 0x83
]

def sqlVarintBatchX86Bytes_seg1 : List UInt8 := [
  0xC0, 0x01, 0x41, 0xBA, 0x07, 0x00, 0x00, 0x00, 0x49, 0x39, 0xF0, 0x0F, 0x83, 0x51, 0x00, 0x00,
  0x00, 0x46, 0x0F, 0xB6, 0x1C, 0x07, 0x49, 0x83, 0xC0, 0x01, 0x49, 0xC1, 0xE1, 0x07, 0x41, 0xF7,
  0xC3, 0x80, 0x00, 0x00, 0x00, 0x0F, 0x84, 0x27, 0x00, 0x00, 0x00, 0x41, 0x83, 0xE3, 0x7F, 0x4D,
  0x09, 0xD9, 0x49, 0x83, 0xEA, 0x01, 0x0F, 0x85, 0xCC, 0xFF, 0xFF, 0xFF, 0x49, 0x39, 0xF0, 0x0F
]

def sqlVarintBatchX86Bytes_seg2 : List UInt8 := [
  0x83, 0x1D, 0x00, 0x00, 0x00, 0x46, 0x0F, 0xB6, 0x1C, 0x07, 0x49, 0x83, 0xC0, 0x01, 0x49, 0xC1,
  0xE1, 0x08, 0x4D, 0x09, 0xD9, 0x4C, 0x89, 0x0C, 0xC2, 0x48, 0x83, 0xC0, 0x01, 0xE9, 0x63, 0xFF,
  0xFF, 0xFF, 0xC3
]

def sqlVarintBatchX86Bytes : List UInt8 :=
  sqlVarintBatchX86Bytes_seg0 ++ sqlVarintBatchX86Bytes_seg1 ++ sqlVarintBatchX86Bytes_seg2

def sqlVarintCode (i : Nat) : Option UInt8 :=
  match i / 64 with
  | 0 => sqlVarintBatchX86Bytes_seg0[i % 64]?
  | 1 => sqlVarintBatchX86Bytes_seg1[i % 64]?
  | 2 => sqlVarintBatchX86Bytes_seg2[i % 64]?
  | _ => none

private theorem sqlVarintCode_eq (i : Nat) : sqlVarintBatchX86Bytes[i]? = sqlVarintCode i := by
  unfold sqlVarintBatchX86Bytes sqlVarintCode
  have h0 : sqlVarintBatchX86Bytes_seg0.length = 64 := rfl
  have h1 : sqlVarintBatchX86Bytes_seg1.length = 64 := rfl
  have h2 : sqlVarintBatchX86Bytes_seg2.length = 35 := rfl
  rw [List.append_assoc, list_getElem?_append_64 h0]
  by_cases c0 : i < 64
  · simp [c0, Nat.div_eq_of_lt c0, Nat.mod_eq_of_lt c0]
  · simp only [c0, ↓reduceIte]; rw [list_getElem?_append_64 h1]
    by_cases c1 : i - 64 < 64
    · have hd : i / 64 = 1 := by omega
      have hm : i % 64 = i - 64 := by omega
      simp [c1, hd, hm]
    · simp only [c1, ↓reduceIte]
      by_cases c2 : i < 192
      · have hd : i / 64 = 2 := by omega
        have hm : i % 64 = i - 64 - 64 := by omega
        simp [hd, hm]
      · have hNone : sqlVarintBatchX86Bytes_seg2[i - 64 - 64]? = none :=
          List.getElem?_eq_none (by omega)
        rw [hNone]
        cases hq : i / 64 with
        | zero => omega
        | succ n1 => cases n1 with
          | zero => omega
          | succ n2 => cases n2 with
            | zero => omega
            | succ _ => rfl

-- Factored per-instruction decode lemmas for `sql_varint_batch_x86` (37 instructions, 163 B)
private theorem vi_dec_0   : decodeX86Sql sqlVarintCode 0   = some (.xor32RR .rax .rax, 2) := rfl
private theorem vi_dec_2   : decodeX86Sql sqlVarintCode 2   = some (.xor32RR .r8 .r8, 3) := rfl
private theorem vi_dec_5   : decodeX86Sql sqlVarintCode 5   = some (.cmp64RR .rax .rcx, 3) := rfl
private theorem vi_dec_8   : decodeX86Sql sqlVarintCode 8   = some (.jccRel32 .ae 148, 6) := rfl
private theorem vi_dec_14  : decodeX86Sql sqlVarintCode 14  = some (.cmp64RR .r8 .rsi, 3) := rfl
private theorem vi_dec_17  : decodeX86Sql sqlVarintCode 17  = some (.jccRel32 .ae 139, 6) := rfl
private theorem vi_dec_23  : decodeX86Sql sqlVarintCode 23  = some (.loadU8Indexed1 .r9 .rdi .r8, 5) := rfl
private theorem vi_dec_28  : decodeX86Sql sqlVarintCode 28  = some (.test32Imm32 .r9 128, 7) := rfl
private theorem vi_dec_35  : decodeX86Sql sqlVarintCode 35  = some (.jccRel32 .ne 17, 6) := rfl
private theorem vi_dec_41  : decodeX86Sql sqlVarintCode 41  = some (.store64Indexed8 .rdx .rax .r9, 4) := rfl
private theorem vi_dec_45  : decodeX86Sql sqlVarintCode 45  = some (.add64Imm8 .r8 1, 4) := rfl
private theorem vi_dec_49  : decodeX86Sql sqlVarintCode 49  = some (.add64Imm8 .rax 1, 4) := rfl
private theorem vi_dec_53  : decodeX86Sql sqlVarintCode 53  = some (.jmpRel32 (-53), 5) := rfl
private theorem vi_dec_58  : decodeX86Sql sqlVarintCode 58  = some (.and32Imm8 .r9 127, 4) := rfl
private theorem vi_dec_62  : decodeX86Sql sqlVarintCode 62  = some (.add64Imm8 .r8 1, 4) := rfl
private theorem vi_dec_66  : decodeX86Sql sqlVarintCode 66  = some (.mov32Imm .r10 7, 6) := rfl
private theorem vi_dec_72  : decodeX86Sql sqlVarintCode 72  = some (.cmp64RR .r8 .rsi, 3) := rfl
private theorem vi_dec_75  : decodeX86Sql sqlVarintCode 75  = some (.jccRel32 .ae 81, 6) := rfl
private theorem vi_dec_81  : decodeX86Sql sqlVarintCode 81  = some (.loadU8Indexed1 .r11 .rdi .r8, 5) := rfl
private theorem vi_dec_86  : decodeX86Sql sqlVarintCode 86  = some (.add64Imm8 .r8 1, 4) := rfl
private theorem vi_dec_90  : decodeX86Sql sqlVarintCode 90  = some (.shl64Imm8 .r9 7, 4) := rfl
private theorem vi_dec_94  : decodeX86Sql sqlVarintCode 94  = some (.test32Imm32 .r11 128, 7) := rfl
private theorem vi_dec_101 : decodeX86Sql sqlVarintCode 101 = some (.jccRel32 .e 39, 6) := rfl
private theorem vi_dec_107 : decodeX86Sql sqlVarintCode 107 = some (.and32Imm8 .r11 127, 4) := rfl
private theorem vi_dec_111 : decodeX86Sql sqlVarintCode 111 = some (.or64RR .r9 .r11, 3) := rfl
private theorem vi_dec_114 : decodeX86Sql sqlVarintCode 114 = some (.sub64Imm8 .r10 1, 4) := rfl
private theorem vi_dec_118 : decodeX86Sql sqlVarintCode 118 = some (.jccRel32 .ne (-52), 6) := rfl
private theorem vi_dec_124 : decodeX86Sql sqlVarintCode 124 = some (.cmp64RR .r8 .rsi, 3) := rfl
private theorem vi_dec_127 : decodeX86Sql sqlVarintCode 127 = some (.jccRel32 .ae 29, 6) := rfl
private theorem vi_dec_133 : decodeX86Sql sqlVarintCode 133 = some (.loadU8Indexed1 .r11 .rdi .r8, 5) := rfl
private theorem vi_dec_138 : decodeX86Sql sqlVarintCode 138 = some (.add64Imm8 .r8 1, 4) := rfl
private theorem vi_dec_142 : decodeX86Sql sqlVarintCode 142 = some (.shl64Imm8 .r9 8, 4) := rfl
private theorem vi_dec_146 : decodeX86Sql sqlVarintCode 146 = some (.or64RR .r9 .r11, 3) := rfl
private theorem vi_dec_149 : decodeX86Sql sqlVarintCode 149 = some (.store64Indexed8 .rdx .rax .r9, 4) := rfl
private theorem vi_dec_153 : decodeX86Sql sqlVarintCode 153 = some (.add64Imm8 .rax 1, 4) := rfl
private theorem vi_dec_157 : decodeX86Sql sqlVarintCode 157 = some (.jmpRel32 (-157), 5) := rfl
private theorem vi_ret_162 : sqlVarintCode 162 = some 0xC3 := rfl

private theorem vi_nr_0   : sqlVarintCode 0   ≠ some 0xC3 := by decide
private theorem vi_nr_2   : sqlVarintCode 2   ≠ some 0xC3 := by decide
private theorem vi_nr_5   : sqlVarintCode 5   ≠ some 0xC3 := by decide
private theorem vi_nr_8   : sqlVarintCode 8   ≠ some 0xC3 := by decide
private theorem vi_nr_14  : sqlVarintCode 14  ≠ some 0xC3 := by decide
private theorem vi_nr_17  : sqlVarintCode 17  ≠ some 0xC3 := by decide
private theorem vi_nr_23  : sqlVarintCode 23  ≠ some 0xC3 := by decide
private theorem vi_nr_28  : sqlVarintCode 28  ≠ some 0xC3 := by decide
private theorem vi_nr_35  : sqlVarintCode 35  ≠ some 0xC3 := by decide
private theorem vi_nr_41  : sqlVarintCode 41  ≠ some 0xC3 := by decide
private theorem vi_nr_45  : sqlVarintCode 45  ≠ some 0xC3 := by decide
private theorem vi_nr_49  : sqlVarintCode 49  ≠ some 0xC3 := by decide
private theorem vi_nr_53  : sqlVarintCode 53  ≠ some 0xC3 := by decide
private theorem vi_nr_58  : sqlVarintCode 58  ≠ some 0xC3 := by decide
private theorem vi_nr_62  : sqlVarintCode 62  ≠ some 0xC3 := by decide
private theorem vi_nr_66  : sqlVarintCode 66  ≠ some 0xC3 := by decide
private theorem vi_nr_72  : sqlVarintCode 72  ≠ some 0xC3 := by decide
private theorem vi_nr_75  : sqlVarintCode 75  ≠ some 0xC3 := by decide
private theorem vi_nr_81  : sqlVarintCode 81  ≠ some 0xC3 := by decide
private theorem vi_nr_86  : sqlVarintCode 86  ≠ some 0xC3 := by decide
private theorem vi_nr_90  : sqlVarintCode 90  ≠ some 0xC3 := by decide
private theorem vi_nr_94  : sqlVarintCode 94  ≠ some 0xC3 := by decide
private theorem vi_nr_101 : sqlVarintCode 101 ≠ some 0xC3 := by decide
private theorem vi_nr_107 : sqlVarintCode 107 ≠ some 0xC3 := by decide
private theorem vi_nr_111 : sqlVarintCode 111 ≠ some 0xC3 := by decide
private theorem vi_nr_114 : sqlVarintCode 114 ≠ some 0xC3 := by decide
private theorem vi_nr_118 : sqlVarintCode 118 ≠ some 0xC3 := by decide
private theorem vi_nr_124 : sqlVarintCode 124 ≠ some 0xC3 := by decide
private theorem vi_nr_127 : sqlVarintCode 127 ≠ some 0xC3 := by decide
private theorem vi_nr_133 : sqlVarintCode 133 ≠ some 0xC3 := by decide
private theorem vi_nr_138 : sqlVarintCode 138 ≠ some 0xC3 := by decide
private theorem vi_nr_142 : sqlVarintCode 142 ≠ some 0xC3 := by decide
private theorem vi_nr_146 : sqlVarintCode 146 ≠ some 0xC3 := by decide
private theorem vi_nr_149 : sqlVarintCode 149 ≠ some 0xC3 := by decide
private theorem vi_nr_153 : sqlVarintCode 153 ≠ some 0xC3 := by decide
private theorem vi_nr_157 : sqlVarintCode 157 ≠ some 0xC3 := by decide

-- Little-endian U64 memory & varint bit-arithmetic lemmas

private theorem readMemU64_writeMemU64_same (mem : Nat → UInt8) (addr : Nat) (v : UInt64) :
    readMemU64 (writeMemU64 mem addr v) addr = v := by
  have hv := uint64_toNat_lt v
  unfold sqlPow64 at hv
  unfold readMemU64 writeMemU64
  have h10 : (addr + 1 == addr) = false := beq_false_of_ne (by omega)
  have h20 : (addr + 2 == addr) = false := beq_false_of_ne (by omega)
  have h21 : (addr + 2 == addr + 1) = false := beq_false_of_ne (by omega)
  have h30 : (addr + 3 == addr) = false := beq_false_of_ne (by omega)
  have h31 : (addr + 3 == addr + 1) = false := beq_false_of_ne (by omega)
  have h32 : (addr + 3 == addr + 2) = false := beq_false_of_ne (by omega)
  have h40 : (addr + 4 == addr) = false := beq_false_of_ne (by omega)
  have h41 : (addr + 4 == addr + 1) = false := beq_false_of_ne (by omega)
  have h42 : (addr + 4 == addr + 2) = false := beq_false_of_ne (by omega)
  have h43 : (addr + 4 == addr + 3) = false := beq_false_of_ne (by omega)
  have h50 : (addr + 5 == addr) = false := beq_false_of_ne (by omega)
  have h51 : (addr + 5 == addr + 1) = false := beq_false_of_ne (by omega)
  have h52 : (addr + 5 == addr + 2) = false := beq_false_of_ne (by omega)
  have h53 : (addr + 5 == addr + 3) = false := beq_false_of_ne (by omega)
  have h54 : (addr + 5 == addr + 4) = false := beq_false_of_ne (by omega)
  have h60 : (addr + 6 == addr) = false := beq_false_of_ne (by omega)
  have h61 : (addr + 6 == addr + 1) = false := beq_false_of_ne (by omega)
  have h62 : (addr + 6 == addr + 2) = false := beq_false_of_ne (by omega)
  have h63 : (addr + 6 == addr + 3) = false := beq_false_of_ne (by omega)
  have h64 : (addr + 6 == addr + 4) = false := beq_false_of_ne (by omega)
  have h65 : (addr + 6 == addr + 5) = false := beq_false_of_ne (by omega)
  have h70 : (addr + 7 == addr) = false := beq_false_of_ne (by omega)
  have h71 : (addr + 7 == addr + 1) = false := beq_false_of_ne (by omega)
  have h72 : (addr + 7 == addr + 2) = false := beq_false_of_ne (by omega)
  have h73 : (addr + 7 == addr + 3) = false := beq_false_of_ne (by omega)
  have h74 : (addr + 7 == addr + 4) = false := beq_false_of_ne (by omega)
  have h75 : (addr + 7 == addr + 5) = false := beq_false_of_ne (by omega)
  have h76 : (addr + 7 == addr + 6) = false := beq_false_of_ne (by omega)
  simp only [beq_self_eq_true, ↓reduceIte,
    h10, h20, h21, h30, h31, h32, h40, h41, h42, h43,
    h50, h51, h52, h53, h54, h60, h61, h62, h63, h64, h65,
    h70, h71, h72, h73, h74, h75, h76, Bool.false_eq_true, uint8_ofNat_toNat_mod]
  have hRecomp :
      v.toNat % 256 +
      256 * (v.toNat / 256 % 256) +
      65536 * (v.toNat / 65536 % 256) +
      16777216 * (v.toNat / 16777216 % 256) +
      4294967296 * (v.toNat / 4294967296 % 256) +
      1099511627776 * (v.toNat / 1099511627776 % 256) +
      281474976710656 * (v.toNat / 281474976710656 % 256) +
      72057594037927936 * (v.toNat / 72057594037927936 % 256) = v.toNat := by
    have d0 := Nat.div_add_mod v.toNat 256
    have d1 := Nat.div_add_mod (v.toNat / 256) 256
    have d2 := Nat.div_add_mod (v.toNat / 65536) 256
    have d3 := Nat.div_add_mod (v.toNat / 16777216) 256
    have d4 := Nat.div_add_mod (v.toNat / 4294967296) 256
    have d5 := Nat.div_add_mod (v.toNat / 1099511627776) 256
    have d6 := Nat.div_add_mod (v.toNat / 281474976710656) 256
    have q1 : v.toNat / 256 / 256 = v.toNat / 65536 := Nat.div_div_eq_div_mul v.toNat 256 256
    have q2 : v.toNat / 65536 / 256 = v.toNat / 16777216 := Nat.div_div_eq_div_mul v.toNat 65536 256
    have q3 : v.toNat / 16777216 / 256 = v.toNat / 4294967296 := Nat.div_div_eq_div_mul v.toNat 16777216 256
    have q4 : v.toNat / 4294967296 / 256 = v.toNat / 1099511627776 := Nat.div_div_eq_div_mul v.toNat 4294967296 256
    have q5 : v.toNat / 1099511627776 / 256 = v.toNat / 281474976710656 := Nat.div_div_eq_div_mul v.toNat 1099511627776 256
    have q6 : v.toNat / 281474976710656 / 256 = v.toNat / 72057594037927936 := Nat.div_div_eq_div_mul v.toNat 281474976710656 256
    have h7lt : v.toNat / 72057594037927936 < 256 := Nat.div_lt_of_lt_mul (by omega)
    rw [q1] at d1; rw [q2] at d2; rw [q3] at d3; rw [q4] at d4; rw [q5] at d5; rw [q6] at d6
    rw [Nat.mod_eq_of_lt h7lt]
    omega
  rw [hRecomp]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  show (UInt64.ofNat v.toNat).toNat = v.toNat
  exact uint64_ofNat_toNat v.toNat hv

private theorem writeMemU64_frame (mem : Nat → UInt8) (addr a : Nat) (v : UInt64)
    (hOut : a < addr ∨ addr + 8 ≤ a) :
    writeMemU64 mem addr v a = mem a := by
  unfold writeMemU64
  have c0 : (a == addr) = false := beq_false_of_ne (by omega)
  have c1 : (a == addr + 1) = false := beq_false_of_ne (by omega)
  have c2 : (a == addr + 2) = false := beq_false_of_ne (by omega)
  have c3 : (a == addr + 3) = false := beq_false_of_ne (by omega)
  have c4 : (a == addr + 4) = false := beq_false_of_ne (by omega)
  have c5 : (a == addr + 5) = false := beq_false_of_ne (by omega)
  have c6 : (a == addr + 6) = false := beq_false_of_ne (by omega)
  have c7 : (a == addr + 7) = false := beq_false_of_ne (by omega)
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, Bool.false_eq_true, ↓reduceIte]

private theorem readMemU64_congr (mem1 mem2 : Nat → UInt8) (addr : Nat)
    (hEq : ∀ k, k < 8 → mem1 (addr + k) = mem2 (addr + k)) :
    readMemU64 mem1 addr = readMemU64 mem2 addr := by
  unfold readMemU64
  have e0 := hEq 0 (by omega); simp only [Nat.add_zero] at e0
  rw [e0, hEq 1 (by omega), hEq 2 (by omega), hEq 3 (by omega),
      hEq 4 (by omega), hEq 5 (by omega), hEq 6 (by omega), hEq 7 (by omega)]

private theorem readMemU64_writeMemU64_disjoint (mem : Nat → UInt8) (addr addr2 : Nat) (v : UInt64)
    (hDisj : addr2 + 8 ≤ addr ∨ addr + 8 ≤ addr2) :
    readMemU64 (writeMemU64 mem addr v) addr2 = readMemU64 mem addr2 := by
  apply readMemU64_congr
  intro k hk
  exact writeMemU64_frame mem addr (addr2 + k) v (by omega)

private theorem nat_testBit_eq_false_of_lt (n i : Nat) (h : n < 2 ^ i) : Nat.testBit n i = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl

private theorem nat_lor_mul_pow2_eq_add (k : Nat) :
    ∀ x y : Nat, y < 2 ^ k → (x * 2 ^ k) ||| y = x * 2 ^ k + y := by
  induction k with
  | zero =>
      intro x y hy
      have hy0 : y = 0 := by omega
      subst hy0
      simp
  | succ m ih =>
      intro x y hy
      have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
      have hyDiv : y / 2 < 2 ^ m := by
        rw [hpow] at hy; omega
      have hBit : ∀ i : Nat, Nat.testBit ((x * 2 ^ (m + 1)) ||| y) i = Nat.testBit (x * 2 ^ (m + 1) + y) i := by
        intro i
        rw [Nat.testBit_or]
        by_cases hi : i < m + 1
        · have hLow : Nat.testBit (x * 2 ^ (m + 1)) i = false := by
            rw [Nat.testBit_mul_two_pow]
            have hNotGe : ¬ (m + 1 ≤ i) := by omega
            simp [hNotGe]
          have hSum : Nat.testBit (x * 2 ^ (m + 1) + y) i = Nat.testBit y i := by
            have hMul : x * 2 ^ (m + 1) = 2 ^ i * (x * 2 ^ (m + 1 - i)) := by
              rw [Nat.mul_comm (2 ^ i), Nat.mul_assoc, ← Nat.pow_add, show m + 1 - i + i = m + 1 by omega]
            rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
            rw [hMul, Nat.mul_add_div (Nat.two_pow_pos i)]
            have hEven : x * 2 ^ (m + 1 - i) = 2 * (x * 2 ^ (m - i)) := by
              rw [Nat.mul_comm 2, Nat.mul_assoc, ← Nat.pow_succ]; congr 2; omega
            rw [hEven, show 2 * (x * 2 ^ (m - i)) + y / 2 ^ i = y / 2 ^ i + 2 * (x * 2 ^ (m - i)) by omega]
            simp [Nat.add_mul_mod_self_left]
          rw [hLow, Bool.false_or, hSum]
        · have hYZero : Nat.testBit y i = false := by
            apply nat_testBit_eq_false_of_lt
            have hLe : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hSum : Nat.testBit (x * 2 ^ (m + 1) + y) i = Nat.testBit (x * 2 ^ (m + 1)) i := by
            rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
            have hDiv1 : (x * 2 ^ (m + 1) + y) / 2 ^ i = (x * 2 ^ (m + 1)) / 2 ^ i := by
              have hSplit : (x * 2 ^ (m + 1) + y) / 2 ^ (m + 1) = x := by
                rw [Nat.mul_comm x (2 ^ (m + 1)), Nat.mul_add_div (Nat.two_pow_pos (m + 1)), Nat.div_eq_of_lt hy]; omega
              have hSplit2 : (x * 2 ^ (m + 1)) / 2 ^ (m + 1) = x :=
                Nat.mul_div_cancel x (Nat.two_pow_pos (m + 1))
              have hPowSplit : 2 ^ i = 2 ^ (m + 1) * 2 ^ (i - (m + 1)) := by
                rw [← Nat.pow_add, show m + 1 + (i - (m + 1)) = i by omega]
              rw [hPowSplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hSplit, hSplit2]
            rw [hDiv1]
          rw [hYZero, Bool.or_false, hSum]
      exact Nat.eq_of_testBit_eq hBit

private theorem uint64_shl7_or (acc d : Nat) (hacc : acc < 2 ^ 56) (hd : d < 128) :
    (UInt64.ofNat acc <<< (7 : UInt64)) ||| UInt64.ofNat d = UInt64.ofNat (acc * 128 + d) := by
  have hPow56 : (2 ^ 56 : Nat) = 72057594037927936 := rfl
  rw [hPow56] at hacc
  have hLt : acc * 128 + d < sqlPow64 := by unfold sqlPow64; omega
  have hMulLt : acc * 128 < sqlPow64 := by unfold sqlPow64; omega
  have hShl : (UInt64.ofNat acc <<< (7 : UInt64)).toNat = acc * 128 := by
    rw [UInt64.toNat_shiftLeft, uint64_ofNat_toNat acc (by unfold sqlPow64; omega)]
    change (acc <<< 7) % sqlPow64 = acc * 128
    rw [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt hMulLt
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  show ((UInt64.ofNat acc <<< (7 : UInt64)) ||| UInt64.ofNat d).toNat = (UInt64.ofNat (acc * 128 + d)).toNat
  rw [UInt64.toNat_or, hShl, uint64_ofNat_toNat d (by unfold sqlPow64; omega), uint64_ofNat_toNat _ hLt]
  exact nat_lor_mul_pow2_eq_add 7 acc d hd

private theorem uint64_shl8_or (acc d : Nat) (hacc : acc < 2 ^ 56) (hd : d < 256) :
    (UInt64.ofNat acc <<< (8 : UInt64)) ||| UInt64.ofNat d = UInt64.ofNat (acc * 256 + d) := by
  have hacc' : acc < 72057594037927936 := hacc
  have hLt : acc * 256 + d < sqlPow64 := by unfold sqlPow64; omega
  have hMulLt : acc * 256 < sqlPow64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ d) hLt
  have hShl : (UInt64.ofNat acc <<< (8 : UInt64)).toNat = acc * 256 := by
    rw [UInt64.toNat_shiftLeft, uint64_ofNat_toNat acc (by unfold sqlPow64; omega)]
    change (acc <<< 8) % sqlPow64 = acc * 256
    rw [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt hMulLt
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  show ((UInt64.ofNat acc <<< (8 : UInt64)) ||| UInt64.ofNat d).toNat = (UInt64.ofNat (acc * 256 + d)).toNat
  rw [UInt64.toNat_or, hShl, uint64_ofNat_toNat d (by unfold sqlPow64; omega), uint64_ofNat_toNat _ hLt]
  exact nat_lor_mul_pow2_eq_add 8 acc d hd

private theorem uint8_toUInt64_eq_ofNat (b : UInt8) : b.toUInt64 = UInt64.ofNat b.toNat := by
  have hb := uint8_toNat_lt b
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  show b.toNat = (UInt64.ofNat b.toNat).toNat
  exact (uint64_ofNat_toNat b.toNat (by unfold sqlPow64; omega)).symm

private theorem uint8_and_128_eq_zero (b : UInt8) :
    ((b.toUInt64.toUInt32 &&& (128 : UInt32)) == 0) = decide (b.toNat < 128) := by
  have hb := uint8_toNat_lt b
  have hAnd : (b.toUInt64.toUInt32 &&& (128 : UInt32)).toNat = if b.toNat < 128 then 0 else 128 := by
    have hNat : (b.toUInt64.toUInt32 &&& (128 : UInt32)).toNat = b.toNat &&& 128 := by
      rw [UInt32.toNat_and]
      have h1 : b.toUInt64.toUInt32.toNat = b.toNat := by
        change b.toNat % 4294967296 = b.toNat; exact Nat.mod_eq_of_lt (by omega)
      rw [h1]; rfl
    rw [hNat]
    have hTest : ∀ i : Nat, Nat.testBit (b.toNat &&& 128) i = Nat.testBit (if b.toNat < 128 then 0 else 128) i := by
      intro i
      rw [Nat.testBit_and]
      by_cases hi : i = 7
      · subst hi
        have h128 : Nat.testBit 128 7 = true := rfl
        rw [h128, Bool.and_true]
        by_cases hlt : b.toNat < 128
        · simp only [hlt, ↓reduceIte, Nat.zero_testBit]
          exact nat_testBit_eq_false_of_lt b.toNat 7 (by omega)
        · simp only [hlt, ↓reduceIte, h128]
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hDiv : b.toNat / 2 ^ 7 = 1 := by omega
          rw [hDiv]; rfl
      · have h128 : Nat.testBit 128 i = false := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          by_cases hlt7 : i < 7
          · have hPow : 128 = 2 ^ i * 2 ^ (7 - i) := by
              rw [← Nat.pow_add, show i + (7 - i) = 7 by omega]
            rw [hPow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
            have hEven : 2 ^ (7 - i) = 2 * 2 ^ (6 - i) := by
              rw [show 7 - i = (6 - i) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
            rw [hEven]; simp
          · have hGe8 : 8 ≤ i := by omega
            have hPow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hGe8
            have hDiv0 : 128 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
            rw [hDiv0]; rfl
        rw [h128, Bool.and_false]
        by_cases hlt : b.toNat < 128
        · simp [hlt]
        · simp [hlt, h128]
    exact Nat.eq_of_testBit_eq hTest
  by_cases hlt : b.toNat < 128
  · simp only [hlt, ↓reduceIte] at hAnd
    have hZ : b.toUInt64.toUInt32 &&& (128 : UInt32) = 0 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hAnd
    rw [hZ]; simp only [beq_self_eq_true, hlt, decide_true]
  · simp only [hlt, ↓reduceIte] at hAnd
    have hNz : b.toUInt64.toUInt32 &&& (128 : UInt32) ≠ 0 := fun h0 => by
      have h0n : (b.toUInt64.toUInt32 &&& (128 : UInt32)).toNat = 0 := by rw [h0]; rfl
      omega
    rw [beq_false_of_ne hNz]; simp only [hlt, decide_false]

private theorem uint8_and_127_eq_mod (b : UInt8) :
    (b.toUInt64.toUInt32 &&& imm32OfInt 127).toUInt64 = UInt64.ofNat (b.toNat % 128) := by
  have hb := uint8_toNat_lt b
  have h127 : imm32OfInt 127 = (127 : UInt32) := rfl
  rw [h127]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  show (b.toUInt64.toUInt32 &&& (127 : UInt32)).toNat = (UInt64.ofNat (b.toNat % 128)).toNat
  rw [UInt32.toNat_and, uint64_ofNat_toNat _ (by unfold sqlPow64; omega)]
  have h1 : b.toUInt64.toUInt32.toNat = b.toNat := by
    change b.toNat % 4294967296 = b.toNat; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  show b.toNat &&& (2 ^ 7 - 1) = b.toNat % 2 ^ 7
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 7

/-- Exact SQLite3 9-byte big-endian varint decoder (fuel-free mathematical specification). -/
def sqlVarintDecodeAux (acc k : Nat) : List UInt8 → Option (Nat × Nat)
  | [] => none
  | b :: rest =>
      if k == 8 then
        some (acc * 256 + b.toNat, 9)
      else
        let n := b.toNat
        let acc' := acc * 128 + (n % 128)
        if n < 128 then
          some (acc', k + 1)
        else
          sqlVarintDecodeAux acc' (k + 1) rest

/-- Decode one SQLite3 1..=9-byte big-endian varint from the front of a byte list. -/
def sqlVarintDecode (bs : List UInt8) : Option (Nat × Nat) :=
  sqlVarintDecodeAux 0 0 bs

/-- Exact contiguous memory byte slice `[mem addr, ..., mem (addr + len - 1)]`. -/
def sqlMemSlice (mem : Nat → UInt8) (addr : Nat) : Nat → List UInt8
  | 0 => []
  | len + 1 => mem addr :: sqlMemSlice mem (addr + 1) len

/-- Exact SQLite3 batch varint decode specification: decodes up to `maxVals` varints from
`mem[src .. src + srcLen)` using `sqlVarintDecode`, stopping cleanly on truncated input. -/
def sqlVarintBatchSpec (mem : Nat → UInt8) (src pos srcLen : Nat) : Nat → List UInt64
  | 0 => []
  | maxVals + 1 =>
      if pos < srcLen then
        match sqlVarintDecode (sqlMemSlice mem (src + pos) (srcLen - pos)) with
        | none => []
        | some (val, consumed) =>
            UInt64.ofNat val :: sqlVarintBatchSpec mem src (pos + consumed) srcLen maxVals
      else []

private theorem sqlMemSlice_congr (mem1 mem2 : Nat → UInt8) (addr len : Nat)
    (hEq : ∀ i, i < len → mem1 (addr + i) = mem2 (addr + i)) :
    sqlMemSlice mem1 addr len = sqlMemSlice mem2 addr len := by
  induction len generalizing addr with
  | zero => rfl
  | succ m ih =>
      unfold sqlMemSlice
      have h0 := hEq 0 (Nat.zero_lt_succ m); simp only [Nat.add_zero] at h0
      rw [h0]
      congr 1
      apply ih (addr + 1)
      intro i hi
      have h1 := hEq (i + 1) (Nat.succ_lt_succ hi)
      rw [Nat.add_comm i 1, ← Nat.add_assoc] at h1
      exact h1

/-- Non-interference (Zero-OOB-Read) Lemma for `sqlVarintBatchSpec`: the decoded output depends
STRICTLY on bytes inside `[src, src + srcLen)` — arbitrary bytes at `src + srcLen` and beyond
have ZERO effect! -/
theorem sqlVarintBatchSpec_congr (mem1 mem2 : Nat → UInt8) (src pos srcLen maxVals : Nat)
    (hEq : ∀ i, i < srcLen → mem1 (src + i) = mem2 (src + i)) :
    sqlVarintBatchSpec mem1 src pos srcLen maxVals =
      sqlVarintBatchSpec mem2 src pos srcLen maxVals := by
  induction maxVals generalizing pos with
  | zero => rfl
  | succ m ih =>
      unfold sqlVarintBatchSpec
      by_cases hp : pos < srcLen
      · simp only [hp, ↓reduceIte]
        have hSlice : sqlMemSlice mem1 (src + pos) (srcLen - pos) =
            sqlMemSlice mem2 (src + pos) (srcLen - pos) := by
          apply sqlMemSlice_congr
          intro i hi
          have h1 := hEq (pos + i) (Nat.add_lt_of_lt_sub' hi)
          rw [← Nat.add_assoc src pos i] at h1
          exact h1
        rw [hSlice]
        cases hDec : sqlVarintDecode (sqlMemSlice mem2 (src + pos) (srcLen - pos)) with
        | none => rfl
        | some vc =>
            rcases vc with ⟨v, c⟩
            simp only [ih (pos + c)]
      · simp only [hp, ↓reduceIte]

private theorem sqlMemSlice_cons_of_lt (mem : Nat → UInt8) (src pos srcLen : Nat) (hLt : pos < srcLen) :
    sqlMemSlice mem (src + pos) (srcLen - pos) =
      mem (src + pos) :: sqlMemSlice mem (src + (pos + 1)) (srcLen - (pos + 1)) := by
  have hSub : srcLen - pos = (srcLen - (pos + 1)) + 1 := by omega
  rw [hSub]
  conv => lhs; unfold sqlMemSlice
  rw [show src + pos + 1 = src + (pos + 1) by omega]

private theorem sqlVarintDecodeAux_consumed (bs : List UInt8) (acc k val n : Nat)
    (hk : k ≤ 8) (hDec : sqlVarintDecodeAux acc k bs = some (val, n)) :
    n - k ≤ bs.length ∧ k + 1 ≤ n ∧ n ≤ 9 := by
  induction bs generalizing acc k with
  | nil => simp [sqlVarintDecodeAux] at hDec
  | cons b rest ih =>
      unfold sqlVarintDecodeAux at hDec
      by_cases h8 : k = 8
      · subst h8
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hDec
        rcases hDec with ⟨rfl, rfl⟩
        simp only [List.length_cons]; omega
      · have h8f : (k == 8) = false := beq_false_of_ne h8
        simp only [h8f, Bool.false_eq_true, ↓reduceIte] at hDec
        by_cases hlt : b.toNat < 128
        · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hDec
          rcases hDec with ⟨rfl, rfl⟩
          simp only [List.length_cons]; omega
        · simp only [hlt, ↓reduceIte] at hDec
          have hRec := ih (acc * 128 + b.toNat % 128) (k + 1) (by omega) hDec
          simp only [List.length_cons]; omega

/-- Multi-byte store tail at `rip = 146` (`or r9, r11; mov [rdx + rax*8], r9; add rax, 1; jmp 5`):
4 instructions storing `val` into `dst[count]` and jumping back to `rip = 5`. -/
private theorem vi_multi_store_step
    (mem : Nat → UInt8) (srcBase srcLen dstBase maxVals count pos : Nat)
    (val : UInt64) (r9v r11v : UInt64)
    (hOr : (r9v ||| r11v) = val)
    (hDstAddr : dstBase + count * 8 < sqlPow64)
    (hCountLt : count + 1 < sqlPow64)
    (rf : SqlRegFile) (fl : SqlFlags)
    (hRax : rf.rax = UInt64.ofNat count)
    (hRcx : rf.rcx = UInt64.ofNat maxVals)
    (hRdx : rf.rdx = UInt64.ofNat dstBase)
    (hRsi : rf.rsi = UInt64.ofNat srcLen)
    (hRdi : rf.rdi = UInt64.ofNat srcBase)
    (hR8  : rf.r8  = UInt64.ofNat pos)
    (hR9  : rf.r9  = r9v)
    (hR11 : rf.r11 = r11v)
    (fuel : Nat) :
    ∃ rf' fl',
      execX86Sql (fuel + 4) sqlVarintCode { regs := rf, flags := fl, mem := mem, rip := 146 } =
      execX86Sql fuel sqlVarintCode { regs := rf', flags := fl', mem := writeMemU64 mem (dstBase + count * 8) val, rip := 5 } ∧
      rf'.rax = UInt64.ofNat (count + 1) ∧
      rf'.rcx = UInt64.ofNat maxVals ∧
      rf'.rdx = UInt64.ofNat dstBase ∧
      rf'.rsi = UInt64.ofNat srcLen ∧
      rf'.rdi = UInt64.ofNat srcBase ∧
      rf'.r8  = UInt64.ofNat pos ∧
      sysvCalleeSavedEq rf' rf := by
  cases rf with | mk rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15 =>
  dsimp only at hRax hRcx hRdx hRsi hRdi hR8 hR9 hR11
  subst hRax; subst hRcx; subst hRdx; subst hRsi; subst hRdi; subst hR8
  rw [hR9, hR11]
  have hAddr : (UInt64.ofNat dstBase + UInt64.ofNat count * 8).toNat = dstBase + count * 8 :=
    uint64_addr_indexed8 dstBase count hDstAddr
  have hAdd1 : UInt64.ofNat count + imm64OfInt 1 = UInt64.ofNat (count + 1) := by
    have h1 : imm64OfInt 1 = UInt64.ofNat 1 := rfl
    rw [h1]; exact uint64_add_ofNat count 1 hCountLt
  have s146 : stepX86Sql sqlVarintCode
      ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9v, r10, r11v, r12, r13, r14, r15⟩, fl, mem, 146⟩ =
      some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, val, r10, r11v, r12, r13, r14, r15⟩, logicFlags64 val, mem, 149⟩ := by
    rw [step_or64RR _ _ _ _ _ vi_dec_146]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hOr]
  have s149 : stepX86Sql sqlVarintCode
      ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, val, r10, r11v, r12, r13, r14, r15⟩, logicFlags64 val, mem, 149⟩ =
      some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, val, r10, r11v, r12, r13, r14, r15⟩, logicFlags64 val, writeMemU64 mem (dstBase + count * 8) val, 153⟩ := by
    rw [step_store64Indexed8 _ _ _ _ _ _ vi_dec_149]; dsimp only [SqlRegFile.get]; rw [hAddr]
  have s153 : stepX86Sql sqlVarintCode
      ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, val, r10, r11v, r12, r13, r14, r15⟩, logicFlags64 val, writeMemU64 mem (dstBase + count * 8) val, 153⟩ =
      some ⟨⟨UInt64.ofNat (count + 1), UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, val, r10, r11v, r12, r13, r14, r15⟩, addFlags64 (UInt64.ofNat count) (imm64OfInt 1), writeMemU64 mem (dstBase + count * 8) val, 157⟩ := by
    rw [step_add64Imm8 _ _ _ _ _ vi_dec_153]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hAdd1]
  have s157 : stepX86Sql sqlVarintCode
      ⟨⟨UInt64.ofNat (count + 1), UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, val, r10, r11v, r12, r13, r14, r15⟩, addFlags64 (UInt64.ofNat count) (imm64OfInt 1), writeMemU64 mem (dstBase + count * 8) val, 157⟩ =
      some ⟨⟨UInt64.ofNat (count + 1), UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, val, r10, r11v, r12, r13, r14, r15⟩, addFlags64 (UInt64.ofNat count) (imm64OfInt 1), writeMemU64 mem (dstBase + count * 8) val, 5⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ vi_dec_157]; exact execSqlOp_jmp _ (-157) 5 5 (by dsimp only; decide)
  rw [show fuel + 4 = (fuel + 3) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_146 s146,
      show fuel + 3 = (fuel + 2) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_149 s149,
      show fuel + 2 = (fuel + 1) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_153 s153,
      execX86Sql_step _ _ _ _ vi_nr_157 s157]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Inner continuation loop of `sql_varint_batch_x86` starting at `rip = 72` with `rem7 ∈ 1..=7`
(corresponding to SQLite3 varint byte index `k = 8 - rem7 ∈ 1..=7`).
Matches `sqlVarintDecodeAux acc (8 - rem7) (sqlMemSlice mem (srcBase + pos) (srcLen - pos))`
EXACTLY:
- If `none` (truncated input): halts cleanly at `rip = 162` (`ret`) with `mem` UNCHANGED (zero
  partial writes) and `rax = count`!
- If `some (val, totalBytes)`: writes `UInt64.ofNat val` to `dstBase + count * 8` and returns to
  `rip = 5` with `rax = count + 1`, `r8 = pos + (totalBytes - (8 - rem7))`! -/
private theorem vi_cont_loop
    (mem : Nat → UInt8) (srcBase srcLen dstBase maxVals count : Nat)
    (hSrcAddr : srcBase + srcLen < sqlPow64)
    (hDstAddr : dstBase + count * 8 < sqlPow64)
    (hCountLt : count + 1 < sqlPow64)
    (rem7 : Nat) :
    ∀ (pos acc : Nat) (rf : SqlRegFile) (fl : SqlFlags) (fuel : Nat),
      1 ≤ rem7 → rem7 ≤ 7 → pos ≤ srcLen →
      acc < 2 ^ (7 * (8 - rem7)) →
      rf.rax = UInt64.ofNat count →
      rf.rcx = UInt64.ofNat maxVals →
      rf.rdx = UInt64.ofNat dstBase →
      rf.rsi = UInt64.ofNat srcLen →
      rf.rdi = UInt64.ofNat srcBase →
      rf.r8  = UInt64.ofNat pos →
      rf.r9  = UInt64.ofNat acc →
      rf.r10 = UInt64.ofNat rem7 →
      match sqlVarintDecodeAux acc (8 - rem7) (sqlMemSlice mem (srcBase + pos) (srcLen - pos)) with
      | none =>
          ∃ stFinal,
            execX86Sql (fuel + 11 * rem7 + 10) sqlVarintCode { regs := rf, flags := fl, mem := mem, rip := 72 } = some stFinal ∧
            stFinal.regs.rax = UInt64.ofNat count ∧
            stFinal.mem = mem ∧
            sysvCalleeSavedEq stFinal.regs rf
      | some (val, totalBytes) =>
          ∃ rf' fl' fUsed,
            fUsed ≤ 11 * rem7 + 9 ∧
            execX86Sql (fuel + fUsed) sqlVarintCode { regs := rf, flags := fl, mem := mem, rip := 72 } =
            execX86Sql fuel sqlVarintCode { regs := rf', flags := fl', mem := writeMemU64 mem (dstBase + count * 8) (UInt64.ofNat val), rip := 5 } ∧
            rf'.rax = UInt64.ofNat (count + 1) ∧
            rf'.rcx = UInt64.ofNat maxVals ∧
            rf'.rdx = UInt64.ofNat dstBase ∧
            rf'.rsi = UInt64.ofNat srcLen ∧
            rf'.rdi = UInt64.ofNat srcBase ∧
            rf'.r8  = UInt64.ofNat (pos + (totalBytes - (8 - rem7))) ∧
            sysvCalleeSavedEq rf' rf := by
  induction rem7 with
  | zero => intro _ _ _ _ _ h1; omega
  | succ m ih =>
      intro pos acc rf fl fuel _ hLe7 hPosLe hAccLt hRax hRcx hRdx hRsi hRdi hR8 hR9 hR10
      cases rf with | mk rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15 =>
      dsimp only at hRax hRcx hRdx hRsi hRdi hR8 hR9 hR10
      subst hRax; subst hRcx; subst hRdx; subst hRsi; subst hRdi; subst hR8; subst hR9; subst hR10
      have hPosLt64 : pos < sqlPow64 := by omega
      have hSrcLenLt64 : srcLen < sqlPow64 := by omega
      let flCmp := cmpFlags64 (UInt64.ofNat pos) (UInt64.ofNat srcLen)
      have s72 : stepX86Sql sqlVarintCode
          ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, UInt64.ofNat acc, UInt64.ofNat (m + 1), r11, r12, r13, r14, r15⟩, fl, mem, 72⟩ =
          some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, UInt64.ofNat acc, UInt64.ofNat (m + 1), r11, r12, r13, r14, r15⟩, flCmp, mem, 75⟩ := by
        rw [step_cmp64RR _ _ _ _ _ vi_dec_72]; rfl
      have hAe : SqlCond.eval flCmp .ae = decide (srcLen ≤ pos) := by
        unfold SqlCond.eval flCmp cmpFlags64; dsimp only
        rw [uint64_ofNat_toNat pos hPosLt64, uint64_ofNat_toNat srcLen hSrcLenLt64]
        by_cases h : pos < srcLen <;> simp [h] <;> omega
      by_cases hPosLt : pos < srcLen
      · -- In-bounds load of byte `b = mem (srcBase + pos)`
        have hAeF : SqlCond.eval flCmp .ae = false := by rw [hAe]; exact decide_eq_false (by omega)
        have hAddrB : (UInt64.ofNat srcBase + UInt64.ofNat pos).toNat = srcBase + pos := by
          rw [uint64_add_ofNat srcBase pos (by omega), uint64_ofNat_toNat _ (by omega)]
        have hPosAdd1 : UInt64.ofNat pos + imm64OfInt 1 = UInt64.ofNat (pos + 1) := by
          have h1 : imm64OfInt 1 = UInt64.ofNat 1 := rfl
          rw [h1]; exact uint64_add_ofNat pos 1 (by omega)
        let b : UInt8 := mem (srcBase + pos)
        have hAcc56 : acc < 2 ^ 56 := by
          have hPowLe : 2 ^ (7 * (8 - (m + 1))) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hShl7 : UInt64.ofNat acc <<< UInt64.ofNat ((7 : UInt8).toNat % 64) = UInt64.ofNat acc <<< (7 : UInt64) := rfl
        have hKNe8 : ((8 - (m + 1)) == 8) = false := beq_false_of_ne (by omega)
        rw [sqlMemSlice_cons_of_lt mem srcBase pos srcLen hPosLt]
        unfold sqlVarintDecodeAux
        simp only [hKNe8, Bool.false_eq_true, ↓reduceIte]
        have s75 : stepX86Sql sqlVarintCode
            ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, UInt64.ofNat acc, UInt64.ofNat (m + 1), r11, r12, r13, r14, r15⟩, flCmp, mem, 75⟩ =
            some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, UInt64.ofNat acc, UInt64.ofNat (m + 1), r11, r12, r13, r14, r15⟩, flCmp, mem, 81⟩ := by
          rw [stepX86Sql_of_decode _ _ _ _ vi_dec_75]; exact execSqlOp_jcc_false _ .ae 81 6 hAeF
        have s81 : stepX86Sql sqlVarintCode
            ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, UInt64.ofNat acc, UInt64.ofNat (m + 1), r11, r12, r13, r14, r15⟩, flCmp, mem, 81⟩ =
            some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, UInt64.ofNat acc, UInt64.ofNat (m + 1), b.toUInt64, r12, r13, r14, r15⟩, flCmp, mem, 86⟩ := by
          rw [step_loadU8Indexed1 _ _ _ _ _ _ vi_dec_81]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hAddrB]
        have s86 : stepX86Sql sqlVarintCode
            ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, UInt64.ofNat acc, UInt64.ofNat (m + 1), b.toUInt64, r12, r13, r14, r15⟩, flCmp, mem, 86⟩ =
            some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc, UInt64.ofNat (m + 1), b.toUInt64, r12, r13, r14, r15⟩, addFlags64 (UInt64.ofNat pos) (imm64OfInt 1), mem, 90⟩ := by
          rw [step_add64Imm8 _ _ _ _ _ vi_dec_86]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hPosAdd1]
        have s90 : stepX86Sql sqlVarintCode
            ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc, UInt64.ofNat (m + 1), b.toUInt64, r12, r13, r14, r15⟩, addFlags64 (UInt64.ofNat pos) (imm64OfInt 1), mem, 90⟩ =
            some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc <<< (7 : UInt64), UInt64.ofNat (m + 1), b.toUInt64, r12, r13, r14, r15⟩, logicFlags64 (UInt64.ofNat acc <<< (7 : UInt64)), mem, 94⟩ := by
          rw [step_shl64Imm8 _ _ _ _ _ vi_dec_90]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hShl7]
        let flT := logicFlags32 (b.toUInt64.toUInt32 &&& (128 : UInt32))
        have s94 : stepX86Sql sqlVarintCode
            ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc <<< (7 : UInt64), UInt64.ofNat (m + 1), b.toUInt64, r12, r13, r14, r15⟩, logicFlags64 (UInt64.ofNat acc <<< (7 : UInt64)), mem, 94⟩ =
            some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc <<< (7 : UInt64), UInt64.ofNat (m + 1), b.toUInt64, r12, r13, r14, r15⟩, flT, mem, 101⟩ := by
          rw [step_test32Imm32 _ _ _ _ _ vi_dec_94]; rfl
        have hETest : SqlCond.eval flT .e = decide (b.toNat < 128) := uint8_and_128_eq_zero b
        by_cases hTerm : b.toNat < 128
        · -- Terminating byte (`b < 0x80`): jump from PC 101 to PC 146 (`vi_multi_store_step`)!
          simp only [show (mem (srcBase + pos)).toNat < 128 from hTerm, ↓reduceIte]
          have hET : SqlCond.eval flT .e = true := by rw [hETest]; exact decide_eq_true hTerm
          have s101 : stepX86Sql sqlVarintCode
              ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc <<< (7 : UInt64), UInt64.ofNat (m + 1), b.toUInt64, r12, r13, r14, r15⟩, flT, mem, 101⟩ =
              some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc <<< (7 : UInt64), UInt64.ofNat (m + 1), b.toUInt64, r12, r13, r14, r15⟩, flT, mem, 146⟩ := by
            rw [stepX86Sql_of_decode _ _ _ _ vi_dec_101]; exact execSqlOp_jcc_true _ .e 39 6 146 hET rfl
          have hOrVal : ((UInt64.ofNat acc <<< (7 : UInt64)) ||| b.toUInt64) =
              UInt64.ofNat (acc * 128 + b.toNat % 128) := by
            rw [uint8_toUInt64_eq_ofNat b, Nat.mod_eq_of_lt hTerm]
            exact uint64_shl7_or acc b.toNat hAcc56 hTerm
          have hStore := vi_multi_store_step mem srcBase srcLen dstBase maxVals count (pos + 1)
            (UInt64.ofNat (acc * 128 + b.toNat % 128)) (UInt64.ofNat acc <<< (7 : UInt64)) b.toUInt64
            hOrVal hDstAddr hCountLt
            ⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc <<< (7 : UInt64), UInt64.ofNat (m + 1), b.toUInt64, r12, r13, r14, r15⟩
            flT rfl rfl rfl rfl rfl rfl rfl rfl fuel
          rcases hStore with ⟨rf', fl', hExecS, hA', hC', hD', hS', hDi', h8', hCs'⟩
          refine ⟨rf', fl', 11, by omega, ?_, hA', hC', hD', hS', hDi', ?_, hCs'⟩
          · rw [show fuel + 11 = (fuel + 10) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_72 s72,
                show fuel + 10 = (fuel + 9) + 1 by omega,  execX86Sql_step _ _ _ _ vi_nr_75 s75,
                show fuel + 9 = (fuel + 8) + 1 by omega,   execX86Sql_step _ _ _ _ vi_nr_81 s81,
                show fuel + 8 = (fuel + 7) + 1 by omega,   execX86Sql_step _ _ _ _ vi_nr_86 s86,
                show fuel + 7 = (fuel + 6) + 1 by omega,   execX86Sql_step _ _ _ _ vi_nr_90 s90,
                show fuel + 6 = (fuel + 5) + 1 by omega,   execX86Sql_step _ _ _ _ vi_nr_94 s94,
                show fuel + 5 = (fuel + 4) + 1 by omega,   execX86Sql_step _ _ _ _ vi_nr_101 s101]
            exact hExecS
          · rw [h8']; congr 1; omega
        · -- Continuation byte (`b ≥ 0x80`): fall through PC 101 -> 107, 111, 114, 118
          simp only [show ¬ ((mem (srcBase + pos)).toNat < 128) from hTerm, ↓reduceIte]
          have hEF : SqlCond.eval flT .e = false := by rw [hETest]; exact decide_eq_false hTerm
          let acc' : Nat := acc * 128 + b.toNat % 128
          have hAcc'Lt : acc' < 2 ^ (7 * (8 - (m + 1) + 1)) := by
            have hPowStep : 2 ^ (7 * (8 - (m + 1) + 1)) = 2 ^ (7 * (8 - (m + 1))) * 128 := by
              rw [show 7 * (8 - (m + 1) + 1) = 7 * (8 - (m + 1)) + 7 by omega, Nat.pow_add]
            have hModLt : b.toNat % 128 < 128 := Nat.mod_lt _ (by omega)
            omega
          have hAnd7f : (b.toUInt64.toUInt32 &&& imm32OfInt 127).toUInt64 = UInt64.ofNat (b.toNat % 128) :=
            uint8_and_127_eq_mod b
          have hOrAcc : ((UInt64.ofNat acc <<< (7 : UInt64)) ||| UInt64.ofNat (b.toNat % 128)) = UInt64.ofNat acc' :=
            uint64_shl7_or acc (b.toNat % 128) hAcc56 (Nat.mod_lt _ (by omega))
          have hSub1 : UInt64.ofNat (m + 1) - imm64OfInt 1 = UInt64.ofNat m := by
            have h1 : imm64OfInt 1 = UInt64.ofNat 1 := rfl
            rw [h1]; exact uint64_sub_ofNat (m + 1) 1 (by omega) (by unfold sqlPow64; omega)
          let flAnd := logicFlags32 (b.toUInt64.toUInt32 &&& imm32OfInt 127)
          let flOr := logicFlags64 (UInt64.ofNat acc')
          let flSub := cmpFlags64 (UInt64.ofNat (m + 1)) (imm64OfInt 1)
          have s101 : stepX86Sql sqlVarintCode
              ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc <<< (7 : UInt64), UInt64.ofNat (m + 1), b.toUInt64, r12, r13, r14, r15⟩, flT, mem, 101⟩ =
              some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc <<< (7 : UInt64), UInt64.ofNat (m + 1), b.toUInt64, r12, r13, r14, r15⟩, flT, mem, 107⟩ := by
            rw [stepX86Sql_of_decode _ _ _ _ vi_dec_101]; exact execSqlOp_jcc_false _ .e 39 6 hEF
          have s107 : stepX86Sql sqlVarintCode
              ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc <<< (7 : UInt64), UInt64.ofNat (m + 1), b.toUInt64, r12, r13, r14, r15⟩, flT, mem, 107⟩ =
              some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc <<< (7 : UInt64), UInt64.ofNat (m + 1), UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flAnd, mem, 111⟩ := by
            rw [step_and32Imm8 _ _ _ _ _ vi_dec_107]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hAnd7f]
          have s111 : stepX86Sql sqlVarintCode
              ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc <<< (7 : UInt64), UInt64.ofNat (m + 1), UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flAnd, mem, 111⟩ =
              some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat (m + 1), UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flOr, mem, 114⟩ := by
            rw [step_or64RR _ _ _ _ _ vi_dec_111]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hOrAcc]
          have s114 : stepX86Sql sqlVarintCode
              ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat (m + 1), UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flOr, mem, 114⟩ =
              some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat m, UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flSub, mem, 118⟩ := by
            rw [step_sub64Imm8 _ _ _ _ _ vi_dec_114]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hSub1]
          by_cases hm : m = 0
          · -- 8th byte consumed (`m = 0`, `k + 1 = 8`): fall through PC 118 -> PC 124 for 9th byte!
            subst hm
            have hNeF : SqlCond.eval flSub .ne = false := by
              unfold SqlCond.eval flSub; rw [cmpFlags64_zf]; rfl
            have s118 : stepX86Sql sqlVarintCode
                ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat 0, UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flSub, mem, 118⟩ =
                some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat 0, UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flSub, mem, 124⟩ := by
              rw [stepX86Sql_of_decode _ _ _ _ vi_dec_118]; exact execSqlOp_jcc_false _ .ne (-52) 6 hNeF
            let flCmp8 := cmpFlags64 (UInt64.ofNat (pos + 1)) (UInt64.ofNat srcLen)
            have s124 : stepX86Sql sqlVarintCode
                ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat 0, UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flSub, mem, 124⟩ =
                some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat 0, UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flCmp8, mem, 127⟩ := by
              rw [step_cmp64RR _ _ _ _ _ vi_dec_124]; rfl
            have hAe8 : SqlCond.eval flCmp8 .ae = decide (srcLen ≤ pos + 1) := by
              unfold SqlCond.eval flCmp8 cmpFlags64; dsimp only
              rw [uint64_ofNat_toNat (pos + 1) (by omega), uint64_ofNat_toNat srcLen hSrcLenLt64]
              by_cases h : pos + 1 < srcLen <;> simp [h] <;> omega
            by_cases hPos8 : pos + 1 < srcLen
            · -- 9th byte present!
              have hAe8F : SqlCond.eval flCmp8 .ae = false := by rw [hAe8]; exact decide_eq_false (by omega)
              have hAddr8 : (UInt64.ofNat srcBase + UInt64.ofNat (pos + 1)).toNat = srcBase + (pos + 1) := by
                rw [uint64_add_ofNat srcBase (pos + 1) (by omega), uint64_ofNat_toNat _ (by omega)]
              have hPosAdd2 : UInt64.ofNat (pos + 1) + imm64OfInt 1 = UInt64.ofNat (pos + 2) := by
                have h1 : imm64OfInt 1 = UInt64.ofNat 1 := rfl
                rw [h1]; exact uint64_add_ofNat (pos + 1) 1 (by omega)
              let b8 : UInt8 := mem (srcBase + (pos + 1))
              have hShl8 : UInt64.ofNat acc' <<< UInt64.ofNat ((8 : UInt8).toNat % 64) = UInt64.ofNat acc' <<< (8 : UInt64) := rfl
              rw [sqlMemSlice_cons_of_lt mem srcBase (pos + 1) srcLen hPos8]
              unfold sqlVarintDecodeAux
              simp only [show (8 - (0 + 1) + 1 == 8) = true from rfl, ↓reduceIte]
              have s127 : stepX86Sql sqlVarintCode
                  ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat 0, UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flCmp8, mem, 127⟩ =
                  some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat 0, UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flCmp8, mem, 133⟩ := by
                rw [stepX86Sql_of_decode _ _ _ _ vi_dec_127]; exact execSqlOp_jcc_false _ .ae 29 6 hAe8F
              have s133 : stepX86Sql sqlVarintCode
                  ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat 0, UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flCmp8, mem, 133⟩ =
                  some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat 0, b8.toUInt64, r12, r13, r14, r15⟩, flCmp8, mem, 138⟩ := by
                rw [step_loadU8Indexed1 _ _ _ _ _ _ vi_dec_133]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hAddr8]
              have s138 : stepX86Sql sqlVarintCode
                  ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat 0, b8.toUInt64, r12, r13, r14, r15⟩, flCmp8, mem, 138⟩ =
                  some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 2), UInt64.ofNat acc', UInt64.ofNat 0, b8.toUInt64, r12, r13, r14, r15⟩, addFlags64 (UInt64.ofNat (pos + 1)) (imm64OfInt 1), mem, 142⟩ := by
                rw [step_add64Imm8 _ _ _ _ _ vi_dec_138]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hPosAdd2]
              let flShl8 := logicFlags64 (UInt64.ofNat acc' <<< (8 : UInt64))
              have s142 : stepX86Sql sqlVarintCode
                  ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 2), UInt64.ofNat acc', UInt64.ofNat 0, b8.toUInt64, r12, r13, r14, r15⟩, addFlags64 (UInt64.ofNat (pos + 1)) (imm64OfInt 1), mem, 142⟩ =
                  some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 2), UInt64.ofNat acc' <<< (8 : UInt64), UInt64.ofNat 0, b8.toUInt64, r12, r13, r14, r15⟩, flShl8, mem, 146⟩ := by
                rw [step_shl64Imm8 _ _ _ _ _ vi_dec_142]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hShl8]
              have hOr8 : ((UInt64.ofNat acc' <<< (8 : UInt64)) ||| b8.toUInt64) =
                  UInt64.ofNat (acc' * 256 + b8.toNat) := by
                rw [uint8_toUInt64_eq_ofNat b8]
                exact uint64_shl8_or acc' b8.toNat hAcc'Lt (uint8_toNat_lt b8)
              have hStore := vi_multi_store_step mem srcBase srcLen dstBase maxVals count (pos + 2)
                (UInt64.ofNat (acc' * 256 + b8.toNat)) (UInt64.ofNat acc' <<< (8 : UInt64)) b8.toUInt64
                hOr8 hDstAddr hCountLt
                ⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 2), UInt64.ofNat acc' <<< (8 : UInt64), UInt64.ofNat 0, b8.toUInt64, r12, r13, r14, r15⟩
                flShl8 rfl rfl rfl rfl rfl rfl rfl rfl fuel
              rcases hStore with ⟨rf', fl', hExecS, hA', hC', hD', hS', hDi', h8', hCs'⟩
              refine ⟨rf', fl', 20, by omega, ?_, hA', hC', hD', hS', hDi', ?_, hCs'⟩
              · rw [show fuel + 20 = (fuel + 19) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_72 s72,
                    show fuel + 19 = (fuel + 18) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_75 s75,
                    show fuel + 18 = (fuel + 17) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_81 s81,
                    show fuel + 17 = (fuel + 16) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_86 s86,
                    show fuel + 16 = (fuel + 15) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_90 s90,
                    show fuel + 15 = (fuel + 14) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_94 s94,
                    show fuel + 14 = (fuel + 13) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_101 s101,
                    show fuel + 13 = (fuel + 12) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_107 s107,
                    show fuel + 12 = (fuel + 11) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_111 s111,
                    show fuel + 11 = (fuel + 10) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_114 s114,
                    show fuel + 10 = (fuel + 9) + 1 by omega,  execX86Sql_step _ _ _ _ vi_nr_118 s118,
                    show fuel + 9 = (fuel + 8) + 1 by omega,   execX86Sql_step _ _ _ _ vi_nr_124 s124,
                    show fuel + 8 = (fuel + 7) + 1 by omega,   execX86Sql_step _ _ _ _ vi_nr_127 s127,
                    show fuel + 7 = (fuel + 6) + 1 by omega,   execX86Sql_step _ _ _ _ vi_nr_133 s133,
                    show fuel + 6 = (fuel + 5) + 1 by omega,   execX86Sql_step _ _ _ _ vi_nr_138 s138,
                    show fuel + 5 = (fuel + 4) + 1 by omega,   execX86Sql_step _ _ _ _ vi_nr_142 s142]
                exact hExecS
              · rw [h8']
            · -- Truncated right before byte 8: jump PC 127 -> PC 162 (`ret`), zero writes, zero OOB read!
              have hZero : srcLen - (pos + 1) = 0 := by omega
              rw [hZero]; unfold sqlMemSlice sqlVarintDecodeAux
              have hAe8T : SqlCond.eval flCmp8 .ae = true := by rw [hAe8]; exact decide_eq_true (by omega)
              have s127 : stepX86Sql sqlVarintCode
                  ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat 0, UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flCmp8, mem, 127⟩ =
                  some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat 0, UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flCmp8, mem, 162⟩ := by
                rw [stepX86Sql_of_decode _ _ _ _ vi_dec_127]; exact execSqlOp_jcc_true _ .ae 29 6 162 hAe8T rfl
              have hExec : execX86Sql (fuel + 11 * (0 + 1) + 10) sqlVarintCode
                  ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, UInt64.ofNat acc, UInt64.ofNat (0 + 1), r11, r12, r13, r14, r15⟩, fl, mem, 72⟩ =
                  some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat 0, UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flCmp8, mem, 162⟩ := by
                rw [show fuel + 11 * (0 + 1) + 10 = (fuel + 20) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_72 s72,
                    show fuel + 20 = (fuel + 19) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_75 s75,
                    show fuel + 19 = (fuel + 18) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_81 s81,
                    show fuel + 18 = (fuel + 17) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_86 s86,
                    show fuel + 17 = (fuel + 16) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_90 s90,
                    show fuel + 16 = (fuel + 15) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_94 s94,
                    show fuel + 15 = (fuel + 14) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_101 s101,
                    show fuel + 14 = (fuel + 13) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_107 s107,
                    show fuel + 13 = (fuel + 12) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_111 s111,
                    show fuel + 12 = (fuel + 11) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_114 s114,
                    show fuel + 11 = (fuel + 10) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_118 s118,
                    show fuel + 10 = (fuel + 9) + 1 by omega,  execX86Sql_step _ _ _ _ vi_nr_124 s124,
                    show fuel + 9 = (fuel + 8) + 1 by omega,   execX86Sql_step _ _ _ _ vi_nr_127 s127,
                    execX86Sql_ret (fuel + 8) sqlVarintCode _ vi_ret_162]
              exact ⟨_, hExec, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
          · -- `m ≥ 1`: jump back PC 118 -> PC 72 and apply IH!
            have hNeT : SqlCond.eval flSub .ne = true := by
              unfold SqlCond.eval flSub; rw [cmpFlags64_zf]
              have h1 : imm64OfInt 1 = UInt64.ofNat 1 := rfl
              rw [h1]
              have hNeU : UInt64.ofNat (m + 1) ≠ UInt64.ofNat 1 := fun hEq => by
                have hN : (UInt64.ofNat (m + 1)).toNat = (UInt64.ofNat 1).toNat := by rw [hEq]
                rw [uint64_ofNat_toNat (m + 1) (by unfold sqlPow64; omega),
                    uint64_ofNat_toNat 1 (by unfold sqlPow64; omega)] at hN
                omega
              simp only [hNeU, decide_false, Bool.not_false]
            have s118 : stepX86Sql sqlVarintCode
                ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat m, UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flSub, mem, 118⟩ =
                some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat m, UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩, flSub, mem, 72⟩ := by
              rw [stepX86Sql_of_decode _ _ _ _ vi_dec_118]; exact execSqlOp_jcc_true _ .ne (-52) 6 72 hNeT (by dsimp only; decide)
            have hKeq : 8 - (m + 1) + 1 = 8 - m := by omega
            have hRec := ih (pos + 1) acc'
              ⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat acc', UInt64.ofNat m, UInt64.ofNat (b.toNat % 128), r12, r13, r14, r15⟩
              flSub fuel (by omega) (by omega) (by omega) (by rw [← hKeq]; exact hAcc'Lt)
              rfl rfl rfl rfl rfl rfl rfl rfl
            rw [hKeq]
            cases hDecRec : sqlVarintDecodeAux acc' (8 - m) (sqlMemSlice mem (srcBase + (pos + 1)) (srcLen - (pos + 1))) with
            | none =>
                rw [hDecRec] at hRec
                rcases hRec with ⟨stFinal, hRun, hA', hM', hCs'⟩
                refine ⟨stFinal, ?_, hA', hM', hCs'⟩
                rw [show fuel + 11 * (m + 1) + 10 = (fuel + 11 * m + 20) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_72 s72,
                    show fuel + 11 * m + 20 = (fuel + 11 * m + 19) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_75 s75,
                    show fuel + 11 * m + 19 = (fuel + 11 * m + 18) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_81 s81,
                    show fuel + 11 * m + 18 = (fuel + 11 * m + 17) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_86 s86,
                    show fuel + 11 * m + 17 = (fuel + 11 * m + 16) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_90 s90,
                    show fuel + 11 * m + 16 = (fuel + 11 * m + 15) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_94 s94,
                    show fuel + 11 * m + 15 = (fuel + 11 * m + 14) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_101 s101,
                    show fuel + 11 * m + 14 = (fuel + 11 * m + 13) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_107 s107,
                    show fuel + 11 * m + 13 = (fuel + 11 * m + 12) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_111 s111,
                    show fuel + 11 * m + 12 = (fuel + 11 * m + 11) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_114 s114,
                    show fuel + 11 * m + 11 = (fuel + 11 * m + 10) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_118 s118]
                exact hRun
            | some vc =>
                rcases vc with ⟨val, totalBytes⟩
                rw [hDecRec] at hRec
                rcases hRec with ⟨rf', fl', fUsed, hFLe, hRun, hA', hC', hD', hS', hDi', h8', hCs'⟩
                have hTB := sqlVarintDecodeAux_consumed _ _ _ _ _ (by omega) hDecRec
                refine ⟨rf', fl', fUsed + 11, by omega, ?_, hA', hC', hD', hS', hDi', ?_, hCs'⟩
                · rw [show fuel + (fUsed + 11) = (fuel + fUsed + 10) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_72 s72,
                      show fuel + fUsed + 10 = (fuel + fUsed + 9) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_75 s75,
                      show fuel + fUsed + 9 = (fuel + fUsed + 8) + 1 by omega,  execX86Sql_step _ _ _ _ vi_nr_81 s81,
                      show fuel + fUsed + 8 = (fuel + fUsed + 7) + 1 by omega,  execX86Sql_step _ _ _ _ vi_nr_86 s86,
                      show fuel + fUsed + 7 = (fuel + fUsed + 6) + 1 by omega,  execX86Sql_step _ _ _ _ vi_nr_90 s90,
                      show fuel + fUsed + 6 = (fuel + fUsed + 5) + 1 by omega,  execX86Sql_step _ _ _ _ vi_nr_94 s94,
                      show fuel + fUsed + 5 = (fuel + fUsed + 4) + 1 by omega,  execX86Sql_step _ _ _ _ vi_nr_101 s101,
                      show fuel + fUsed + 4 = (fuel + fUsed + 3) + 1 by omega,  execX86Sql_step _ _ _ _ vi_nr_107 s107,
                      show fuel + fUsed + 3 = (fuel + fUsed + 2) + 1 by omega,  execX86Sql_step _ _ _ _ vi_nr_111 s111,
                      show fuel + fUsed + 2 = (fuel + fUsed + 1) + 1 by omega,  execX86Sql_step _ _ _ _ vi_nr_114 s114,
                      show fuel + fUsed + 1 = (fuel + fUsed) + 1 by omega,      execX86Sql_step _ _ _ _ vi_nr_118 s118]
                  exact hRun
                · rw [h8']; congr 1; omega
      · -- Truncated input at PC 75 (`pos = srcLen`): jump to PC 162 (`ret`), zero writes, zero OOB reads!
        have hZero : srcLen - pos = 0 := by omega
        rw [hZero]; unfold sqlMemSlice sqlVarintDecodeAux
        have hAeT : SqlCond.eval flCmp .ae = true := by rw [hAe]; exact decide_eq_true (by omega)
        have s75 : stepX86Sql sqlVarintCode
            ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, UInt64.ofNat acc, UInt64.ofNat (m + 1), r11, r12, r13, r14, r15⟩, flCmp, mem, 75⟩ =
            some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, UInt64.ofNat acc, UInt64.ofNat (m + 1), r11, r12, r13, r14, r15⟩, flCmp, mem, 162⟩ := by
          rw [stepX86Sql_of_decode _ _ _ _ vi_dec_75]; exact execSqlOp_jcc_true _ .ae 81 6 162 hAeT rfl
        have hExec : execX86Sql (fuel + 11 * (m + 1) + 10) sqlVarintCode
            ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, UInt64.ofNat acc, UInt64.ofNat (m + 1), r11, r12, r13, r14, r15⟩, fl, mem, 72⟩ =
            some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, UInt64.ofNat acc, UInt64.ofNat (m + 1), r11, r12, r13, r14, r15⟩, flCmp, mem, 162⟩ := by
          rw [show fuel + 11 * (m + 1) + 10 = (fuel + 11 * m + 20) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_72 s72,
              show fuel + 11 * m + 20 = (fuel + 11 * m + 19) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_75 s75,
              execX86Sql_ret (fuel + 11 * m + 19) sqlVarintCode _ vi_ret_162]
        exact ⟨_, hExec, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Main batch decoding loop of `sql_varint_batch_x86` starting at `rip = 5`, by induction on
`remVals = maxVals - count`. -/
private theorem vi_batch_loop
    (srcBase srcLen dstBase maxVals : Nat)
    (hSrcAddr : srcBase + srcLen < sqlPow64)
    (hDstAddr : dstBase + maxVals * 8 < sqlPow64)
    (hDisj : dstBase + maxVals * 8 ≤ srcBase ∨ srcBase + srcLen ≤ dstBase)
    (remVals : Nat) :
    ∀ (count pos : Nat) (mem : Nat → UInt8) (rf : SqlRegFile) (fl : SqlFlags),
      count + remVals = maxVals → pos ≤ srcLen →
      rf.rax = UInt64.ofNat count →
      rf.rcx = UInt64.ofNat maxVals →
      rf.rdx = UInt64.ofNat dstBase →
      rf.rsi = UInt64.ofNat srcLen →
      rf.rdi = UInt64.ofNat srcBase →
      rf.r8  = UInt64.ofNat pos →
      let vals := sqlVarintBatchSpec mem srcBase pos srcLen remVals
      ∃ stFinal,
        execX86Sql (100 * remVals + 100) sqlVarintCode { regs := rf, flags := fl, mem := mem, rip := 5 } = some stFinal ∧
        stFinal.regs.rax = UInt64.ofNat (count + vals.length) ∧
        (∀ j, (hj : j < vals.length) → readMemU64 stFinal.mem (dstBase + (count + j) * 8) = vals[j]) ∧
        sysvCalleeSavedEq stFinal.regs rf ∧
        (∀ a : Nat, (a < dstBase + count * 8 ∨ dstBase + (count + vals.length) * 8 ≤ a) → stFinal.mem a = mem a) := by
  induction remVals with
  | zero =>
      intro count pos mem rf fl hSum _ hRax hRcx hRdx hRsi hRdi hR8
      cases rf with | mk rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15 =>
      dsimp only at hRax hRcx hRdx hRsi hRdi hR8
      subst hRax; subst hRcx; subst hRdx; subst hRsi; subst hRdi; subst hR8
      have hEqC : count = maxVals := by omega
      subst hEqC
      let fl5 := cmpFlags64 (UInt64.ofNat count) (UInt64.ofNat count)
      have hAeT : SqlCond.eval fl5 .ae = true := by
        unfold SqlCond.eval fl5 cmpFlags64; dsimp only; simp
      have s5 : stepX86Sql sqlVarintCode
          ⟨⟨UInt64.ofNat count, UInt64.ofNat count, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem, 5⟩ =
          some ⟨⟨UInt64.ofNat count, UInt64.ofNat count, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl5, mem, 8⟩ := by
        rw [step_cmp64RR _ _ _ _ _ vi_dec_5]; rfl
      have s8 : stepX86Sql sqlVarintCode
          ⟨⟨UInt64.ofNat count, UInt64.ofNat count, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl5, mem, 8⟩ =
          some ⟨⟨UInt64.ofNat count, UInt64.ofNat count, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl5, mem, 162⟩ := by
        rw [stepX86Sql_of_decode _ _ _ _ vi_dec_8]; exact execSqlOp_jcc_true _ .ae 148 6 162 hAeT rfl
      have hExec : execX86Sql (100 * 0 + 100) sqlVarintCode
          ⟨⟨UInt64.ofNat count, UInt64.ofNat count, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem, 5⟩ =
          some ⟨⟨UInt64.ofNat count, UInt64.ofNat count, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl5, mem, 162⟩ :=
        (execX86Sql_step 99 _ _ _ vi_nr_5 s5).trans <|
        (execX86Sql_step 98 _ _ _ vi_nr_8 s8).trans <|
        execX86Sql_ret 98 sqlVarintCode _ vi_ret_162
      refine ⟨_, hExec, rfl, fun j hj => by simp [sqlVarintBatchSpec] at hj, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  | succ rv ih =>
      intro count pos mem rf fl hSum hPosLe hRax hRcx hRdx hRsi hRdi hR8
      cases rf with | mk rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15 =>
      dsimp only at hRax hRcx hRdx hRsi hRdi hR8
      subst hRax; subst hRcx; subst hRdx; subst hRsi; subst hRdi; subst hR8
      let fl5 := cmpFlags64 (UInt64.ofNat count) (UInt64.ofNat maxVals)
      have hAe5F : SqlCond.eval fl5 .ae = false := by
        unfold SqlCond.eval fl5 cmpFlags64; dsimp only
        rw [uint64_ofNat_toNat count (by omega), uint64_ofNat_toNat maxVals (by omega)]
        simp [show count < maxVals by omega]
      have s5 : stepX86Sql sqlVarintCode
          ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem, 5⟩ =
          some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl5, mem, 8⟩ := by
        rw [step_cmp64RR _ _ _ _ _ vi_dec_5]; rfl
      have s8 : stepX86Sql sqlVarintCode
          ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl5, mem, 8⟩ =
          some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl5, mem, 14⟩ := by
        rw [stepX86Sql_of_decode _ _ _ _ vi_dec_8]; exact execSqlOp_jcc_false _ .ae 148 6 hAe5F
      let fl14 := cmpFlags64 (UInt64.ofNat pos) (UInt64.ofNat srcLen)
      have s14 : stepX86Sql sqlVarintCode
          ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl5, mem, 14⟩ =
          some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl14, mem, 17⟩ := by
        rw [step_cmp64RR _ _ _ _ _ vi_dec_14]; rfl
      have hAe14 : SqlCond.eval fl14 .ae = decide (srcLen ≤ pos) := by
        unfold SqlCond.eval fl14 cmpFlags64; dsimp only
        rw [uint64_ofNat_toNat pos (by omega), uint64_ofNat_toNat srcLen (by omega)]
        by_cases h : pos < srcLen <;> simp [h] <;> omega
      by_cases hPosLt : pos < srcLen
      · -- At least 1 byte remaining at `srcBase + pos`
        have hAe14F : SqlCond.eval fl14 .ae = false := by rw [hAe14]; exact decide_eq_false (by omega)
        have hAddr0 : (UInt64.ofNat srcBase + UInt64.ofNat pos).toNat = srcBase + pos := by
          rw [uint64_add_ofNat srcBase pos (by omega), uint64_ofNat_toNat _ (by omega)]
        have hPosAdd1 : UInt64.ofNat pos + imm64OfInt 1 = UInt64.ofNat (pos + 1) := by
          have h1 : imm64OfInt 1 = UInt64.ofNat 1 := rfl
          rw [h1]; exact uint64_add_ofNat pos 1 (by omega)
        let b0 : UInt8 := mem (srcBase + pos)
        let fl28 := logicFlags32 (b0.toUInt64.toUInt32 &&& (128 : UInt32))
        have s17 : stepX86Sql sqlVarintCode
            ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl14, mem, 17⟩ =
            some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl14, mem, 23⟩ := by
          rw [stepX86Sql_of_decode _ _ _ _ vi_dec_17]; exact execSqlOp_jcc_false _ .ae 139 6 hAe14F
        have s23 : stepX86Sql sqlVarintCode
            ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl14, mem, 23⟩ =
            some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, b0.toUInt64, r10, r11, r12, r13, r14, r15⟩, fl14, mem, 28⟩ := by
          rw [step_loadU8Indexed1 _ _ _ _ _ _ vi_dec_23]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hAddr0]
        have s28 : stepX86Sql sqlVarintCode
            ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, b0.toUInt64, r10, r11, r12, r13, r14, r15⟩, fl14, mem, 28⟩ =
            some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, b0.toUInt64, r10, r11, r12, r13, r14, r15⟩, fl28, mem, 35⟩ := by
          rw [step_test32Imm32 _ _ _ _ _ vi_dec_28]; rfl
        have hNe28 : SqlCond.eval fl28 .ne = decide (¬ (b0.toNat < 128)) := by
          unfold SqlCond.eval fl28 logicFlags32; dsimp only
          rw [uint8_and_128_eq_zero b0]
          by_cases h : b0.toNat < 128 <;> simp [h]
        by_cases hFast : b0.toNat < 128
        · -- 1-byte fast path (`b0 < 0x80`): PC 35 -> 41, 45, 49, 53 -> 5!
          have hNeF : SqlCond.eval fl28 .ne = false := by rw [hNe28]; exact decide_eq_false (fun h => h hFast)
          have hDstSlot : (UInt64.ofNat dstBase + UInt64.ofNat count * 8).toNat = dstBase + count * 8 :=
            uint64_addr_indexed8 dstBase count (by omega)
          have hCountAdd1 : UInt64.ofNat count + imm64OfInt 1 = UInt64.ofNat (count + 1) := by
            have h1 : imm64OfInt 1 = UInt64.ofNat 1 := rfl
            rw [h1]; exact uint64_add_ofNat count 1 (by omega)
          let mem1 := writeMemU64 mem (dstBase + count * 8) b0.toUInt64
          have s35 : stepX86Sql sqlVarintCode
              ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, b0.toUInt64, r10, r11, r12, r13, r14, r15⟩, fl28, mem, 35⟩ =
              some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, b0.toUInt64, r10, r11, r12, r13, r14, r15⟩, fl28, mem, 41⟩ := by
            rw [stepX86Sql_of_decode _ _ _ _ vi_dec_35]; exact execSqlOp_jcc_false _ .ne 17 6 hNeF
          have s41 : stepX86Sql sqlVarintCode
              ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, b0.toUInt64, r10, r11, r12, r13, r14, r15⟩, fl28, mem, 41⟩ =
              some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, b0.toUInt64, r10, r11, r12, r13, r14, r15⟩, fl28, mem1, 45⟩ := by
            rw [step_store64Indexed8 _ _ _ _ _ _ vi_dec_41]; dsimp only [SqlRegFile.get]; rw [hDstSlot]
          have s45 : stepX86Sql sqlVarintCode
              ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, b0.toUInt64, r10, r11, r12, r13, r14, r15⟩, fl28, mem1, 45⟩ =
              some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), b0.toUInt64, r10, r11, r12, r13, r14, r15⟩, addFlags64 (UInt64.ofNat pos) (imm64OfInt 1), mem1, 49⟩ := by
            rw [step_add64Imm8 _ _ _ _ _ vi_dec_45]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hPosAdd1]
          have s49 : stepX86Sql sqlVarintCode
              ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), b0.toUInt64, r10, r11, r12, r13, r14, r15⟩, addFlags64 (UInt64.ofNat pos) (imm64OfInt 1), mem1, 49⟩ =
              some ⟨⟨UInt64.ofNat (count + 1), UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), b0.toUInt64, r10, r11, r12, r13, r14, r15⟩, addFlags64 (UInt64.ofNat count) (imm64OfInt 1), mem1, 53⟩ := by
            rw [step_add64Imm8 _ _ _ _ _ vi_dec_49]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hCountAdd1]
          have s53 : stepX86Sql sqlVarintCode
              ⟨⟨UInt64.ofNat (count + 1), UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), b0.toUInt64, r10, r11, r12, r13, r14, r15⟩, addFlags64 (UInt64.ofNat count) (imm64OfInt 1), mem1, 53⟩ =
              some ⟨⟨UInt64.ofNat (count + 1), UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), b0.toUInt64, r10, r11, r12, r13, r14, r15⟩, addFlags64 (UInt64.ofNat count) (imm64OfInt 1), mem1, 5⟩ := by
            rw [stepX86Sql_of_decode _ _ _ _ vi_dec_53]; exact execSqlOp_jmp _ (-53) 5 5 (by dsimp only; decide)
          have hSpec1 : sqlVarintBatchSpec mem srcBase pos srcLen (rv + 1) =
              b0.toUInt64 :: sqlVarintBatchSpec mem1 srcBase (pos + 1) srcLen rv := by
            conv => lhs; unfold sqlVarintBatchSpec
            simp only [hPosLt, ↓reduceIte]
            unfold sqlVarintDecode
            rw [sqlMemSlice_cons_of_lt mem srcBase pos srcLen hPosLt]
            unfold sqlVarintDecodeAux
            simp only [show (0 == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
              Nat.zero_mul, Nat.zero_add, show (mem (srcBase + pos)).toNat < 128 from hFast,
              Nat.mod_eq_of_lt (show (mem (srcBase + pos)).toNat < 128 from hFast),
              ← uint8_toUInt64_eq_ofNat]
            congr 1
            apply sqlVarintBatchSpec_congr
            intro i hi
            exact (writeMemU64_frame mem (dstBase + count * 8) (srcBase + i) b0.toUInt64 (by omega)).symm
          have hRec := ih (count + 1) (pos + 1) mem1
            ⟨UInt64.ofNat (count + 1), UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), b0.toUInt64, r10, r11, r12, r13, r14, r15⟩
            (addFlags64 (UInt64.ofNat count) (imm64OfInt 1)) (by omega) (by omega) rfl rfl rfl rfl rfl rfl
          dsimp only at hRec ⊢
          rcases hRec with ⟨stFinal, hRun, hA', hVals', hCs', hFrame'⟩
          rw [hSpec1]
          refine ⟨stFinal, ?_, ?_, ?_, hCs', ?_⟩
          · rw [show 100 * (rv + 1) + 100 = (100 * rv + 199) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_5 s5,
                show 100 * rv + 199 = (100 * rv + 198) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_8 s8,
                show 100 * rv + 198 = (100 * rv + 197) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_14 s14,
                show 100 * rv + 197 = (100 * rv + 196) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_17 s17,
                show 100 * rv + 196 = (100 * rv + 195) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_23 s23,
                show 100 * rv + 195 = (100 * rv + 194) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_28 s28,
                show 100 * rv + 194 = (100 * rv + 193) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_35 s35,
                show 100 * rv + 193 = (100 * rv + 192) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_41 s41,
                show 100 * rv + 192 = (100 * rv + 191) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_45 s45,
                show 100 * rv + 191 = (100 * rv + 190) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_49 s49,
                show 100 * rv + 190 = (100 * rv + 189) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_53 s53]
            exact execX86Sql_fuel_mono (100 * rv + 100) (100 * rv + 189) _ _ _ (by omega) hRun
          · rw [hA', List.length_cons]; congr 1; omega
          · intro j hj
            cases j with
            | zero =>
                simp only [Nat.add_zero, List.getElem_cons_zero]
                have hUnchanged : readMemU64 stFinal.mem (dstBase + count * 8) = readMemU64 mem1 (dstBase + count * 8) := by
                  apply readMemU64_congr; intro k hk
                  exact hFrame' (dstBase + count * 8 + k) (Or.inl (by omega))
                rw [hUnchanged]
                exact readMemU64_writeMemU64_same mem (dstBase + count * 8) b0.toUInt64
            | succ j' =>
                simp only [List.length_cons] at hj
                have h := hVals' j' (by omega)
                rw [show dstBase + (count + (j' + 1)) * 8 = dstBase + (count + 1 + j') * 8 by omega]
                exact h
          · intro a hOut
            simp only [List.length_cons] at hOut
            rw [hFrame' a (by omega)]
            exact writeMemU64_frame mem (dstBase + count * 8) a b0.toUInt64 (by omega)
        · -- Multi-byte path (`b0 ≥ 0x80`): PC 35 -> 58, 62, 66 -> PC 72 (`vi_cont_loop 7`)!
          have hNeT : SqlCond.eval fl28 .ne = true := by rw [hNe28]; exact decide_eq_true hFast
          have hAnd0 : (b0.toUInt64.toUInt32 &&& imm32OfInt 127).toUInt64 = UInt64.ofNat (b0.toNat % 128) :=
            uint8_and_127_eq_mod b0
          let fl58 := logicFlags32 (b0.toUInt64.toUInt32 &&& imm32OfInt 127)
          let fl62 := addFlags64 (UInt64.ofNat pos) (imm64OfInt 1)
          have s35 : stepX86Sql sqlVarintCode
              ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, b0.toUInt64, r10, r11, r12, r13, r14, r15⟩, fl28, mem, 35⟩ =
              some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, b0.toUInt64, r10, r11, r12, r13, r14, r15⟩, fl28, mem, 58⟩ := by
            rw [stepX86Sql_of_decode _ _ _ _ vi_dec_35]; exact execSqlOp_jcc_true _ .ne 17 6 58 hNeT rfl
          have s58 : stepX86Sql sqlVarintCode
              ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, b0.toUInt64, r10, r11, r12, r13, r14, r15⟩, fl28, mem, 58⟩ =
              some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, UInt64.ofNat (b0.toNat % 128), r10, r11, r12, r13, r14, r15⟩, fl58, mem, 62⟩ := by
            rw [step_and32Imm8 _ _ _ _ _ vi_dec_58]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hAnd0]
          have s62 : stepX86Sql sqlVarintCode
              ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, UInt64.ofNat (b0.toNat % 128), r10, r11, r12, r13, r14, r15⟩, fl58, mem, 62⟩ =
              some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat (b0.toNat % 128), r10, r11, r12, r13, r14, r15⟩, fl62, mem, 66⟩ := by
            rw [step_add64Imm8 _ _ _ _ _ vi_dec_62]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hPosAdd1]
          have s66 : stepX86Sql sqlVarintCode
              ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat (b0.toNat % 128), r10, r11, r12, r13, r14, r15⟩, fl62, mem, 66⟩ =
              some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat (b0.toNat % 128), UInt64.ofNat 7, r11, r12, r13, r14, r15⟩, fl62, mem, 72⟩ := by
            rw [step_mov32Imm _ _ _ _ _ vi_dec_66]; rfl
          have hDecUnfold : sqlVarintDecode (sqlMemSlice mem (srcBase + pos) (srcLen - pos)) =
              sqlVarintDecodeAux (b0.toNat % 128) 1 (sqlMemSlice mem (srcBase + (pos + 1)) (srcLen - (pos + 1))) := by
            unfold sqlVarintDecode
            rw [sqlMemSlice_cons_of_lt mem srcBase pos srcLen hPosLt]
            conv => lhs; unfold sqlVarintDecodeAux
            simp only [show (0 == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
              Nat.zero_mul, Nat.zero_add, show ¬ ((mem (srcBase + pos)).toNat < 128) from hFast]
            rfl
          have hCont := vi_cont_loop mem srcBase srcLen dstBase maxVals count hSrcAddr (by omega) (by omega)
            7 (pos + 1) (b0.toNat % 128)
            ⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat (b0.toNat % 128), UInt64.ofNat 7, r11, r12, r13, r14, r15⟩
            fl62 (100 * rv + 100) (by omega) (by omega) (by omega) (by have := Nat.mod_lt b0.toNat (by omega : 0 < 128); omega)
            rfl rfl rfl rfl rfl rfl rfl rfl
          cases hDec : sqlVarintDecodeAux (b0.toNat % 128) 1 (sqlMemSlice mem (srcBase + (pos + 1)) (srcLen - (pos + 1))) with
          | none =>
              rw [hDec] at hCont
              rcases hCont with ⟨stFinal, hRun, hA', hM', hCs'⟩
              have hSpecNil : sqlVarintBatchSpec mem srcBase pos srcLen (rv + 1) = [] := by
                unfold sqlVarintBatchSpec; simp only [hPosLt, ↓reduceIte, hDecUnfold, hDec]
              dsimp only; rw [hSpecNil]
              refine ⟨stFinal, ?_, hA', fun j hj => by simp at hj, hCs', fun _ _ => by rw [hM']⟩
              rw [show 100 * (rv + 1) + 100 = (100 * rv + 199) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_5 s5,
                  show 100 * rv + 199 = (100 * rv + 198) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_8 s8,
                  show 100 * rv + 198 = (100 * rv + 197) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_14 s14,
                  show 100 * rv + 197 = (100 * rv + 196) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_17 s17,
                  show 100 * rv + 196 = (100 * rv + 195) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_23 s23,
                  show 100 * rv + 195 = (100 * rv + 194) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_28 s28,
                  show 100 * rv + 194 = (100 * rv + 193) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_35 s35,
                  show 100 * rv + 193 = (100 * rv + 192) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_58 s58,
                  show 100 * rv + 192 = (100 * rv + 191) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_62 s62,
                  show 100 * rv + 191 = (100 * rv + 190) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_66 s66]
              exact execX86Sql_fuel_mono (100 * rv + 100 + 11 * 7 + 10) (100 * rv + 190) _ _ _ (by omega) hRun
          | some vc =>
              rcases vc with ⟨val, totalBytes⟩
              rw [hDec] at hCont
              rcases hCont with ⟨rf1, fl1, fUsed, hFLe, hRunC, hA1, hC1, hD1, hS1, hDi1, h81, hCs1⟩
              have hTB := sqlVarintDecodeAux_consumed _ _ _ _ _ (by omega) hDec
              have hSliceLen : (sqlMemSlice mem (srcBase + (pos + 1)) (srcLen - (pos + 1))).length = srcLen - (pos + 1) := by
                have aux : ∀ a n, (sqlMemSlice mem a n).length = n := by
                  intro a n; induction n generalizing a with
                  | zero => rfl
                  | succ k ihk => unfold sqlMemSlice; simp [ihk]
                exact aux _ _
              have hPosNextLe : pos + totalBytes ≤ srcLen := by omega
              let mem1 := writeMemU64 mem (dstBase + count * 8) (UInt64.ofNat val)
              have hSpecCons : sqlVarintBatchSpec mem srcBase pos srcLen (rv + 1) =
                  UInt64.ofNat val :: sqlVarintBatchSpec mem1 srcBase (pos + totalBytes) srcLen rv := by
                conv => lhs; unfold sqlVarintBatchSpec
                simp only [hPosLt, ↓reduceIte, hDecUnfold, hDec]
                congr 1
                apply sqlVarintBatchSpec_congr
                intro i hi
                exact (writeMemU64_frame mem (dstBase + count * 8) (srcBase + i) (UInt64.ofNat val) (by omega)).symm
              have hPosEq : pos + 1 + (totalBytes - 1) = pos + totalBytes := by omega
              rw [hPosEq] at h81
              have hRec := ih (count + 1) (pos + totalBytes) mem1 rf1 fl1
                (by omega) hPosNextLe hA1 hC1 hD1 hS1 hDi1 h81
              dsimp only at hRec ⊢
              rcases hRec with ⟨stFinal, hRunR, hAf, hValsf, hCsf, hFramef⟩
              rw [hSpecCons]
              have hExec72 : execX86Sql (100 * rv + 100 + fUsed) sqlVarintCode
                  ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat (pos + 1), UInt64.ofNat (b0.toNat % 128), UInt64.ofNat 7, r11, r12, r13, r14, r15⟩, fl62, mem, 72⟩ =
                  some stFinal := hRunC.trans hRunR
              refine ⟨stFinal, ?_, ?_, ?_, ?_, ?_⟩
              · rw [show 100 * (rv + 1) + 100 = (100 * rv + 199) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_5 s5,
                    show 100 * rv + 199 = (100 * rv + 198) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_8 s8,
                    show 100 * rv + 198 = (100 * rv + 197) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_14 s14,
                    show 100 * rv + 197 = (100 * rv + 196) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_17 s17,
                    show 100 * rv + 196 = (100 * rv + 195) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_23 s23,
                    show 100 * rv + 195 = (100 * rv + 194) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_28 s28,
                    show 100 * rv + 194 = (100 * rv + 193) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_35 s35,
                    show 100 * rv + 193 = (100 * rv + 192) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_58 s58,
                    show 100 * rv + 192 = (100 * rv + 191) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_62 s62,
                    show 100 * rv + 191 = (100 * rv + 190) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_66 s66]
                exact execX86Sql_fuel_mono (100 * rv + 100 + fUsed) (100 * rv + 190) _ _ _ (by omega) hExec72
              · rw [hAf, List.length_cons]; congr 1; omega
              · intro j hj
                cases j with
                | zero =>
                    simp only [Nat.add_zero, List.getElem_cons_zero]
                    have hUnchanged : readMemU64 stFinal.mem (dstBase + count * 8) = readMemU64 mem1 (dstBase + count * 8) := by
                      apply readMemU64_congr; intro k hk
                      exact hFramef (dstBase + count * 8 + k) (Or.inl (by omega))
                    rw [hUnchanged]
                    exact readMemU64_writeMemU64_same mem (dstBase + count * 8) (UInt64.ofNat val)
                | succ j' =>
                    simp only [List.length_cons] at hj
                    have h := hValsf j' (by omega)
                    rw [show dstBase + (count + (j' + 1)) * 8 = dstBase + (count + 1 + j') * 8 by omega]
                    exact h
              · exact ⟨hCsf.1.trans hCs1.1, hCsf.2.1.trans hCs1.2.1, hCsf.2.2.1.trans hCs1.2.2.1,
                  hCsf.2.2.2.1.trans hCs1.2.2.2.1, hCsf.2.2.2.2.1.trans hCs1.2.2.2.2.1,
                  hCsf.2.2.2.2.2.1.trans hCs1.2.2.2.2.2.1, hCsf.2.2.2.2.2.2.trans hCs1.2.2.2.2.2.2⟩
              · intro a hOut
                simp only [List.length_cons] at hOut
                rw [hFramef a (by omega)]
                exact writeMemU64_frame mem (dstBase + count * 8) a (UInt64.ofNat val) (by omega)
      · -- `pos = srcLen`: end of input buffer -> jump PC 17 to PC 162 (`ret`) without reading `mem (srcBase + srcLen)`!
        have hAe14T : SqlCond.eval fl14 .ae = true := by rw [hAe14]; exact decide_eq_true (by omega)
        have s17 : stepX86Sql sqlVarintCode
            ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl14, mem, 17⟩ =
            some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl14, mem, 162⟩ := by
          rw [stepX86Sql_of_decode _ _ _ _ vi_dec_17]; exact execSqlOp_jcc_true _ .ae 139 6 162 hAe14T rfl
        have hSpecNil : sqlVarintBatchSpec mem srcBase pos srcLen (rv + 1) = [] := by
          unfold sqlVarintBatchSpec; simp only [hPosLt, ↓reduceIte]
        dsimp only; rw [hSpecNil]
        have hExec : execX86Sql (100 * (rv + 1) + 100) sqlVarintCode
            ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl, mem, 5⟩ =
            some ⟨⟨UInt64.ofNat count, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat pos, r9, r10, r11, r12, r13, r14, r15⟩, fl14, mem, 162⟩ := by
          rw [show 100 * (rv + 1) + 100 = (100 * rv + 199) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_5 s5,
              show 100 * rv + 199 = (100 * rv + 198) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_8 s8,
              show 100 * rv + 198 = (100 * rv + 197) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_14 s14,
              show 100 * rv + 197 = (100 * rv + 196) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_17 s17,
              execX86Sql_ret (100 * rv + 196) sqlVarintCode _ vi_ret_162]
        refine ⟨_, hExec, rfl, fun j hj => by simp at hj, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- **MASTER BEHAVIORAL REFINEMENT THEOREM 3 (`sql_varint_batch_x86`, 163 verbatim bytes):**
Executing the exact verbatim 163-byte `sql_varint_batch_x86` machine code via `execX86Sql` on
ANY source byte buffer `[srcBase, srcBase + srcLen)`, ANY disjoint destination `u64` array
`[dstBase, dstBase + maxVals * 8)`, ANY arbitrary initial memory `mem0` (including arbitrary
`stackMem0` AND arbitrary adversarial bytes beyond `srcBase + srcLen`!), and ANY initial System V
callee-saved register state `(rbx, rbp, r12..r15, rsp)` and flags:
1. Halts cleanly on `ret` (`0xC3`) in at most `100 * maxVals + 102` steps,
2. Returns the exact count `vals.length` in `rax` where `vals = sqlVarintBatchSpec mem0 srcBase 0 srcLen maxVals`
   (matching `sqlVarintDecode` for ALL 1-byte fast-path and 2..=9-byte SQLite3 big-endian varints!),
3. Writes EVERY decoded `u64` value `vals[j]` bit-for-bit to `dstBase + j * 8`,
4. Preserves ALL 6 System V callee-saved GPRs (`rbx, rbp, r12..r15`) and `rsp` identically,
5. Preserves EVERY byte of memory outside `[dstBase, dstBase + vals.length * 8)` identically
   (zero partial writes on truncated input, arbitrary `stackMem0` untouched!). -/
theorem sqlVarintBatchX86_refines_spec
    (mem0 : Nat → UInt8) (srcBase srcLen dstBase maxVals : Nat)
    (hSrcAddr : srcBase + srcLen < sqlPow64)
    (hDstAddr : dstBase + maxVals * 8 < sqlPow64)
    (hDisj : dstBase + maxVals * 8 ≤ srcBase ∨ srcBase + srcLen ≤ dstBase)
    (rf0 : SqlRegFile) (fl0 : SqlFlags)
    (hRdi : rf0.rdi = UInt64.ofNat srcBase)
    (hRsi : rf0.rsi = UInt64.ofNat srcLen)
    (hRdx : rf0.rdx = UInt64.ofNat dstBase)
    (hRcx : rf0.rcx = UInt64.ofNat maxVals) :
    let vals := sqlVarintBatchSpec mem0 srcBase 0 srcLen maxVals
    ∃ stFinal,
      execX86Sql (100 * maxVals + 102) (fun i => sqlVarintBatchX86Bytes[i]?)
        { regs := rf0, flags := fl0, mem := mem0, rip := 0 } = some stFinal ∧
      stFinal.regs.rax = UInt64.ofNat vals.length ∧
      (∀ j, (hj : j < vals.length) → readMemU64 stFinal.mem (dstBase + j * 8) = vals[j]) ∧
      sysvCalleeSavedEq stFinal.regs rf0 ∧
      (∀ a : Nat, (a < dstBase ∨ dstBase + vals.length * 8 ≤ a) → stFinal.mem a = mem0 a) := by
  have hFun : (fun i => sqlVarintBatchX86Bytes[i]?) = sqlVarintCode := funext sqlVarintCode_eq
  rw [hFun]
  cases rf0 with | mk rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15 =>
  dsimp only at hRdi hRsi hRdx hRcx
  subst hRdi; subst hRsi; subst hRdx; subst hRcx
  have hXorRax : (rax.toUInt32 ^^^ rax.toUInt32).toUInt64 = UInt64.ofNat 0 := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (rax.toUInt32.toBitVec ^^^ rax.toUInt32.toBitVec).toNat = 0; simp
  have hXorR8 : (r8.toUInt32 ^^^ r8.toUInt32).toUInt64 = UInt64.ofNat 0 := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (r8.toUInt32.toBitVec ^^^ r8.toUInt32.toBitVec).toNat = 0; simp
  have s0 : stepX86Sql sqlVarintCode
      ⟨⟨rax, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, r8, r9, r10, r11, r12, r13, r14, r15⟩, fl0, mem0, 0⟩ =
      some ⟨⟨UInt64.ofNat 0, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, r8, r9, r10, r11, r12, r13, r14, r15⟩, logicFlags32 (rax.toUInt32 ^^^ rax.toUInt32), mem0, 2⟩ := by
    rw [step_xor32RR _ _ _ _ _ vi_dec_0]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hXorRax]
  have s2 : stepX86Sql sqlVarintCode
      ⟨⟨UInt64.ofNat 0, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, r8, r9, r10, r11, r12, r13, r14, r15⟩, logicFlags32 (rax.toUInt32 ^^^ rax.toUInt32), mem0, 2⟩ =
      some ⟨⟨UInt64.ofNat 0, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat 0, r9, r10, r11, r12, r13, r14, r15⟩, logicFlags32 (r8.toUInt32 ^^^ r8.toUInt32), mem0, 5⟩ := by
    rw [step_xor32RR _ _ _ _ _ vi_dec_2]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [hXorR8]
  have hLoop := vi_batch_loop srcBase srcLen dstBase maxVals hSrcAddr hDstAddr hDisj maxVals
    0 0 mem0
    ⟨UInt64.ofNat 0, UInt64.ofNat maxVals, UInt64.ofNat dstBase, rbx, rsp, rbp, UInt64.ofNat srcLen, UInt64.ofNat srcBase, UInt64.ofNat 0, r9, r10, r11, r12, r13, r14, r15⟩
    (logicFlags32 (r8.toUInt32 ^^^ r8.toUInt32)) (by omega) (by omega) rfl rfl rfl rfl rfl rfl
  dsimp only at hLoop ⊢
  rcases hLoop with ⟨stFinal, hRun, hA, hVals, hCs, hFrame⟩
  refine ⟨stFinal, ?_, by simpa using hA, ?_, hCs, ?_⟩
  · rw [show 100 * maxVals + 102 = (100 * maxVals + 101) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_0 s0,
        show 100 * maxVals + 101 = (100 * maxVals + 100) + 1 by omega, execX86Sql_step _ _ _ _ vi_nr_2 s2]
    exact hRun
  · intro j hj; simpa using hVals j hj
  · intro a hOut; exact hFrame a (by omega)

/-- Universal Truncated-Varint & Zero-OOB-Read Corollary for `sql_varint_batch_x86`:
For ANY truncated varint buffer of length `srcLen ≤ 8` where every byte inside `[srcBase, srcBase + srcLen)`
has continuation bit `0x80` set — and completely ARBITRARY (even terminating `0x00`!) bytes at
`srcBase + srcLen` and beyond — executing the verbatim 163-byte `sql_varint_batch_x86` stops
cleanly on `ret`, returns `rax = 0`, preserves ALL callee-saved registers & `rsp`, and performs
ZERO writes to memory (`stFinal.mem = mem0`)! -/
theorem sqlVarintBatchX86_truncated_stops_cleanly_no_oob
    (mem0 : Nat → UInt8) (srcBase srcLen dstBase maxVals : Nat)
    (hLenLe8 : srcLen ≤ 8)
    (hAllCont : ∀ i, i < srcLen → 128 ≤ (mem0 (srcBase + i)).toNat)
    (hSrcAddr : srcBase + srcLen < sqlPow64)
    (hDstAddr : dstBase + maxVals * 8 < sqlPow64)
    (hDisj : dstBase + maxVals * 8 ≤ srcBase ∨ srcBase + srcLen ≤ dstBase)
    (rf0 : SqlRegFile) (fl0 : SqlFlags)
    (hRdi : rf0.rdi = UInt64.ofNat srcBase)
    (hRsi : rf0.rsi = UInt64.ofNat srcLen)
    (hRdx : rf0.rdx = UInt64.ofNat dstBase)
    (hRcx : rf0.rcx = UInt64.ofNat maxVals) :
    ∃ stFinal,
      execX86Sql (100 * maxVals + 102) (fun i => sqlVarintBatchX86Bytes[i]?)
        { regs := rf0, flags := fl0, mem := mem0, rip := 0 } = some stFinal ∧
      stFinal.regs.rax = UInt64.ofNat 0 ∧
      sysvCalleeSavedEq stFinal.regs rf0 ∧
      stFinal.mem = mem0 := by
  have hAuxNone : ∀ (bs : List UInt8) (k acc : Nat),
      k + bs.length ≤ 8 → (∀ b ∈ bs, 128 ≤ b.toNat) → sqlVarintDecodeAux acc k bs = none := by
    intro bs
    induction bs with
    | nil => intros; rfl
    | cons b rest ih =>
        intro k acc hlen hcont
        have hk8 : (k == 8) = false := beq_false_of_ne (by simp at hlen; omega)
        have hb : 128 ≤ b.toNat := hcont b (by simp)
        unfold sqlVarintDecodeAux
        simp only [hk8, Bool.false_eq_true, ↓reduceIte, show ¬ (b.toNat < 128) by omega]
        exact ih (k + 1) (acc * 128 + b.toNat % 128) (by simp at hlen; omega) (fun x hx => hcont x (by simp [hx]))
  have hSliceProps : ∀ (a n : Nat),
      (∀ i, i < n → 128 ≤ (mem0 (a + i)).toNat) →
      (sqlMemSlice mem0 a n).length = n ∧ (∀ b ∈ sqlMemSlice mem0 a n, 128 ≤ b.toNat) := by
    intro a n
    induction n generalizing a with
    | zero => intro _; exact ⟨rfl, fun _ h => by cases h⟩
    | succ m ih =>
        intro hc
        unfold sqlMemSlice
        have hRec := ih (a + 1) (fun i hi => by
          have h1 := hc (i + 1) (by omega); rw [show a + (i + 1) = a + 1 + i by omega] at h1; exact h1)
        refine ⟨by simp [hRec.1], fun x hx => ?_⟩
        simp only [List.mem_cons] at hx
        cases hx with
        | inl hEq => subst hEq; have h0 := hc 0 (by omega); simpa using h0
        | inr hMem => exact hRec.2 x hMem
  have hDecNone : sqlVarintDecode (sqlMemSlice mem0 (srcBase + 0) (srcLen - 0)) = none := by
    have hp := hSliceProps (srcBase + 0) (srcLen - 0) (fun i hi => by
      have h1 := hAllCont i (by omega); simpa [Nat.add_zero] using h1)
    exact hAuxNone _ 0 0 (by omega) hp.2
  have hSpecNil : sqlVarintBatchSpec mem0 srcBase 0 srcLen maxVals = [] := by
    cases maxVals with
    | zero => rfl
    | succ mv =>
        unfold sqlVarintBatchSpec
        by_cases h0 : 0 < srcLen
        · simp only [h0, ↓reduceIte, hDecNone]
        · simp only [h0, ↓reduceIte]
  have hMain := sqlVarintBatchX86_refines_spec mem0 srcBase srcLen dstBase maxVals
    hSrcAddr hDstAddr hDisj rf0 fl0 hRdi hRsi hRdx hRcx
  dsimp only at hMain
  rw [hSpecNil] at hMain
  rcases hMain with ⟨stFinal, hRun, hA, _, hCs, hFrame⟩
  refine ⟨stFinal, hRun, hA, hCs, ?_⟩
  funext a
  exact hFrame a (by simp; omega)

-- ============================================================================
-- PART 5: Concrete Behavioral Negative Controls (Proved Refutations!)
-- ============================================================================

/-- Helper: flip 1 byte at index `idx` in a byte lookup function `code`. -/
def mutateByteAt (code : Nat → Option UInt8) (idx : Nat) (newByte : UInt8) : Nat → Option UInt8 :=
  fun i => if i == idx then some newByte else code i

/-- Concrete initial register file helper with arbitrary non-zero System V callee-saved canaries. -/
def negWitnessRegs (rdi rsi rdx rcx r8 : UInt64) : SqlRegFile :=
  { rax := 0xDEADBEEF, rcx := rcx, rdx := rdx
  , rbx := 0x1111222233334444, rsp := 0x7FFFFFFFE000, rbp := 0x2222333344445555
  , rsi := rsi, rdi := rdi, r8 := r8, r9 := 0, r10 := 0, r11 := 0
  , r12 := 0x3333444455556666, r13 := 0x4444555566667777
  , r14 := 0x5555666677778888, r15 := 0x6666777788889999 }

def negInitFlags : SqlFlags := { zf := false, cf := false, sf := false, of := false }

private theorem cmpFlags64_b (a b : UInt64) :
    SqlCond.eval (cmpFlags64 a b) .b = decide (a.toNat < b.toNat) := rfl

private theorem cmpFlags64_ae (a b : UInt64) :
    SqlCond.eval (cmpFlags64 a b) .ae = decide (b.toNat ≤ a.toNat) := by
  unfold SqlCond.eval cmpFlags64; dsimp only
  by_cases h : a.toNat < b.toNat <;> simp [h] <;> omega

private theorem cmpFlags64_ne (a b : UInt64) :
    SqlCond.eval (cmpFlags64 a b) .ne = decide (a ≠ b) := by
  unfold SqlCond.eval; rw [cmpFlags64_zf]
  by_cases h : a = b <;> simp [h]

private theorem logicFlags64_e (v : UInt64) :
    SqlCond.eval (logicFlags64 v) .e = (v == 0) := rfl

private theorem logicFlags32_e (v : UInt32) :
    SqlCond.eval (logicFlags32 v) .e = (v == 0) := rfl

private theorem logicFlags32_ne (v : UInt32) :
    SqlCond.eval (logicFlags32 v) .ne = !(v == 0) := rfl

/-- **BEHAVIORAL NEGATIVE CONTROL 1 (`sql_btree_bsearch_x86` 1-byte mutation):**
Flipping 1 single byte at offset `40` (`0x4C` `cmovl` -> `0x4D` `cmovge`) produces a well-formed
x86-64 binary that STILL decodes cleanly and terminates on `ret`, YET on the concrete sorted
array `keys = [10, 20]` searching for `target = 20`:
- Exact SQLite B-tree spec `sqlBtreeLowerBoundSpec` requires returning `1` (found at index 1),
- Executing the mutated bytes via `execX86Sql` halts cleanly on `ret` and returns `-3` (`≠ 1`)! -/
theorem neg_btree_mutated_byte_violates_spec :
    let mutatedCode := mutateByteAt sqlBtreeCode 40 0x4D
    let mem0 := writeMemU64 (writeMemU64 (fun _ => 0xA5) 0x1000 (ofSigned64 10)) 0x1008 (ofSigned64 20)
    let keys : Nat → Int := fun i => if i == 0 then 10 else 20
    let st0 : X86SqlState :=
      { regs := negWitnessRegs (UInt64.ofNat 0x1000) (UInt64.ofNat 2) (ofSigned64 20) 0 0
      , flags := negInitFlags, mem := mem0, rip := 0 }
    ∃ stBad,
      execX86Sql 40 mutatedCode st0 = some stBad ∧
      toSigned64 stBad.regs.rax = -3 ∧
      sqlBtreeLowerBoundSpec keys 2 20 = 1 ∧
      toSigned64 stBad.regs.rax ≠ sqlBtreeLowerBoundSpec keys 2 20 := by
  dsimp only
  let mutatedCode := mutateByteAt sqlBtreeCode 40 0x4D
  let mem0 := writeMemU64 (writeMemU64 (fun _ => 0xA5) 0x1000 (ofSigned64 10)) 0x1008 (ofSigned64 20)
  let keys : Nat → Int := fun i => if i == 0 then 10 else 20
  let st0 : X86SqlState :=
    { regs := negWitnessRegs (UInt64.ofNat 0x1000) (UInt64.ofNat 2) (ofSigned64 20) 0 0
    , flags := negInitFlags, mem := mem0, rip := 0 }
  have md0  : decodeX86Sql mutatedCode 0  = some (.xor32RR .rax .rax, 2) := rfl
  have md2  : decodeX86Sql mutatedCode 2  = some (.mov64RR .rcx .rsi, 3) := rfl
  have md5  : decodeX86Sql mutatedCode 5  = some (.test64RR .rcx .rcx, 3) := rfl
  have md8  : decodeX86Sql mutatedCode 8  = some (.jccRel32 .e 68, 6) := rfl
  have md14 : decodeX86Sql mutatedCode 14 = some (.mov64RR .r8 .rcx, 3) := rfl
  have md17 : decodeX86Sql mutatedCode 17 = some (.sub64RR .r8 .rax, 3) := rfl
  have md20 : decodeX86Sql mutatedCode 20 = some (.shr64Imm8 .r8 1, 4) := rfl
  have md24 : decodeX86Sql mutatedCode 24 = some (.add64RR .r8 .rax, 3) := rfl
  have md27 : decodeX86Sql mutatedCode 27 = some (.load64Indexed8 .r9 .rdi .r8, 4) := rfl
  have md31 : decodeX86Sql mutatedCode 31 = some (.lea64Disp8 .r10 .r8 1, 4) := rfl
  have md35 : decodeX86Sql mutatedCode 35 = some (.cmp64RR .r9 .rdx, 3) := rfl
  have md38 : decodeX86Sql mutatedCode 38 = some (.cmov64RR .ge .rax .r10, 4) := rfl
  have md42 : decodeX86Sql mutatedCode 42 = some (.cmov64RR .ge .rcx .r8, 4) := rfl
  have md46 : decodeX86Sql mutatedCode 46 = some (.cmp64RR .rax .rcx, 3) := rfl
  have md49 : decodeX86Sql mutatedCode 49 = some (.jccRel32 .b (-41), 6) := rfl
  have md55 : decodeX86Sql mutatedCode 55 = some (.cmp64RR .rax .rsi, 3) := rfl
  have md58 : decodeX86Sql mutatedCode 58 = some (.jccRel32 .ae 18, 6) := rfl
  have md82 : decodeX86Sql mutatedCode 82 = some (.not64 .rax, 3) := rfl
  have mret85 : mutatedCode 85 = some 0xC3 := rfl
  have nr0  : mutatedCode 0  ≠ some 0xC3 := by decide
  have nr2  : mutatedCode 2  ≠ some 0xC3 := by decide
  have nr5  : mutatedCode 5  ≠ some 0xC3 := by decide
  have nr8  : mutatedCode 8  ≠ some 0xC3 := by decide
  have nr14 : mutatedCode 14 ≠ some 0xC3 := by decide
  have nr17 : mutatedCode 17 ≠ some 0xC3 := by decide
  have nr20 : mutatedCode 20 ≠ some 0xC3 := by decide
  have nr24 : mutatedCode 24 ≠ some 0xC3 := by decide
  have nr27 : mutatedCode 27 ≠ some 0xC3 := by decide
  have nr31 : mutatedCode 31 ≠ some 0xC3 := by decide
  have nr35 : mutatedCode 35 ≠ some 0xC3 := by decide
  have nr38 : mutatedCode 38 ≠ some 0xC3 := by decide
  have nr42 : mutatedCode 42 ≠ some 0xC3 := by decide
  have nr46 : mutatedCode 46 ≠ some 0xC3 := by decide
  have nr49 : mutatedCode 49 ≠ some 0xC3 := by decide
  have nr55 : mutatedCode 55 ≠ some 0xC3 := by decide
  have nr58 : mutatedCode 58 ≠ some 0xC3 := by decide
  have nr82 : mutatedCode 82 ≠ some 0xC3 := by decide
  have hOf20 : ofSigned64 20 = (20 : UInt64) := rfl
  have hMem8 : readMemU64 mem0 0x1008 = 20 := by
    rw [readMemU64_writeMemU64_same, hOf20]
  let b1 : UInt64 := 0x1111222233334444
  let sp : UInt64 := 0x7FFFFFFFE000
  let bp : UInt64 := 0x2222333344445555
  let r12v : UInt64 := 0x3333444455556666
  let r13v : UInt64 := 0x4444555566667777
  let r14v : UInt64 := 0x5555666677778888
  let r15v : UInt64 := 0x6666777788889999
  let f0  := logicFlags32 (0 : UInt32)
  let f5  := logicFlags64 (2 : UInt64)
  let f17 := cmpFlags64 (2 : UInt64) 0
  let f20 := logicFlags64 (1 : UInt64)
  let f24 := addFlags64 (1 : UInt64) 0
  let f35 := cmpFlags64 (20 : UInt64) 20
  let f46 := cmpFlags64 (2 : UInt64) 1
  let f55 := cmpFlags64 (2 : UInt64) 2
  have hSt0 : st0 = ⟨⟨0xDEADBEEF, 0, 20, b1, sp, bp, 2, 0x1000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, negInitFlags, mem0, 0⟩ := by
    unfold st0 negWitnessRegs; rw [hOf20]; rfl
  have s0  : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 0, 20, b1, sp, bp, 2, 0x1000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, negInitFlags, mem0, 0⟩ =
      some ⟨⟨0, 0, 20, b1, sp, bp, 2, 0x1000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f0, mem0, 2⟩ := by
    rw [step_xor32RR _ _ _ _ _ md0]; dsimp only [SqlRegFile.get, SqlRegFile.set]
    rw [show (0xDEADBEEF : UInt64).toUInt32 ^^^ (0xDEADBEEF : UInt64).toUInt32 = 0 from by decide]; rfl
  have s2  : stepX86Sql mutatedCode ⟨⟨0, 0, 20, b1, sp, bp, 2, 0x1000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f0, mem0, 2⟩ =
      some ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f0, mem0, 5⟩ := by
    rw [step_mov64RR _ _ _ _ _ md2]; rfl
  have s5  : stepX86Sql mutatedCode ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f0, mem0, 5⟩ =
      some ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f5, mem0, 8⟩ := by
    rw [step_test64RR _ _ _ _ _ md5]; dsimp only [SqlRegFile.get]
    rw [show (2 : UInt64) &&& 2 = 2 from by decide]
  have hE5 : SqlCond.eval f5 .e = false := by rw [logicFlags64_e]; rfl
  have s8  : stepX86Sql mutatedCode ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f5, mem0, 8⟩ =
      some ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f5, mem0, 14⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md8]; exact execSqlOp_jcc_false _ .e 68 6 hE5
  have s14 : stepX86Sql mutatedCode ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f5, mem0, 14⟩ =
      some ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 2, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f5, mem0, 17⟩ := by
    rw [step_mov64RR _ _ _ _ _ md14]; rfl
  have s17 : stepX86Sql mutatedCode ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 2, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f5, mem0, 17⟩ =
      some ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 2, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f17, mem0, 20⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md17]; dsimp only [execSqlOp, SqlRegFile.get, SqlRegFile.set]
    rw [show (2 : UInt64) - 0 = 2 from by decide]
  have s20 : stepX86Sql mutatedCode ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 2, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f17, mem0, 20⟩ =
      some ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 1, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f20, mem0, 24⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md20]; dsimp only [execSqlOp, SqlRegFile.get, SqlRegFile.set]
    rw [show (2 : UInt64) >>> UInt64.ofNat ((1 : UInt8).toNat % 64) = 1 from by decide]
  have s24 : stepX86Sql mutatedCode ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 1, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f20, mem0, 24⟩ =
      some ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 1, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f24, mem0, 27⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md24]; dsimp only [execSqlOp, SqlRegFile.get, SqlRegFile.set]
    rw [show (1 : UInt64) + 0 = 1 from by decide]
  have s27 : stepX86Sql mutatedCode ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 1, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f24, mem0, 27⟩ =
      some ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 1, 20, 0, 0, r12v, r13v, r14v, r15v⟩, f24, mem0, 31⟩ := by
    rw [step_load64Indexed8 _ _ _ _ _ _ md27]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [show (0x1000 + 1 * 8 : UInt64).toNat = 0x1008 from rfl, hMem8]
  have s31 : stepX86Sql mutatedCode ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 1, 20, 0, 0, r12v, r13v, r14v, r15v⟩, f24, mem0, 31⟩ =
      some ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f24, mem0, 35⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md31]; dsimp only [execSqlOp, SqlRegFile.get, SqlRegFile.set]
    rw [show (1 : UInt64) + imm64OfInt 1 = 2 from by decide]
  have s35 : stepX86Sql mutatedCode ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f24, mem0, 35⟩ =
      some ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f35, mem0, 38⟩ := by
    rw [step_cmp64RR _ _ _ _ _ md35]; rfl
  have hGe35 : SqlCond.eval f35 .ge = true := by
    unfold SqlCond.eval f35; rw [cmpFlags64_sge]; exact decide_eq_true (Int.le_refl _)
  have s38 : stepX86Sql mutatedCode ⟨⟨0, 2, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f35, mem0, 38⟩ =
      some ⟨⟨2, 2, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f35, mem0, 42⟩ := by
    rw [step_cmov64RR_true _ _ _ _ _ _ md38 hGe35]; rfl
  have s42 : stepX86Sql mutatedCode ⟨⟨2, 2, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f35, mem0, 42⟩ =
      some ⟨⟨2, 1, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f35, mem0, 46⟩ := by
    rw [step_cmov64RR_true _ _ _ _ _ _ md42 hGe35]; rfl
  have s46 : stepX86Sql mutatedCode ⟨⟨2, 1, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f35, mem0, 46⟩ =
      some ⟨⟨2, 1, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f46, mem0, 49⟩ := by
    rw [step_cmp64RR _ _ _ _ _ md46]; rfl
  have hB46 : SqlCond.eval f46 .b = false := by rw [cmpFlags64_b]; decide
  have s49 : stepX86Sql mutatedCode ⟨⟨2, 1, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f46, mem0, 49⟩ =
      some ⟨⟨2, 1, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f46, mem0, 55⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md49]; exact execSqlOp_jcc_false _ .b (-41) 6 hB46
  have s55 : stepX86Sql mutatedCode ⟨⟨2, 1, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f46, mem0, 55⟩ =
      some ⟨⟨2, 1, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f55, mem0, 58⟩ := by
    rw [step_cmp64RR _ _ _ _ _ md55]; rfl
  have hAe55 : SqlCond.eval f55 .ae = true := by rw [cmpFlags64_ae]; decide
  have s58 : stepX86Sql mutatedCode ⟨⟨2, 1, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f55, mem0, 58⟩ =
      some ⟨⟨2, 1, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f55, mem0, 82⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md58]; exact execSqlOp_jcc_true _ .ae 18 6 82 hAe55 rfl
  have s82 : stepX86Sql mutatedCode ⟨⟨2, 1, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f55, mem0, 82⟩ =
      some ⟨⟨~~~(2 : UInt64), 1, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f55, mem0, 85⟩ := by
    rw [step_not64 _ _ _ _ md82]; rfl
  have hExec : execX86Sql 40 mutatedCode st0 =
      some ⟨⟨~~~(2 : UInt64), 1, 20, b1, sp, bp, 2, 0x1000, 1, 20, 2, 0, r12v, r13v, r14v, r15v⟩, f55, mem0, 85⟩ := by
    rw [hSt0]
    exact
      (execX86Sql_step 39 _ _ _ nr0 s0).trans <|
      (execX86Sql_step 38 _ _ _ nr2 s2).trans <|
      (execX86Sql_step 37 _ _ _ nr5 s5).trans <|
      (execX86Sql_step 36 _ _ _ nr8 s8).trans <|
      (execX86Sql_step 35 _ _ _ nr14 s14).trans <|
      (execX86Sql_step 34 _ _ _ nr17 s17).trans <|
      (execX86Sql_step 33 _ _ _ nr20 s20).trans <|
      (execX86Sql_step 32 _ _ _ nr24 s24).trans <|
      (execX86Sql_step 31 _ _ _ nr27 s27).trans <|
      (execX86Sql_step 30 _ _ _ nr31 s31).trans <|
      (execX86Sql_step 29 _ _ _ nr35 s35).trans <|
      (execX86Sql_step 28 _ _ _ nr38 s38).trans <|
      (execX86Sql_step 27 _ _ _ nr42 s42).trans <|
      (execX86Sql_step 26 _ _ _ nr46 s46).trans <|
      (execX86Sql_step 25 _ _ _ nr49 s49).trans <|
      (execX86Sql_step 24 _ _ _ nr55 s55).trans <|
      (execX86Sql_step 23 _ _ _ nr58 s58).trans <|
      (execX86Sql_step 22 _ _ _ nr82 s82).trans <|
      execX86Sql_ret 22 mutatedCode _ mret85
  have hBadVal : toSigned64 (~~~(2 : UInt64)) = -3 :=
    toSigned64_not_ofNat 2 (by unfold sqlPow63; omega)
  have hSpecVal : sqlBtreeLowerBoundSpec keys 2 20 = 1 := by decide
  exact ⟨_, hExec, hBadVal, hSpecVal, by rw [hBadVal, hSpecVal]; decide⟩

/-- **BEHAVIORAL NEGATIVE CONTROL 2 (`sql_wal_checksum_x86` 1-byte mutation):**
Flipping 1 single byte at offset `109` (`0x04` -> `0x00`, making the tail load read `w0` twice
instead of `w1`) produces a well-formed x86-64 binary that STILL decodes cleanly and terminates
on `ret`, YET on the 1-pair witness `(w0 = 1, w1 = 2, s0 = 0, s1 = 0)`:
- Exact SQLite3 WAL spec `sqlWalChecksumSpec` requires `(1, 3)`,
- Executing the mutated bytes via `execX86Sql` halts cleanly on `ret` and writes `(1, 2)` (`2 ≠ 3`)! -/
theorem neg_wal_mutated_byte_violates_spec :
    let mutatedCode := mutateByteAt sqlWalCode 109 0x00
    let mem0 := writeMemU32 (writeMemU32 (fun _ => 0xA5) 0x2000 1) 0x2004 2
    let st0 : X86SqlState :=
      { regs := negWitnessRegs 0x2000 1 0 0 0x3000
      , flags := negInitFlags, mem := mem0, rip := 0 }
    ∃ stBad,
      execX86Sql 30 mutatedCode st0 = some stBad ∧
      readMemU32 stBad.mem 0x3004 = 2 ∧
      (sqlWalChecksumSpec mem0 0x2000 0 0 1).2 = 3 ∧
      readMemU32 stBad.mem 0x3004 ≠ (sqlWalChecksumSpec mem0 0x2000 0 0 1).2 := by
  dsimp only
  let mutatedCode := mutateByteAt sqlWalCode 109 0x00
  let mem0 := writeMemU32 (writeMemU32 (fun _ => 0xA5) 0x2000 1) 0x2004 2
  let st0 : X86SqlState :=
    { regs := negWitnessRegs 0x2000 1 0 0 0x3000
    , flags := negInitFlags, mem := mem0, rip := 0 }
  have md0   : decodeX86Sql mutatedCode 0   = some (.mov32RR .rdx .rdx, 2) := rfl
  have md2   : decodeX86Sql mutatedCode 2   = some (.mov32RR .rcx .rcx, 2) := rfl
  have md4   : decodeX86Sql mutatedCode 4   = some (.cmp64Imm8 .rsi 4, 4) := rfl
  have md8   : decodeX86Sql mutatedCode 8   = some (.jccRel32 .b 81, 6) := rfl
  have md95  : decodeX86Sql mutatedCode 95  = some (.test64RR .rsi .rsi, 3) := rfl
  have md98  : decodeX86Sql mutatedCode 98  = some (.jccRel32 .e 29, 6) := rfl
  have md104 : decodeX86Sql mutatedCode 104 = some (.add32MemDisp .rdx .rdi 0, 2) := rfl
  have md106 : decodeX86Sql mutatedCode 106 = some (.loadU32BaseDisp .r9 .rdi 0, 4) := rfl
  have md110 : decodeX86Sql mutatedCode 110 = some (.add32RR .r9 .rcx, 3) := rfl
  have md113 : decodeX86Sql mutatedCode 113 = some (.add32RR .rdx .rcx, 2) := rfl
  have md115 : decodeX86Sql mutatedCode 115 = some (.lea32BaseIdx .rcx .r9 .rdx, 4) := rfl
  have md119 : decodeX86Sql mutatedCode 119 = some (.add64Imm8 .rdi 8, 4) := rfl
  have md123 : decodeX86Sql mutatedCode 123 = some (.sub64Imm8 .rsi 1, 4) := rfl
  have md127 : decodeX86Sql mutatedCode 127 = some (.jccRel32 .ne (-29), 6) := rfl
  have md133 : decodeX86Sql mutatedCode 133 = some (.storeU32BaseDisp .r8 .rdx 0, 3) := rfl
  have md136 : decodeX86Sql mutatedCode 136 = some (.storeU32BaseDisp .r8 .rcx 4, 4) := rfl
  have md140 : decodeX86Sql mutatedCode 140 = some (.mov32RR .rax .rcx, 2) := rfl
  have md142 : decodeX86Sql mutatedCode 142 = some (.shl64Imm8 .rax 32, 4) := rfl
  have md146 : decodeX86Sql mutatedCode 146 = some (.or64RR .rax .rdx, 3) := rfl
  have mret149 : mutatedCode 149 = some 0xC3 := rfl
  have nr0   : mutatedCode 0   ≠ some 0xC3 := by decide
  have nr2   : mutatedCode 2   ≠ some 0xC3 := by decide
  have nr4   : mutatedCode 4   ≠ some 0xC3 := by decide
  have nr8   : mutatedCode 8   ≠ some 0xC3 := by decide
  have nr95  : mutatedCode 95  ≠ some 0xC3 := by decide
  have nr98  : mutatedCode 98  ≠ some 0xC3 := by decide
  have nr104 : mutatedCode 104 ≠ some 0xC3 := by decide
  have nr106 : mutatedCode 106 ≠ some 0xC3 := by decide
  have nr110 : mutatedCode 110 ≠ some 0xC3 := by decide
  have nr113 : mutatedCode 113 ≠ some 0xC3 := by decide
  have nr115 : mutatedCode 115 ≠ some 0xC3 := by decide
  have nr119 : mutatedCode 119 ≠ some 0xC3 := by decide
  have nr123 : mutatedCode 123 ≠ some 0xC3 := by decide
  have nr127 : mutatedCode 127 ≠ some 0xC3 := by decide
  have nr133 : mutatedCode 133 ≠ some 0xC3 := by decide
  have nr136 : mutatedCode 136 ≠ some 0xC3 := by decide
  have nr140 : mutatedCode 140 ≠ some 0xC3 := by decide
  have nr142 : mutatedCode 142 ≠ some 0xC3 := by decide
  have nr146 : mutatedCode 146 ≠ some 0xC3 := by decide
  have hW0 : readMemU32 mem0 0x2000 = 1 := by
    rw [readMemU32_writeMemU32_disjoint _ _ _ _ (Or.inl (by omega)), readMemU32_writeMemU32_same]
  have hW1 : readMemU32 mem0 0x2004 = 2 := readMemU32_writeMemU32_same _ _ _
  let b1 : UInt64 := 0x1111222233334444
  let sp : UInt64 := 0x7FFFFFFFE000
  let bp : UInt64 := 0x2222333344445555
  let r12v : UInt64 := 0x3333444455556666
  let r13v : UInt64 := 0x4444555566667777
  let r14v : UInt64 := 0x5555666677778888
  let r15v : UInt64 := 0x6666777788889999
  let f4   := cmpFlags64 (1 : UInt64) (imm64OfInt 4)
  let f95  := logicFlags64 (1 : UInt64)
  let f104 := addFlags32 (0 : UInt32) 1
  let f110 := addFlags32 (1 : UInt32) 0
  let f119 := addFlags64 (0x2000 : UInt64) (imm64OfInt 8)
  let f123 := cmpFlags64 (1 : UInt64) (imm64OfInt 1)
  let f142 := logicFlags64 ((2 : UInt64) <<< 32)
  let f146 := logicFlags64 (((2 : UInt64) <<< 32) ||| 1)
  let mem1 := writeMemU32 mem0 0x3000 1
  let mem2 := writeMemU32 mem1 0x3004 2
  have s0   : stepX86Sql mutatedCode st0 =
      some ⟨⟨0xDEADBEEF, 0, 0, b1, sp, bp, 1, 0x2000, 0x3000, 0, 0, 0, r12v, r13v, r14v, r15v⟩, negInitFlags, mem0, 2⟩ := by
    rw [step_mov32RR _ _ _ _ _ md0]; rfl
  have s2   : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 0, 0, b1, sp, bp, 1, 0x2000, 0x3000, 0, 0, 0, r12v, r13v, r14v, r15v⟩, negInitFlags, mem0, 2⟩ =
      some ⟨⟨0xDEADBEEF, 0, 0, b1, sp, bp, 1, 0x2000, 0x3000, 0, 0, 0, r12v, r13v, r14v, r15v⟩, negInitFlags, mem0, 4⟩ := by
    rw [step_mov32RR _ _ _ _ _ md2]; rfl
  have s4   : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 0, 0, b1, sp, bp, 1, 0x2000, 0x3000, 0, 0, 0, r12v, r13v, r14v, r15v⟩, negInitFlags, mem0, 4⟩ =
      some ⟨⟨0xDEADBEEF, 0, 0, b1, sp, bp, 1, 0x2000, 0x3000, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f4, mem0, 8⟩ := by
    rw [step_cmp64Imm8 _ _ _ _ _ md4]; rfl
  have hB4 : SqlCond.eval f4 .b = true := by rw [cmpFlags64_b]; decide
  have s8   : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 0, 0, b1, sp, bp, 1, 0x2000, 0x3000, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f4, mem0, 8⟩ =
      some ⟨⟨0xDEADBEEF, 0, 0, b1, sp, bp, 1, 0x2000, 0x3000, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f4, mem0, 95⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md8]; exact execSqlOp_jcc_true _ .b 81 6 95 hB4 rfl
  have s95  : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 0, 0, b1, sp, bp, 1, 0x2000, 0x3000, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f4, mem0, 95⟩ =
      some ⟨⟨0xDEADBEEF, 0, 0, b1, sp, bp, 1, 0x2000, 0x3000, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f95, mem0, 98⟩ := by
    rw [step_test64RR _ _ _ _ _ md95]; dsimp only [SqlRegFile.get]
    rw [show (1 : UInt64) &&& 1 = 1 from by decide]
  have hE95 : SqlCond.eval f95 .e = false := by rw [logicFlags64_e]; rfl
  have s98  : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 0, 0, b1, sp, bp, 1, 0x2000, 0x3000, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f95, mem0, 98⟩ =
      some ⟨⟨0xDEADBEEF, 0, 0, b1, sp, bp, 1, 0x2000, 0x3000, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f95, mem0, 104⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md98]; exact execSqlOp_jcc_false _ .e 29 6 hE95
  have s104 : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 0, 0, b1, sp, bp, 1, 0x2000, 0x3000, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f95, mem0, 104⟩ =
      some ⟨⟨0xDEADBEEF, 0, 1, b1, sp, bp, 1, 0x2000, 0x3000, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f104, mem0, 106⟩ := by
    rw [step_add32MemDisp _ _ _ _ _ _ md104]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [show (0x2000 + imm64OfInt 0).toNat = 0x2000 from rfl, hW0]; rfl
  have s106 : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 0, 1, b1, sp, bp, 1, 0x2000, 0x3000, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f104, mem0, 106⟩ =
      some ⟨⟨0xDEADBEEF, 0, 1, b1, sp, bp, 1, 0x2000, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f104, mem0, 110⟩ := by
    rw [step_loadU32BaseDisp _ _ _ _ _ _ md106]; dsimp only [SqlRegFile.get, SqlRegFile.set]; rw [show (0x2000 + imm64OfInt 0).toNat = 0x2000 from rfl, hW0]; rfl
  have s110 : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 0, 1, b1, sp, bp, 1, 0x2000, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f104, mem0, 110⟩ =
      some ⟨⟨0xDEADBEEF, 0, 1, b1, sp, bp, 1, 0x2000, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f110, mem0, 113⟩ := by
    rw [step_add32RR _ _ _ _ _ md110]; rfl
  have s113 : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 0, 1, b1, sp, bp, 1, 0x2000, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f110, mem0, 113⟩ =
      some ⟨⟨0xDEADBEEF, 0, 1, b1, sp, bp, 1, 0x2000, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f110, mem0, 115⟩ := by
    rw [step_add32RR _ _ _ _ _ md113]; rfl
  have s115 : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 0, 1, b1, sp, bp, 1, 0x2000, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f110, mem0, 115⟩ =
      some ⟨⟨0xDEADBEEF, 2, 1, b1, sp, bp, 1, 0x2000, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f110, mem0, 119⟩ := by
    rw [step_lea32BaseIdx _ _ _ _ _ _ md115]; rfl
  have s119 : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 2, 1, b1, sp, bp, 1, 0x2000, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f110, mem0, 119⟩ =
      some ⟨⟨0xDEADBEEF, 2, 1, b1, sp, bp, 1, 0x2008, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f119, mem0, 123⟩ := by
    rw [step_add64Imm8 _ _ _ _ _ md119]; rfl
  have s123 : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 2, 1, b1, sp, bp, 1, 0x2008, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f119, mem0, 123⟩ =
      some ⟨⟨0xDEADBEEF, 2, 1, b1, sp, bp, 0, 0x2008, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f123, mem0, 127⟩ := by
    rw [step_sub64Imm8 _ _ _ _ _ md123]; dsimp only [SqlRegFile.get, SqlRegFile.set]
    rw [show (1 : UInt64) - imm64OfInt 1 = 0 from by decide]
  have hNe123 : SqlCond.eval f123 .ne = false := by rw [cmpFlags64_ne]; decide
  have s127 : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 2, 1, b1, sp, bp, 0, 0x2008, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f123, mem0, 127⟩ =
      some ⟨⟨0xDEADBEEF, 2, 1, b1, sp, bp, 0, 0x2008, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f123, mem0, 133⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md127]; exact execSqlOp_jcc_false _ .ne (-29) 6 hNe123
  have s133 : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 2, 1, b1, sp, bp, 0, 0x2008, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f123, mem0, 133⟩ =
      some ⟨⟨0xDEADBEEF, 2, 1, b1, sp, bp, 0, 0x2008, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f123, mem1, 136⟩ := by
    rw [step_storeU32BaseDisp _ _ _ _ _ _ md133]; rfl
  have s136 : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 2, 1, b1, sp, bp, 0, 0x2008, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f123, mem1, 136⟩ =
      some ⟨⟨0xDEADBEEF, 2, 1, b1, sp, bp, 0, 0x2008, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f123, mem2, 140⟩ := by
    rw [step_storeU32BaseDisp _ _ _ _ _ _ md136]; rfl
  have s140 : stepX86Sql mutatedCode ⟨⟨0xDEADBEEF, 2, 1, b1, sp, bp, 0, 0x2008, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f123, mem2, 140⟩ =
      some ⟨⟨2, 2, 1, b1, sp, bp, 0, 0x2008, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f123, mem2, 142⟩ := by
    rw [step_mov32RR _ _ _ _ _ md140]; rfl
  have s142 : stepX86Sql mutatedCode ⟨⟨2, 2, 1, b1, sp, bp, 0, 0x2008, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f123, mem2, 142⟩ =
      some ⟨⟨(2 : UInt64) <<< 32, 2, 1, b1, sp, bp, 0, 0x2008, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f142, mem2, 146⟩ := by
    rw [step_shl64Imm8 _ _ _ _ _ md142]; rfl
  have s146 : stepX86Sql mutatedCode ⟨⟨(2 : UInt64) <<< 32, 2, 1, b1, sp, bp, 0, 0x2008, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f142, mem2, 146⟩ =
      some ⟨⟨((2 : UInt64) <<< 32) ||| 1, 2, 1, b1, sp, bp, 0, 0x2008, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f146, mem2, 149⟩ := by
    rw [step_or64RR _ _ _ _ _ md146]; rfl
  have hExec : execX86Sql 30 mutatedCode st0 =
      some ⟨⟨((2 : UInt64) <<< 32) ||| 1, 2, 1, b1, sp, bp, 0, 0x2008, 0x3000, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f146, mem2, 149⟩ :=
    (execX86Sql_step 29 _ _ _ nr0 s0).trans <|
    (execX86Sql_step 28 _ _ _ nr2 s2).trans <|
    (execX86Sql_step 27 _ _ _ nr4 s4).trans <|
    (execX86Sql_step 26 _ _ _ nr8 s8).trans <|
    (execX86Sql_step 25 _ _ _ nr95 s95).trans <|
    (execX86Sql_step 24 _ _ _ nr98 s98).trans <|
    (execX86Sql_step 23 _ _ _ nr104 s104).trans <|
    (execX86Sql_step 22 _ _ _ nr106 s106).trans <|
    (execX86Sql_step 21 _ _ _ nr110 s110).trans <|
    (execX86Sql_step 20 _ _ _ nr113 s113).trans <|
    (execX86Sql_step 19 _ _ _ nr115 s115).trans <|
    (execX86Sql_step 18 _ _ _ nr119 s119).trans <|
    (execX86Sql_step 17 _ _ _ nr123 s123).trans <|
    (execX86Sql_step 16 _ _ _ nr127 s127).trans <|
    (execX86Sql_step 15 _ _ _ nr133 s133).trans <|
    (execX86Sql_step 14 _ _ _ nr136 s136).trans <|
    (execX86Sql_step 13 _ _ _ nr140 s140).trans <|
    (execX86Sql_step 12 _ _ _ nr142 s142).trans <|
    (execX86Sql_step 11 _ _ _ nr146 s146).trans <|
    execX86Sql_ret 11 mutatedCode _ mret149
  have hOutBad : readMemU32 mem2 0x3004 = 2 := readMemU32_writeMemU32_same mem1 0x3004 2
  have hSpec : (sqlWalChecksumSpec mem0 0x2000 0 0 1).2 = 3 := by
    unfold sqlWalChecksumSpec sqlWalStepU32; rw [hW0, hW1]; rfl
  exact ⟨_, hExec, hOutBad, hSpec, by rw [hOutBad, hSpec]; decide⟩

/-- **BEHAVIORAL NEGATIVE CONTROL 3 (`sql_varint_batch_x86` 1-byte mutation):**
Flipping 1 single byte at offset `93` (`0x07` -> `0x08`, shifting left by 8 instead of 7 bits in
the multi-byte loop) produces a well-formed x86-64 binary that STILL decodes cleanly and terminates
on `ret`, YET on the canonical 2-byte SQLite3 varint `[0x81, 0x00]` (= `128`):
- Exact SQLite3 varint spec `sqlVarintBatchSpec` requires `[128]`,
- Executing the mutated bytes via `execX86Sql` writes `256` (`≠ 128`) into `dst[0]`! -/
theorem neg_varint_mutated_byte_violates_spec :
    let mutatedCode := mutateByteAt sqlVarintCode 93 0x08
    let mem0 : Nat → UInt8 := fun a => if a == 0x4000 then 0x81 else if a == 0x4001 then 0x00 else 0xA5
    let st0 : X86SqlState :=
      { regs := negWitnessRegs 0x4000 2 0x5000 1 0
      , flags := negInitFlags, mem := mem0, rip := 0 }
    ∃ stBad,
      execX86Sql 40 mutatedCode st0 = some stBad ∧
      readMemU64 stBad.mem 0x5000 = 256 ∧
      sqlVarintBatchSpec mem0 0x4000 0 2 1 = [128] ∧
      readMemU64 stBad.mem 0x5000 ≠ 128 := by
  dsimp only
  let mutatedCode := mutateByteAt sqlVarintCode 93 0x08
  let mem0 : Nat → UInt8 := fun a => if a == 0x4000 then 0x81 else if a == 0x4001 then 0x00 else 0xA5
  let st0 : X86SqlState :=
    { regs := negWitnessRegs 0x4000 2 0x5000 1 0
    , flags := negInitFlags, mem := mem0, rip := 0 }
  have md0   : decodeX86Sql mutatedCode 0   = some (.xor32RR .rax .rax, 2) := rfl
  have md2   : decodeX86Sql mutatedCode 2   = some (.xor32RR .r8 .r8, 3) := rfl
  have md5   : decodeX86Sql mutatedCode 5   = some (.cmp64RR .rax .rcx, 3) := rfl
  have md8   : decodeX86Sql mutatedCode 8   = some (.jccRel32 .ae 148, 6) := rfl
  have md14  : decodeX86Sql mutatedCode 14  = some (.cmp64RR .r8 .rsi, 3) := rfl
  have md17  : decodeX86Sql mutatedCode 17  = some (.jccRel32 .ae 139, 6) := rfl
  have md23  : decodeX86Sql mutatedCode 23  = some (.loadU8Indexed1 .r9 .rdi .r8, 5) := rfl
  have md28  : decodeX86Sql mutatedCode 28  = some (.test32Imm32 .r9 128, 7) := rfl
  have md35  : decodeX86Sql mutatedCode 35  = some (.jccRel32 .ne 17, 6) := rfl
  have md58  : decodeX86Sql mutatedCode 58  = some (.and32Imm8 .r9 127, 4) := rfl
  have md62  : decodeX86Sql mutatedCode 62  = some (.add64Imm8 .r8 1, 4) := rfl
  have md66  : decodeX86Sql mutatedCode 66  = some (.mov32Imm .r10 7, 6) := rfl
  have md72  : decodeX86Sql mutatedCode 72  = some (.cmp64RR .r8 .rsi, 3) := rfl
  have md75  : decodeX86Sql mutatedCode 75  = some (.jccRel32 .ae 81, 6) := rfl
  have md81  : decodeX86Sql mutatedCode 81  = some (.loadU8Indexed1 .r11 .rdi .r8, 5) := rfl
  have md86  : decodeX86Sql mutatedCode 86  = some (.add64Imm8 .r8 1, 4) := rfl
  have md90  : decodeX86Sql mutatedCode 90  = some (.shl64Imm8 .r9 8, 4) := rfl
  have md94  : decodeX86Sql mutatedCode 94  = some (.test32Imm32 .r11 128, 7) := rfl
  have md101 : decodeX86Sql mutatedCode 101 = some (.jccRel32 .e 39, 6) := rfl
  have md146 : decodeX86Sql mutatedCode 146 = some (.or64RR .r9 .r11, 3) := rfl
  have md149 : decodeX86Sql mutatedCode 149 = some (.store64Indexed8 .rdx .rax .r9, 4) := rfl
  have md153 : decodeX86Sql mutatedCode 153 = some (.add64Imm8 .rax 1, 4) := rfl
  have md157 : decodeX86Sql mutatedCode 157 = some (.jmpRel32 (-157), 5) := rfl
  have mret162 : mutatedCode 162 = some 0xC3 := rfl
  have nr0   : mutatedCode 0   ≠ some 0xC3 := by decide
  have nr2   : mutatedCode 2   ≠ some 0xC3 := by decide
  have nr5   : mutatedCode 5   ≠ some 0xC3 := by decide
  have nr8   : mutatedCode 8   ≠ some 0xC3 := by decide
  have nr14  : mutatedCode 14  ≠ some 0xC3 := by decide
  have nr17  : mutatedCode 17  ≠ some 0xC3 := by decide
  have nr23  : mutatedCode 23  ≠ some 0xC3 := by decide
  have nr28  : mutatedCode 28  ≠ some 0xC3 := by decide
  have nr35  : mutatedCode 35  ≠ some 0xC3 := by decide
  have nr58  : mutatedCode 58  ≠ some 0xC3 := by decide
  have nr62  : mutatedCode 62  ≠ some 0xC3 := by decide
  have nr66  : mutatedCode 66  ≠ some 0xC3 := by decide
  have nr72  : mutatedCode 72  ≠ some 0xC3 := by decide
  have nr75  : mutatedCode 75  ≠ some 0xC3 := by decide
  have nr81  : mutatedCode 81  ≠ some 0xC3 := by decide
  have nr86  : mutatedCode 86  ≠ some 0xC3 := by decide
  have nr90  : mutatedCode 90  ≠ some 0xC3 := by decide
  have nr94  : mutatedCode 94  ≠ some 0xC3 := by decide
  have nr101 : mutatedCode 101 ≠ some 0xC3 := by decide
  have nr146 : mutatedCode 146 ≠ some 0xC3 := by decide
  have nr149 : mutatedCode 149 ≠ some 0xC3 := by decide
  have nr153 : mutatedCode 153 ≠ some 0xC3 := by decide
  have nr157 : mutatedCode 157 ≠ some 0xC3 := by decide
  let b1 : UInt64 := 0x1111222233334444
  let sp : UInt64 := 0x7FFFFFFFE000
  let bp : UInt64 := 0x2222333344445555
  let r12v : UInt64 := 0x3333444455556666
  let r13v : UInt64 := 0x4444555566667777
  let r14v : UInt64 := 0x5555666677778888
  let r15v : UInt64 := 0x6666777788889999
  let f0   := logicFlags32 (0 : UInt32)
  let f5   := cmpFlags64 (0 : UInt64) 1
  let f14  := cmpFlags64 (0 : UInt64) 2
  let f28  := logicFlags32 (128 : UInt32)
  let f58  := logicFlags32 (1 : UInt32)
  let f62  := addFlags64 (0 : UInt64) (imm64OfInt 1)
  let f72  := cmpFlags64 (1 : UInt64) 2
  let f86  := addFlags64 (1 : UInt64) (imm64OfInt 1)
  let f90  := logicFlags64 (256 : UInt64)
  let f94  := logicFlags32 (0 : UInt32)
  let f146 := logicFlags64 (256 : UInt64)
  let f153 := addFlags64 (0 : UInt64) (imm64OfInt 1)
  let f5b  := cmpFlags64 (1 : UInt64) 1
  let mem1 := writeMemU64 mem0 0x5000 256
  have s0   : stepX86Sql mutatedCode st0 =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f0, mem0, 2⟩ := by
    rw [step_xor32RR _ _ _ _ _ md0]; dsimp only [st0, negWitnessRegs, SqlRegFile.get, SqlRegFile.set]
    rw [show (0xDEADBEEF : UInt64).toUInt32 ^^^ (0xDEADBEEF : UInt64).toUInt32 = 0 from by decide]; rfl
  have s2   : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f0, mem0, 2⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f0, mem0, 5⟩ := by
    rw [step_xor32RR _ _ _ _ _ md2]; dsimp only [SqlRegFile.get, SqlRegFile.set]
    rw [show (0 : UInt64).toUInt32 ^^^ (0 : UInt64).toUInt32 = 0 from by decide]; rfl
  have s5   : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f0, mem0, 5⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f5, mem0, 8⟩ := by
    rw [step_cmp64RR _ _ _ _ _ md5]; rfl
  have hAe5 : SqlCond.eval f5 .ae = false := by rw [cmpFlags64_ae]; decide
  have s8   : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f5, mem0, 8⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f5, mem0, 14⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md8]; exact execSqlOp_jcc_false _ .ae 148 6 hAe5
  have s14  : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f5, mem0, 14⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f14, mem0, 17⟩ := by
    rw [step_cmp64RR _ _ _ _ _ md14]; rfl
  have hAe14 : SqlCond.eval f14 .ae = false := by rw [cmpFlags64_ae]; decide
  have s17  : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f14, mem0, 17⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f14, mem0, 23⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md17]; exact execSqlOp_jcc_false _ .ae 139 6 hAe14
  have s23  : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0, 0, 0, r12v, r13v, r14v, r15v⟩, f14, mem0, 23⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0x81, 0, 0, r12v, r13v, r14v, r15v⟩, f14, mem0, 28⟩ := by
    rw [step_loadU8Indexed1 _ _ _ _ _ _ md23]; rfl
  have s28  : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0x81, 0, 0, r12v, r13v, r14v, r15v⟩, f14, mem0, 28⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0x81, 0, 0, r12v, r13v, r14v, r15v⟩, f28, mem0, 35⟩ := by
    rw [step_test32Imm32 _ _ _ _ _ md28]; dsimp only [SqlRegFile.get]
    rw [show (0x81 : UInt64).toUInt32 &&& (128 : UInt32) = 128 from by decide]
  have hNe28 : SqlCond.eval f28 .ne = true := by rw [logicFlags32_ne]; rfl
  have s35  : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0x81, 0, 0, r12v, r13v, r14v, r15v⟩, f28, mem0, 35⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0x81, 0, 0, r12v, r13v, r14v, r15v⟩, f28, mem0, 58⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md35]; exact execSqlOp_jcc_true _ .ne 17 6 58 hNe28 rfl
  have s58  : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 0x81, 0, 0, r12v, r13v, r14v, r15v⟩, f28, mem0, 58⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f58, mem0, 62⟩ := by
    rw [step_and32Imm8 _ _ _ _ _ md58]; dsimp only [SqlRegFile.get, SqlRegFile.set]
    rw [show (0x81 : UInt64).toUInt32 &&& imm32OfInt 127 = 1 from by decide]; rfl
  have s62  : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 0, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f58, mem0, 62⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 1, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f62, mem0, 66⟩ := by
    rw [step_add64Imm8 _ _ _ _ _ md62]; rfl
  have s66  : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 1, 1, 0, 0, r12v, r13v, r14v, r15v⟩, f62, mem0, 66⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 1, 1, 7, 0, r12v, r13v, r14v, r15v⟩, f62, mem0, 72⟩ := by
    rw [step_mov32Imm _ _ _ _ _ md66]; rfl
  have s72  : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 1, 1, 7, 0, r12v, r13v, r14v, r15v⟩, f62, mem0, 72⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 1, 1, 7, 0, r12v, r13v, r14v, r15v⟩, f72, mem0, 75⟩ := by
    rw [step_cmp64RR _ _ _ _ _ md72]; rfl
  have hAe72 : SqlCond.eval f72 .ae = false := by rw [cmpFlags64_ae]; decide
  have s75  : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 1, 1, 7, 0, r12v, r13v, r14v, r15v⟩, f72, mem0, 75⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 1, 1, 7, 0, r12v, r13v, r14v, r15v⟩, f72, mem0, 81⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md75]; exact execSqlOp_jcc_false _ .ae 81 6 hAe72
  have s81  : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 1, 1, 7, 0, r12v, r13v, r14v, r15v⟩, f72, mem0, 81⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 1, 1, 7, 0, r12v, r13v, r14v, r15v⟩, f72, mem0, 86⟩ := by
    rw [step_loadU8Indexed1 _ _ _ _ _ _ md81]; rfl
  have s86  : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 1, 1, 7, 0, r12v, r13v, r14v, r15v⟩, f72, mem0, 86⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 1, 7, 0, r12v, r13v, r14v, r15v⟩, f86, mem0, 90⟩ := by
    rw [step_add64Imm8 _ _ _ _ _ md86]; rfl
  have s90  : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 1, 7, 0, r12v, r13v, r14v, r15v⟩, f86, mem0, 90⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f90, mem0, 94⟩ := by
    rw [step_shl64Imm8 _ _ _ _ _ md90]; rfl
  have s94  : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f90, mem0, 94⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f94, mem0, 101⟩ := by
    rw [step_test32Imm32 _ _ _ _ _ md94]; dsimp only [SqlRegFile.get]
    rw [show (0 : UInt64).toUInt32 &&& (128 : UInt32) = 0 from by decide]
  have hE94 : SqlCond.eval f94 .e = true := by rw [logicFlags32_e]; rfl
  have s101 : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f94, mem0, 101⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f94, mem0, 146⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md101]; exact execSqlOp_jcc_true _ .e 39 6 146 hE94 rfl
  have s146 : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f94, mem0, 146⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f146, mem0, 149⟩ := by
    rw [step_or64RR _ _ _ _ _ md146]; dsimp only [SqlRegFile.get, SqlRegFile.set]
    rw [show (256 : UInt64) ||| 0 = 256 from by decide]
  have s149 : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f146, mem0, 149⟩ =
      some ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f146, mem1, 153⟩ := by
    rw [step_store64Indexed8 _ _ _ _ _ _ md149]; rfl
  have s153 : stepX86Sql mutatedCode ⟨⟨0, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f146, mem1, 153⟩ =
      some ⟨⟨1, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f153, mem1, 157⟩ := by
    rw [step_add64Imm8 _ _ _ _ _ md153]; rfl
  have s157 : stepX86Sql mutatedCode ⟨⟨1, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f153, mem1, 157⟩ =
      some ⟨⟨1, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f153, mem1, 5⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md157]; exact execSqlOp_jmp _ (-157) 5 5 (by decide)
  have s5b  : stepX86Sql mutatedCode ⟨⟨1, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f153, mem1, 5⟩ =
      some ⟨⟨1, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f5b, mem1, 8⟩ := by
    rw [step_cmp64RR _ _ _ _ _ md5]; rfl
  have hAe5b : SqlCond.eval f5b .ae = true := by rw [cmpFlags64_ae]; decide
  have s8b  : stepX86Sql mutatedCode ⟨⟨1, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f5b, mem1, 8⟩ =
      some ⟨⟨1, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f5b, mem1, 162⟩ := by
    rw [stepX86Sql_of_decode _ _ _ _ md8]; exact execSqlOp_jcc_true _ .ae 148 6 162 hAe5b rfl
  have hExec : execX86Sql 40 mutatedCode st0 =
      some ⟨⟨1, 1, 0x5000, b1, sp, bp, 2, 0x4000, 2, 256, 7, 0, r12v, r13v, r14v, r15v⟩, f5b, mem1, 162⟩ :=
    (execX86Sql_step 39 _ _ _ nr0 s0).trans <|
    (execX86Sql_step 38 _ _ _ nr2 s2).trans <|
    (execX86Sql_step 37 _ _ _ nr5 s5).trans <|
    (execX86Sql_step 36 _ _ _ nr8 s8).trans <|
    (execX86Sql_step 35 _ _ _ nr14 s14).trans <|
    (execX86Sql_step 34 _ _ _ nr17 s17).trans <|
    (execX86Sql_step 33 _ _ _ nr23 s23).trans <|
    (execX86Sql_step 32 _ _ _ nr28 s28).trans <|
    (execX86Sql_step 31 _ _ _ nr35 s35).trans <|
    (execX86Sql_step 30 _ _ _ nr58 s58).trans <|
    (execX86Sql_step 29 _ _ _ nr62 s62).trans <|
    (execX86Sql_step 28 _ _ _ nr66 s66).trans <|
    (execX86Sql_step 27 _ _ _ nr72 s72).trans <|
    (execX86Sql_step 26 _ _ _ nr75 s75).trans <|
    (execX86Sql_step 25 _ _ _ nr81 s81).trans <|
    (execX86Sql_step 24 _ _ _ nr86 s86).trans <|
    (execX86Sql_step 23 _ _ _ nr90 s90).trans <|
    (execX86Sql_step 22 _ _ _ nr94 s94).trans <|
    (execX86Sql_step 21 _ _ _ nr101 s101).trans <|
    (execX86Sql_step 20 _ _ _ nr146 s146).trans <|
    (execX86Sql_step 19 _ _ _ nr149 s149).trans <|
    (execX86Sql_step 18 _ _ _ nr153 s153).trans <|
    (execX86Sql_step 17 _ _ _ nr157 s157).trans <|
    (execX86Sql_step 16 _ _ _ nr5 s5b).trans <|
    (execX86Sql_step 15 _ _ _ nr8 s8b).trans <|
    execX86Sql_ret 15 mutatedCode _ mret162
  have hOutBad : readMemU64 mem1 0x5000 = 256 := readMemU64_writeMemU64_same mem0 0x5000 256
  have hSpec : sqlVarintBatchSpec mem0 0x4000 0 2 1 = [128] := by decide
  exact ⟨_, hExec, hOutBad, hSpec, by rw [hOutBad]; decide⟩

-- ============================================================================
-- PART 6: Explicit Arbitrary `stackMem0` Corollaries (Invariant #17)
-- ============================================================================

/-- Explicit Invariant #17 corollary: overlaying ANY arbitrary `stackMem0 : Nat → UInt8`
(including `0xA5A5A5A5DEADBEEF`-poisoned stack frames!) on `[stackLo, stackHi)` disjoint from the
kernel's declared write footprint is preserved byte-for-byte by ALL three compiled x86-64 kernels. -/
theorem sqlWalChecksumX86_preserves_arbitrary_stackMem0
    (mem0 stackMem0 : Nat → UInt8) (dataBase outBase pairs stackLo stackHi : Nat)
    (s0_in s1_in : UInt32)
    (hDataAddr : dataBase + pairs * 8 < sqlPow64)
    (hOutAddr : outBase + 8 < sqlPow64)
    (hStackDisjOut : stackHi ≤ outBase ∨ outBase + 8 ≤ stackLo)
    (hMemStack : ∀ a, stackLo ≤ a → a < stackHi → mem0 a = stackMem0 a)
    (rf0 : SqlRegFile) (fl0 : SqlFlags)
    (hRdi : rf0.rdi = UInt64.ofNat dataBase)
    (hRsi : rf0.rsi = UInt64.ofNat pairs)
    (hRdx : rf0.rdx.toUInt32 = s0_in)
    (hRcx : rf0.rcx.toUInt32 = s1_in)
    (hR8  : rf0.r8  = UInt64.ofNat outBase) :
    ∃ stFinal,
      execX86Sql (8 * pairs + 12) (fun i => sqlWalChecksumX86Bytes[i]?)
        { regs := rf0, flags := fl0, mem := mem0, rip := 0 } = some stFinal ∧
      (∀ a, stackLo ≤ a → a < stackHi → stFinal.mem a = stackMem0 a) ∧
      sysvCalleeSavedEq stFinal.regs rf0 := by
  have h := sqlWalChecksumX86_refines_spec mem0 dataBase outBase pairs s0_in s1_in
    hDataAddr hOutAddr rf0 fl0 hRdi hRsi hRdx hRcx hR8
  rcases h with ⟨stFinal, hRun, _, _, _, hCs, hFrame⟩
  refine ⟨stFinal, hRun, ?_, hCs⟩
  intro a hLo hHi
  rw [hFrame a (by omega), hMemStack a hLo hHi]

end NobleSqliteBehavioralRefineProof
