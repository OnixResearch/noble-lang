/-
  NobleFullParserUniversal.lean
  =============================
  Universal All-Input Refinement Proofs for the Shipped Full HTTP/1.1 (`3,682 B`)
  and DNS (`1,180 B`) Native x86-64 Parsers (`NobleFullParserExecution.Universal`).

  Discharges BOTH:
    - `NobleFullParserExecution.Universal .dns`  (`dns_universal`)
    - `NobleFullParserExecution.Universal .http` (`http_universal`)

  over ALL `op : BitVec 64`, ALL `input : List UInt8` with `input.length ≤ 4097`,
  and ALL arbitrary initial stack memories `stack : Mem` — proving exact execution
  of the shipped native x86-64 machine bytes (`dnsShippedBytes`, `http1ShippedBytes`),
  clean termination (`s.halted = true`), full System V ABI restoration & stack bound
  (`returned s (entry op input) p.stack = true`), exact `RAX` return code matching
  `dnsWireParseSpec` / `http1ReqParseSpec`, and all four 64-bit `%ctx` output words
  matching `expectedWords (dnsWireParseOutputs ...)` / `expectedWords (http1ReqParseOutputs ...)`
  (including untouched `0xAA` canary preservation on wrong-op / out-of-range-length refusals).

  Honest Scope Note:
  `NobleFullParserExecution.Universal` fixes the caller ABI harness (`entry op input`) to
  concrete addresses (`rdi = 0x10000`, `rsi = 0x20000`, `rsp0 = 0x80008`, `retAddr = 0x90000`),
  fixed initial register values (`rax0..r15_0`) and flags (`false`), and `0xAA` canary fill for
  memory outside `input`. Universal quantification is over `(op, input, stack)` under this fixed
  ABI harness rather than arbitrary symbolic pointer/register initializations.

  Verification Discipline:
  - Pure Lean 4.35 (`0 sorryAx`, `0 native_decide`, `0 bv_decide`).
  - Exported axioms strictly ⊆ `["propext", "Classical.choice", "Quot.sound"]`.
  - Triple-kernel verified under `nanoda_bin` (strict 8 MiB stack),
    `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`.
  - Zero duplicate core type names (`lean-core-uniqueness`: 0 violations).
-/

import NobleFullParserExecution

namespace NobleFullParserUniversal

open NobleFullParserExecution
open NobleFullParserRefinement
open NobleParseFastByteProof
open NobleMemSem (Mem MemRange inAnyRangeSpanB inRangeSpanB)
open X86_64MemSem (MemAbiInitState)
open X86_64RegAllocSem (Gpr RegFile X86Flags CondCode AluOp ShiftOp X86Inst
  updateReg readMem64Le writeMem64Le readMem64Le_writeMem64Le_eq
  writeMem64Le_outside readMem64Le_writeMem64Le_disjoint readMem64Le_congr
  rangesDisjoint evalAluOp evalShiftOp evalCond flagsOfSub flagsOfTest
  leBytesToU32 applyRel32)
open X86_64RegAllocLinkedSem (LinkedX86Inst SubWidth RALinkedState mkInitialRAState
  decodeLinkedPrefix decodeLinkedAt stepRANonCall decodeSibIdx mkUnifiedMem)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-! ============================================================================
    SECTION 1: Multi-Step Path Relation & Decoded Body-Instruction Machine
    ============================================================================ -/

/-- Non-halting multi-step execution path under `NobleFullParserExecution.step`. -/
inductive UnivParserPath (p : Parser) (rr : List MemRange) : Nat → RALinkedState → RALinkedState → Prop where
  | refl {s : RALinkedState} : UnivParserPath p rr 0 s s
  | cons {s t u : RALinkedState} {n : Nat} :
      s.halted = false → step p rr s = some t → UnivParserPath p rr n t u →
      UnivParserPath p rr (n + 1) s u

theorem univPath_trans {p : Parser} {rr : List MemRange} {m n : Nat} {s0 s1 s2 : RALinkedState}
    (h1 : UnivParserPath p rr m s0 s1) (h2 : UnivParserPath p rr n s1 s2) :
    UnivParserPath p rr (m + n) s0 s2 := by
  induction h1 with
  | refl =>
    simp only [Nat.zero_add]
    exact h2
  | cons hl hs _ ih =>
    rw [Nat.succ_add]
    exact .cons hl hs (ih h2)

theorem univPath_to_exec {p : Parser} {rr : List MemRange} {n : Nat} {s0 s1 : RALinkedState}
    (hp : UnivParserPath p rr n s0 s1) (hh : s1.halted = true) :
    Exec p rr n s0 s1 := by
  induction hp with
  | refl => exact .ret hh
  | cons hl hs _ ih => exact .cons hl hs (ih hh)

theorem univPath_append_exec {p : Parser} {rr : List MemRange} {m n : Nat} {s0 s1 s2 : RALinkedState}
    (hp : UnivParserPath p rr m s0 s1) (he : Exec p rr n s1 s2) :
    Exec p rr (m + n) s0 s2 := by
  induction hp with
  | refl => simp only [Nat.zero_add]; exact he
  | cons hl hs _ ih => rw [Nat.succ_add]; exact .cons hl hs (ih he)

/-- Unified decoded body instruction covering all non-prologue/non-epilogue instructions
of `dnsShippedBytes` (`1,180 B`) and `http1ShippedBytes` (`3,682 B`). -/
inductive UnivParserInst where
  | movRR         (dst src : Gpr) (len : Nat)
  | movImm        (dst : Gpr) (imm : BitVec 64) (len : Nat)
  | xorZero       (dst : Gpr) (len : Nat)
  | aluRR         (op : AluOp) (dst src : Gpr) (len : Nat)
  | aluRI         (op : AluOp) (dst : Gpr) (imm : BitVec 64) (len : Nat)
  | shiftImm      (op : ShiftOp) (dst : Gpr) (sh : Nat) (len : Nat)
  | incReg        (dst : Gpr) (len : Nat)
  | cmpRR         (lhs rhs : Gpr) (len : Nat)
  | cmpRI         (lhs : Gpr) (imm : BitVec 64) (len : Nat)
  | testSelf      (r : Gpr) (len : Nat)
  | setccAl       (cc : CondCode) (len : Nat)
  | movzxAl       (dst : Gpr) (len : Nat)
  | loadSpill     (dst : Gpr) (disp : Nat) (len : Nat)
  | storeSpill    (disp : Nat) (src : Gpr) (len : Nat)
  | cmpStack      (disp : Nat) (imm : BitVec 64) (len : Nat)
  | loadU8Idx     (dst base idx : Gpr) (len : Nat)
  | loadU8RdiDisp (dst : Gpr) (disp : Nat) (len : Nat)
  | storeCtx      (disp : Nat) (len : Nat)
  | jmp           (target : Nat) (len : Nat)
  | jcc           (cc : CondCode) (target : Nat) (len : Nat)
  deriving DecidableEq, Repr

def UnivParserInst.byteLen : UnivParserInst → Nat
  | .movRR _ _ l | .movImm _ _ l | .xorZero _ l | .aluRR _ _ _ l | .aluRI _ _ _ l
  | .shiftImm _ _ _ l | .incReg _ l | .cmpRR _ _ l | .cmpRI _ _ l | .testSelf _ l
  | .setccAl _ l | .movzxAl _ l | .loadSpill _ _ l | .storeSpill _ _ l
  | .cmpStack _ _ l | .loadU8Idx _ _ _ l | .loadU8RdiDisp _ _ l | .storeCtx _ l
  | .jmp _ l | .jcc _ _ l => l

private def isBodyDst (r : Gpr) : Bool :=
  r != .rsp && r != .rbp

private def validLocalDisp (localsSize d : Nat) : Bool :=
  decide (8 ≤ d) && decide (d ≤ localsSize) && decide (d % 8 = 0)

/-- Decode the 7 parser extension patterns (shallow 3-byte dispatch, zero splitter blowup). -/
def decodeUnivExt (localsSize : Nat) (cs : List UInt8) : Option UnivParserInst :=
  match cs with
  | b0 :: b1 :: b2 :: tail =>
    if b0 == 0x48 && b1 == 0x83 && b2 == 0x7d then
      match tail with
      | d :: v :: _ =>
        let rawDisp := sx8 d
        let posDisp := (0#64 - rawDisp).toNat
        if validLocalDisp localsSize posDisp && (0#64 - BitVec.ofNat 64 posDisp == rawDisp) then
          some (.cmpStack posDisp (sx8 v) 5)
        else none
      | _ => none
    else if b0 == 0x48 && b1 == 0x83 && b2 == 0xbd then
      match tail with
      | a :: b :: c :: d :: v :: _ =>
        let rawDisp := (leBytesToU32 a b c d).signExtend 64
        let posDisp := (0#64 - rawDisp).toNat
        if validLocalDisp localsSize posDisp && (0#64 - BitVec.ofNat 64 posDisp == rawDisp) then
          some (.cmpStack posDisp (sx8 v) 8)
        else none
      | _ => none
    else if b0 == 0x48 && b1 == 0x81 && b2 == 0xbd then
      match tail with
      | a :: b :: c :: d :: i :: j :: k :: l :: _ =>
        let rawDisp := (leBytesToU32 a b c d).signExtend 64
        let posDisp := (0#64 - rawDisp).toNat
        if validLocalDisp localsSize posDisp && (0#64 - BitVec.ofNat 64 posDisp == rawDisp) then
          some (.cmpStack posDisp ((leBytesToU32 i j k l).signExtend 64) 11)
        else none
      | _ => none
    else if b0 == 0x0f && b1 == 0xb6 then
      match tail with
      | sib :: rest =>
        if sib >>> 6 == 0 then
          match decodeSibIdx false false false (b2 :: sib :: rest) with
          | some (dst, base, idx, len) =>
            if isBodyDst dst then some (.loadU8Idx dst base idx (2 + len)) else none
          | none => none
        else none
      | _ => none
    else if b0 == 0x44 && b1 == 0x0f && b2 == 0xb6 then
      match tail with
      | modrm :: d :: _ =>
        if modrm &&& 0xc7 == 0x47 then
          match Gpr.ofExtLow3 true ((modrm >>> 3) &&& 7) with
          | some dst =>
            if isBodyDst dst && decide (d.toNat < 128) && (BitVec.ofNat 64 d.toNat == sx8 d) then
              some (.loadU8RdiDisp dst d.toNat 5)
            else none
          | none => none
        else none
      | _ => none
    else if b0 == 0x48 && b1 == 0x89 && b2 == 0x07 then
      some (.storeCtx 0 3)
    else if b0 == 0x48 && b1 == 0x89 && b2 == 0x47 then
      match tail with
      | d :: _ =>
        if (d == 8 || d == 16 || d == 24) && (BitVec.ofNat 64 d.toNat == sx8 d) then
          some (.storeCtx d.toNat 4)
        else none
      | _ => none
    else none
  | _ => none

/-- Decode a single body instruction at `pc` from byte suffix `cs`, returning `some ui`
only when `ui` is strictly equivalent to `NobleFullParserExecution.step` on any state
matching `UnivParserStateMatches`. -/
def decodeUnivAt (localsSize pc : Nat) (cs : List UInt8) : Option UnivParserInst :=
  match decodeLinkedPrefix cs with
  | some (inst, len) =>
    match inst with
    | .loadMemSub .u8 dst base idx =>
      if isBodyDst dst then some (.loadU8Idx dst base idx len) else none
    | .loadSpillNeg128 dst =>
      if isBodyDst dst && validLocalDisp localsSize 128 then some (.loadSpill dst 128 len) else none
    | .storeSpillNeg128 src =>
      if validLocalDisp localsSize 128 then some (.storeSpill 128 src len) else none
    | .loadSpill32 dst disp32 =>
      if isBodyDst dst && validLocalDisp localsSize disp32 then some (.loadSpill dst disp32 len) else none
    | .storeSpill32 disp32 src =>
      if validLocalDisp localsSize disp32 then some (.storeSpill disp32 src len) else none
    | .base b =>
      match b with
      | .movRR dst src => if isBodyDst dst then some (.movRR dst src len) else none
      | .movImm64 dst imm => if isBodyDst dst then some (.movImm dst imm len) else none
      | .movImm32Z dst imm => if isBodyDst dst then some (.movImm dst (BitVec.zeroExtend 64 imm) len) else none
      | .movImm32S dst imm => if isBodyDst dst then some (.movImm dst (BitVec.signExtend 64 imm) len) else none
      | .xorSelf32 dst => if isBodyDst dst then some (.xorZero dst len) else none
      | .aluRR op dst src => if isBodyDst dst then some (.aluRR op dst src len) else none
      | .aluRI8 op dst imm8 =>
        if isBodyDst dst then some (.aluRI op dst (BitVec.signExtend 64 imm8) len) else none
      | .aluRI32 op dst imm32 =>
        if isBodyDst dst then some (.aluRI op dst (BitVec.signExtend 64 imm32) len) else none
      | .shiftImm8 op dst sh => if isBodyDst dst then some (.shiftImm op dst sh.toNat len) else none
      | .incReg dst => if isBodyDst dst then some (.incReg dst len) else none
      | .cmpRR lhs rhs => some (.cmpRR lhs rhs len)
      | .cmpRI8 lhs imm8 => some (.cmpRI lhs (BitVec.signExtend 64 imm8) len)
      | .cmpRI32 lhs imm32 => some (.cmpRI lhs (BitVec.signExtend 64 imm32) len)
      | .testSelf r => some (.testSelf r len)
      | .setccAl cc => some (.setccAl cc len)
      | .movzxAl dst => if isBodyDst dst then some (.movzxAl dst len) else none
      | .loadSpill dst disp8 =>
        if isBodyDst dst && validLocalDisp localsSize disp8.toNat then
          some (.loadSpill dst disp8.toNat len)
        else none
      | .storeSpill disp8 src =>
        if validLocalDisp localsSize disp8.toNat then some (.storeSpill disp8.toNat src len) else none
      | .jmpRel32 rel32 =>
        match applyRel32 (pc + len) rel32 with
        | some tgt => some (.jmp tgt len)
        | none => none
      | .jccRel32 cc rel32 =>
        match applyRel32 (pc + len) rel32 with
        | some tgt => some (.jcc cc tgt len)
        | none => none
      | _ => none
    | _ => none
  | none => decodeUnivExt localsSize cs

/-! ### Flat 16-Register Frame Abstraction (`UnivParserFrame`) -/

/-- Flat 16-register file so register updates reduce without nested `if`-chains. -/
structure UnivParserRegs where
  rax : BitVec 64
  rcx : BitVec 64
  rdx : BitVec 64
  rbx : BitVec 64
  rsp : BitVec 64
  rbp : BitVec 64
  rsi : BitVec 64
  rdi : BitVec 64
  r8  : BitVec 64
  r9  : BitVec 64
  r10 : BitVec 64
  r11 : BitVec 64
  r12 : BitVec 64
  r13 : BitVec 64
  r14 : BitVec 64
  r15 : BitVec 64
  deriving DecidableEq, Repr

def UnivParserRegs.get (rs : UnivParserRegs) : Gpr → BitVec 64
  | .rax => rs.rax | .rcx => rs.rcx | .rdx => rs.rdx | .rbx => rs.rbx
  | .rsp => rs.rsp | .rbp => rs.rbp | .rsi => rs.rsi | .rdi => rs.rdi
  | .r8  => rs.r8  | .r9  => rs.r9  | .r10 => rs.r10 | .r11 => rs.r11
  | .r12 => rs.r12 | .r13 => rs.r13 | .r14 => rs.r14 | .r15 => rs.r15

def UnivParserRegs.set (rs : UnivParserRegs) (r : Gpr) (v : BitVec 64) : UnivParserRegs :=
  match r with
  | .rax => { rs with rax := v } | .rcx => { rs with rcx := v }
  | .rdx => { rs with rdx := v } | .rbx => { rs with rbx := v }
  | .rsp => { rs with rsp := v } | .rbp => { rs with rbp := v }
  | .rsi => { rs with rsi := v } | .rdi => { rs with rdi := v }
  | .r8  => { rs with r8  := v } | .r9  => { rs with r9  := v }
  | .r10 => { rs with r10 := v } | .r11 => { rs with r11 := v }
  | .r12 => { rs with r12 := v } | .r13 => { rs with r13 := v }
  | .r14 => { rs with r14 := v } | .r15 => { rs with r15 := v }

private theorem univRegs_get_set (rs : UnivParserRegs) (r r' : Gpr) (v : BitVec 64) :
    (rs.set r v).get r' = updateReg rs.get r v r' := by
  cases r <;> cases r' <;> rfl

/-- Abstract machine frame inside the body of a parser (between prologue and epilogue). -/
structure UnivParserFrame where
  pc    : Nat
  regs  : UnivParserRegs
  flags : X86Flags
  slots : Nat → BitVec 64
  ctx0  : BitVec 64
  ctx1  : BitVec 64
  ctx2  : BitVec 64
  ctx3  : BitVec 64

def setUnivSlot (slots : Nat → BitVec 64) (d : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun k => if k == d then v else slots k

/-- Abstract single-instruction body step. -/
def fastStep (localsSize : Nat) (rd : Nat → UInt8) (len : Nat)
    (ui : UnivParserInst) (fs : UnivParserFrame) : Option UnivParserFrame :=
  let nextPc := fs.pc + ui.byteLen
  match ui with
  | .movRR dst src _ =>
    if isBodyDst dst then some { fs with pc := nextPc, regs := fs.regs.set dst (fs.regs.get src) }
    else none
  | .movImm dst imm _ =>
    if isBodyDst dst then some { fs with pc := nextPc, regs := fs.regs.set dst imm }
    else none
  | .xorZero dst _ =>
    if isBodyDst dst then
      some { fs with pc := nextPc, regs := fs.regs.set dst 0#64, flags := flagsOfTest 0#64 }
    else none
  | .aluRR op dst src _ =>
    if isBodyDst dst then
      some { fs with pc := nextPc, regs := fs.regs.set dst (evalAluOp op (fs.regs.get dst) (fs.regs.get src)) }
    else none
  | .aluRI op dst imm _ =>
    if isBodyDst dst then
      some { fs with pc := nextPc, regs := fs.regs.set dst (evalAluOp op (fs.regs.get dst) imm) }
    else none
  | .shiftImm op dst sh _ =>
    if isBodyDst dst then
      some { fs with pc := nextPc, regs := fs.regs.set dst (evalShiftOp op (fs.regs.get dst) sh) }
    else none
  | .incReg dst _ =>
    if isBodyDst dst then
      some { fs with pc := nextPc, regs := fs.regs.set dst (fs.regs.get dst + 1#64) }
    else none
  | .cmpRR lhs rhs _ =>
    some { fs with pc := nextPc, flags := flagsOfSub (fs.regs.get lhs) (fs.regs.get rhs) }
  | .cmpRI lhs imm _ =>
    some { fs with pc := nextPc, flags := flagsOfSub (fs.regs.get lhs) imm }
  | .testSelf r _ =>
    some { fs with pc := nextPc, flags := flagsOfTest (fs.regs.get r) }
  | .setccAl cc _ =>
    let bit : BitVec 64 := if evalCond cc fs.flags then 1#64 else 0#64
    let cleared := fs.regs.rax &&& (~~~0xff#64)
    some { fs with pc := nextPc, regs := { fs.regs with rax := cleared ||| bit } }
  | .movzxAl dst _ =>
    if isBodyDst dst then
      some { fs with pc := nextPc, regs := fs.regs.set dst (fs.regs.rax &&& 0xff#64) }
    else none
  | .loadSpill dst disp _ =>
    if isBodyDst dst && validLocalDisp localsSize disp then
      some { fs with pc := nextPc, regs := fs.regs.set dst (fs.slots disp) }
    else none
  | .storeSpill disp src _ =>
    if validLocalDisp localsSize disp then
      some { fs with pc := nextPc, slots := setUnivSlot fs.slots disp (fs.regs.get src) }
    else none
  | .cmpStack disp imm _ =>
    if validLocalDisp localsSize disp then
      some { fs with pc := nextPc, flags := flagsOfSub (fs.slots disp) imm }
    else none
  | .loadU8Idx dst base idx _ =>
    if isBodyDst dst && (fs.regs.get base == 0x20000#64) && decide ((fs.regs.get idx).toNat < len) then
      let b := rd (fs.regs.get idx).toNat
      some { fs with pc := nextPc, regs := fs.regs.set dst (b.toBitVec.zeroExtend 64) }
    else none
  | .loadU8RdiDisp dst disp _ =>
    if isBodyDst dst && (fs.regs.rdi == 0x20000#64) && decide (disp < len) then
      let b := rd disp
      some { fs with pc := nextPc, regs := fs.regs.set dst (b.toBitVec.zeroExtend 64) }
    else none
  | .storeCtx disp _ =>
    if fs.regs.rdi == 0x10000#64 then
      match disp with
      | 0  => some { fs with pc := nextPc, ctx0 := fs.regs.rax }
      | 8  => some { fs with pc := nextPc, ctx1 := fs.regs.rax }
      | 16 => some { fs with pc := nextPc, ctx2 := fs.regs.rax }
      | 24 => some { fs with pc := nextPc, ctx3 := fs.regs.rax }
      | _  => none
    else none
  | .jmp tgt _ =>
    some { fs with pc := tgt }
  | .jcc cc tgt _ =>
    some { fs with pc := if evalCond cc fs.flags then tgt else nextPc }

/-- Run a straight-line instruction list (optionally ending in a branch) on `UnivParserFrame`. -/
def runUnivBlock (localsSize : Nat) (rd : Nat → UInt8) (len : Nat) :
    List UnivParserInst → UnivParserFrame → Option UnivParserFrame
  | [], fs => some fs
  | ui :: rest, fs =>
    match fastStep localsSize rd len ui fs with
    | some fs' => runUnivBlock localsSize rd len rest fs'
    | none => none

/-! ### Exact State Abstraction Relation (`UnivParserStateMatches`) -/

def parserLocalsSize : Parser → Nat
  | .http => 304
  | .dns  => 112

/-- Concrete state correspondence between `UnivParserFrame` and `RALinkedState`. -/
structure UnivParserStateMatches (p : Parser) (input : List UInt8)
    (fs : UnivParserFrame) (s : RALinkedState) : Prop where
  pc_eq       : s.pc = fs.pc
  live        : s.halted = false
  retPc_zero  : s.retPc = 0#64
  depth_eq    : s.stackDepth = p.stack
  peak_eq     : s.peakStack = p.stack
  regs_eq     : ∀ r : Gpr, s.regs r = fs.regs.get r
  rbp_eq      : fs.regs.rbp = 0x7ffd8#64
  rsp_eq      : fs.regs.rsp = 0x80008#64 - BitVec.ofNat 64 p.stack
  flags_eq    : s.flags = fs.flags
  saved_rbp   : readMem64Le s.mem 0x7ffd8#64 = 2#64
  saved_r15   : readMem64Le s.mem 0x7ffe0#64 = 10#64
  saved_r14   : readMem64Le s.mem 0x7ffe8#64 = 9#64
  saved_r13   : readMem64Le s.mem 0x7fff0#64 = 8#64
  saved_r12   : readMem64Le s.mem 0x7fff8#64 = 7#64
  saved_rbx   : readMem64Le s.mem 0x80000#64 = 1#64
  saved_ret   : readMem64Le s.mem 0x80008#64 = 0x90000#64
  locals_eq   : ∀ d : Nat, 8 ≤ d → d ≤ parserLocalsSize p → d % 8 = 0 →
                  readMem64Le s.mem (0x7ffd8#64 - BitVec.ofNat 64 d) = fs.slots d
  ctx0_eq     : readMem64Le s.mem 0x10000#64 = fs.ctx0
  ctx1_eq     : readMem64Le s.mem 0x10008#64 = fs.ctx1
  ctx2_eq     : readMem64Le s.mem 0x10010#64 = fs.ctx2
  ctx3_eq     : readMem64Le s.mem 0x10018#64 = fs.ctx3
  input_eq    : ∀ k : Nat, k < input.length → s.mem (0x20000#64 + BitVec.ofNat 64 k) = input.getD k 0

/-! ### Address Arithmetic & Memory Disjointness Helpers -/

private theorem parser_localsSize_le (p : Parser) : parserLocalsSize p ≤ 304 := by
  cases p <;> decide

private theorem parser_stack_eq (p : Parser) : p.stack = 48 + parserLocalsSize p := by
  cases p <;> rfl

private theorem rangesDisjoint_of_toNat {a b : BitVec 64} {la lb : Nat}
    (ha : a.toNat + la < 2 ^ 64) (hb : b.toNat + lb < 2 ^ 64)
    (hdisj : a.toNat + la ≤ b.toNat ∨ b.toNat + lb ≤ a.toNat) :
    rangesDisjoint a la b lb := by
  intro ka kb hka hkb heq
  have h1 : (a + BitVec.ofNat 64 ka).toNat = a.toNat + ka := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : ka % 2 ^ 64 = ka := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (b + BitVec.ofNat 64 kb).toNat = b.toNat + kb := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : kb % 2 ^ 64 = kb := Nat.mod_eq_of_lt (by omega)
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  have := congrArg BitVec.toNat heq
  omega

private theorem localAddr_toNat {d : Nat} (hd : d ≤ 304) :
    (0x7ffd8#64 - BitVec.ofNat 64 d).toNat = 0x7ffd8 - d := by
  have hsub : (0x7ffd8#64 : BitVec 64).toNat = 0x7ffd8 := rfl
  have hd' : (BitVec.ofNat 64 d).toNat = d := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, hsub, hd']
  omega

private theorem inStack_local (p : Parser) {d : Nat}
    (hd1 : 8 ≤ d) (hd2 : d ≤ parserLocalsSize p) :
    inAnyRangeSpanB (0x7ffd8#64 - BitVec.ofNat 64 d) 8
      [(0x80008#64 - BitVec.ofNat 64 p.stack, BitVec.ofNat 64 p.stack)] = true := by
  cases p <;> {
    simp only [Parser.stack, parserLocalsSize] at hd2 ⊢
    simp only [inAnyRangeSpanB, inRangeSpanB, Bool.or_false, Bool.and_eq_true, BitVec.ule,
      decide_eq_true_eq]
    constructor
    · decide
    · have h1 := localAddr_toNat (by omega : d ≤ 304)
      rw [BitVec.toNat_sub, h1]
      change _ ≤ _
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
  }

private theorem inReadable_input (input : List UInt8) (hLen : input.length ≤ 4097)
    {off : Nat} (hoff : off < input.length) :
    inAnyRangeSpanB (0x20000#64 + BitVec.ofNat 64 off) 1
      ((0x20000#64, BitVec.ofNat 64 input.length) :: writable) = true := by
  simp only [inAnyRangeSpanB, inRangeSpanB, Bool.or_eq_true, Bool.and_eq_true, BitVec.ule,
    decide_eq_true_eq]
  left
  have hlen : (BitVec.ofNat 64 input.length).toNat = input.length := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hoff' : (BitVec.ofNat 64 off).toNat = off := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hsub : (0x20000#64 + BitVec.ofNat 64 off - 0x20000#64 : BitVec 64) = BitVec.ofNat 64 off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub, hlen, hoff']
  constructor
  · change 1 ≤ input.length; omega
  · rw [BitVec.toNat_sub, hlen]
    change off ≤ (2 ^ 64 - 1 + input.length) % 2 ^ 64
    omega

private theorem inWritable_ctx {disp : Nat} (hd : disp = 0 ∨ disp = 8 ∨ disp = 16 ∨ disp = 24) :
    inAnyRangeSpanB (0x10000#64 + BitVec.ofNat 64 disp) 8 writable = true := by
  rcases hd with rfl | rfl | rfl | rfl <;> decide

/-- Soundness of a single `fastStep` against `NobleFullParserExecution.step`. -/
theorem fastStep_sound {p : Parser} {op : BitVec 64} {input : List UInt8}
    (hLen : input.length ≤ 4097)
    {fs fs' : UnivParserFrame} {s : RALinkedState} {ui : UnivParserInst}
    (hdec : decodeUnivAt (parserLocalsSize p) fs.pc (p.code.drop fs.pc) = some ui)
    (hm : UnivParserStateMatches p input fs s)
    (hstep : fastStep (parserLocalsSize p) (fun i => input.getD i 0) input.length ui fs = some fs') :
    ∃ s', step p (entry op input).readable s = some s' ∧ UnivParserStateMatches p input fs' s' := by
  have hpc : s.pc = fs.pc := hm.pc_eq
  have hrbp : s.regs .rbp = 0x7ffd8#64 := by rw [hm.regs_eq, UnivParserRegs.get, hm.rbp_eq]
  have hrsp : s.regs .rsp = 0x80008#64 - BitVec.ofNat 64 p.stack := by rw [hm.regs_eq, UnivParserRegs.get, hm.rsp_eq]
  have hrr : (entry op input).readable = (0x20000#64, BitVec.ofNat 64 input.length) :: writable := rfl
  have hlocalsLe := parser_localsSize_le p
  -- Helper: updating any body dst register preserves rbp and rsp
  have hbody_rbp : ∀ (r : Gpr) (v : BitVec 64), isBodyDst r = true → (fs.regs.set r v).rbp = 0x7ffd8#64 := by
    intro r v hr; cases r <;> simp [isBodyDst] at hr <;> exact hm.rbp_eq
  have hbody_rsp : ∀ (r : Gpr) (v : BitVec 64), isBodyDst r = true →
      (fs.regs.set r v).rsp = 0x80008#64 - BitVec.ofNat 64 p.stack := by
    intro r v hr; cases r <;> simp [isBodyDst] at hr <;> exact hm.rsp_eq
  have hbody_ne_rsp : ∀ (r : Gpr), isBodyDst r = true → (r == .rsp) = false := by
    intro r hr; cases r <;> simp [isBodyDst] at hr ⊢
  -- Helper: writing local slot `d` preserves all other memory regions and updates only slot `d`
  have hwriteLocal : ∀ (d : Nat) (v : BitVec 64) (hvd : validLocalDisp (parserLocalsSize p) d = true),
      let m' := writeMem64Le s.mem (0x7ffd8#64 - BitVec.ofNat 64 d) v
      readMem64Le m' 0x7ffd8#64 = 2#64 ∧
      readMem64Le m' 0x7ffe0#64 = 10#64 ∧
      readMem64Le m' 0x7ffe8#64 = 9#64 ∧
      readMem64Le m' 0x7fff0#64 = 8#64 ∧
      readMem64Le m' 0x7fff8#64 = 7#64 ∧
      readMem64Le m' 0x80000#64 = 1#64 ∧
      readMem64Le m' 0x80008#64 = 0x90000#64 ∧
      (∀ d', 8 ≤ d' → d' ≤ parserLocalsSize p → d' % 8 = 0 →
        readMem64Le m' (0x7ffd8#64 - BitVec.ofNat 64 d') = setUnivSlot fs.slots d v d') ∧
      readMem64Le m' 0x10000#64 = fs.ctx0 ∧
      readMem64Le m' 0x10008#64 = fs.ctx1 ∧
      readMem64Le m' 0x10010#64 = fs.ctx2 ∧
      readMem64Le m' 0x10018#64 = fs.ctx3 ∧
      (∀ k, k < input.length → m' (0x20000#64 + BitVec.ofNat 64 k) = input.getD k 0) := by
    intro d v hvd
    simp only [validLocalDisp, Bool.and_eq_true, decide_eq_true_eq] at hvd
    obtain ⟨⟨hd1, hd2⟩, hd8⟩ := hvd
    have hlat := localAddr_toNat (by omega : d ≤ 304)
    have hdisj_hi : ∀ (a : BitVec 64), 0x7ffd8 ≤ a.toNat → a.toNat + 8 < 2 ^ 64 →
        rangesDisjoint a 8 (0x7ffd8#64 - BitVec.ofNat 64 d) 8 :=
      fun a ha1 ha2 => rangesDisjoint_of_toNat ha2 (by omega) (by right; omega)
    have hdisj_lo : ∀ (a : BitVec 64), a.toNat + 8 ≤ 0x10020 →
        rangesDisjoint a 8 (0x7ffd8#64 - BitVec.ofNat 64 d) 8 :=
      fun a ha => rangesDisjoint_of_toNat (by omega) (by omega) (by left; omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_hi _ (by decide) (by decide))]; exact hm.saved_rbp
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_hi _ (by decide) (by decide))]; exact hm.saved_r15
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_hi _ (by decide) (by decide))]; exact hm.saved_r14
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_hi _ (by decide) (by decide))]; exact hm.saved_r13
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_hi _ (by decide) (by decide))]; exact hm.saved_r12
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_hi _ (by decide) (by decide))]; exact hm.saved_rbx
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_hi _ (by decide) (by decide))]; exact hm.saved_ret
    · intro d' hd'1 hd'2 hd'8
      unfold setUnivSlot
      by_cases heq : d' = d
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte]
        exact readMem64Le_writeMem64Le_eq _ _ _
      · have hne : (d' == d) = false := beq_eq_false_iff_ne.mpr heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hlat' := localAddr_toNat (by omega : d' ≤ 304)
        rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by omega) (by omega) (by omega))]
        exact hm.locals_eq d' hd'1 hd'2 hd'8
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_lo _ (by decide))]; exact hm.ctx0_eq
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_lo _ (by decide))]; exact hm.ctx1_eq
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_lo _ (by decide))]; exact hm.ctx2_eq
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_lo _ (by decide))]; exact hm.ctx3_eq
    · intro k hk
      rw [writeMem64Le_outside]
      · exact hm.input_eq k hk
      · intro j hj heq
        have h1 : (0x20000#64 + BitVec.ofNat 64 k).toNat = 0x20000 + k := by
          rw [BitVec.toNat_add]; change (0x20000 + (BitVec.ofNat 64 k).toNat) % 2 ^ 64 = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
          exact Nat.mod_eq_of_lt (show 0x20000 + k < 2 ^ 64 by omega)
        have h2 : (0x7ffd8#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 j).toNat = 0x7ffd8 - d + j := by
          rw [BitVec.toNat_add, hlat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
          exact Nat.mod_eq_of_lt (show 0x7ffd8 - d + j < 2 ^ 64 by omega)
        have := congrArg BitVec.toNat heq
        omega
  -- Helper: writing ctx word `disp ∈ {0,8,16,24}` preserves all other memory regions
  have hwriteCtx : ∀ (disp : Nat) (v : BitVec 64) (hd : disp = 0 ∨ disp = 8 ∨ disp = 16 ∨ disp = 24),
      let m' := writeMem64Le s.mem (0x10000#64 + BitVec.ofNat 64 disp) v
      readMem64Le m' 0x7ffd8#64 = 2#64 ∧
      readMem64Le m' 0x7ffe0#64 = 10#64 ∧
      readMem64Le m' 0x7ffe8#64 = 9#64 ∧
      readMem64Le m' 0x7fff0#64 = 8#64 ∧
      readMem64Le m' 0x7fff8#64 = 7#64 ∧
      readMem64Le m' 0x80000#64 = 1#64 ∧
      readMem64Le m' 0x80008#64 = 0x90000#64 ∧
      (∀ d', 8 ≤ d' → d' ≤ parserLocalsSize p → d' % 8 = 0 →
        readMem64Le m' (0x7ffd8#64 - BitVec.ofNat 64 d') = fs.slots d') ∧
      readMem64Le m' 0x10000#64 = (if disp = 0 then v else fs.ctx0) ∧
      readMem64Le m' 0x10008#64 = (if disp = 8 then v else fs.ctx1) ∧
      readMem64Le m' 0x10010#64 = (if disp = 16 then v else fs.ctx2) ∧
      readMem64Le m' 0x10018#64 = (if disp = 24 then v else fs.ctx3) ∧
      (∀ k, k < input.length → m' (0x20000#64 + BitVec.ofNat 64 k) = input.getD k 0) := by
    intro disp v hd
    have hcat : (0x10000#64 + BitVec.ofNat 64 disp).toNat = 0x10000 + disp := by
      rcases hd with rfl | rfl | rfl | rfl <;> decide
    have hdisp_le : disp ≤ 24 := by rcases hd with rfl | rfl | rfl | rfl <;> omega
    have hdisj_hi : ∀ (a : BitVec 64), 0x10020 ≤ a.toNat → a.toNat + 8 < 2 ^ 64 →
        rangesDisjoint a 8 (0x10000#64 + BitVec.ofNat 64 disp) 8 :=
      fun a ha1 ha2 => rangesDisjoint_of_toNat ha2 (by omega) (by right; omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_hi _ (by decide) (by decide))]; exact hm.saved_rbp
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_hi _ (by decide) (by decide))]; exact hm.saved_r15
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_hi _ (by decide) (by decide))]; exact hm.saved_r14
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_hi _ (by decide) (by decide))]; exact hm.saved_r13
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_hi _ (by decide) (by decide))]; exact hm.saved_r12
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_hi _ (by decide) (by decide))]; exact hm.saved_rbx
    · rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_hi _ (by decide) (by decide))]; exact hm.saved_ret
    · intro d' hd'1 hd'2 hd'8
      have hlat' := localAddr_toNat (by omega : d' ≤ 304)
      rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (hdisj_hi _ (by omega) (by omega))]
      exact hm.locals_eq d' hd'1 hd'2 hd'8
    · rcases hd with rfl | rfl | rfl | rfl
      · simpa using readMem64Le_writeMem64Le_eq s.mem 0x10000#64 v
      · simp only [show (8 : Nat) ≠ 0 by decide, ↓reduceIte]
        rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by left; decide))]; exact hm.ctx0_eq
      · simp only [show (16 : Nat) ≠ 0 by decide, ↓reduceIte]
        rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by left; decide))]; exact hm.ctx0_eq
      · simp only [show (24 : Nat) ≠ 0 by decide, ↓reduceIte]
        rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by left; decide))]; exact hm.ctx0_eq
    · rcases hd with rfl | rfl | rfl | rfl
      · simp only [show (0 : Nat) ≠ 8 by decide, ↓reduceIte]
        rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]; exact hm.ctx1_eq
      · simpa using readMem64Le_writeMem64Le_eq s.mem 0x10008#64 v
      · simp only [show (16 : Nat) ≠ 8 by decide, ↓reduceIte]
        rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by left; decide))]; exact hm.ctx1_eq
      · simp only [show (24 : Nat) ≠ 8 by decide, ↓reduceIte]
        rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by left; decide))]; exact hm.ctx1_eq
    · rcases hd with rfl | rfl | rfl | rfl
      · simp only [show (0 : Nat) ≠ 16 by decide, ↓reduceIte]
        rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]; exact hm.ctx2_eq
      · simp only [show (8 : Nat) ≠ 16 by decide, ↓reduceIte]
        rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]; exact hm.ctx2_eq
      · simpa using readMem64Le_writeMem64Le_eq s.mem 0x10010#64 v
      · simp only [show (24 : Nat) ≠ 16 by decide, ↓reduceIte]
        rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by left; decide))]; exact hm.ctx2_eq
    · rcases hd with rfl | rfl | rfl | rfl
      · simp only [show (0 : Nat) ≠ 24 by decide, ↓reduceIte]
        rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]; exact hm.ctx3_eq
      · simp only [show (8 : Nat) ≠ 24 by decide, ↓reduceIte]
        rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]; exact hm.ctx3_eq
      · simp only [show (16 : Nat) ≠ 24 by decide, ↓reduceIte]
        rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]; exact hm.ctx3_eq
      · simpa using readMem64Le_writeMem64Le_eq s.mem 0x10018#64 v
    · intro k hk
      rw [writeMem64Le_outside]
      · exact hm.input_eq k hk
      · intro j hj heq
        have h1 : (0x20000#64 + BitVec.ofNat 64 k).toNat = 0x20000 + k := by
          rw [BitVec.toNat_add]; change (0x20000 + (BitVec.ofNat 64 k).toNat) % 2 ^ 64 = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
          exact Nat.mod_eq_of_lt (show 0x20000 + k < 2 ^ 64 by omega)
        have h2 : (0x10000#64 + BitVec.ofNat 64 disp + BitVec.ofNat 64 j).toNat = 0x10000 + disp + j := by
          rw [BitVec.toNat_add, hcat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
          exact Nat.mod_eq_of_lt (show 0x10000 + disp + j < 2 ^ 64 by omega)
        have := congrArg BitVec.toNat heq
        omega
  -- Now dispatch on `decodeLinkedPrefix (p.code.drop fs.pc)`
  unfold step decodeLinkedAt
  rw [hpc]
  unfold decodeUnivAt at hdec
  cases hpref : decodeLinkedPrefix (p.code.drop fs.pc) with
  | some pair =>
    rw [hpref] at hdec
    rcases pair with ⟨inst, len⟩
    dsimp only at hdec ⊢
    cases inst with
    | loadMemSub w dst base idx =>
      cases w with
      | u8 =>
        dsimp only at hdec
        split at hdec
        · rename_i hdst; cases hdec
          simp only [fastStep, hdst, Bool.true_and, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hstep
          split at hstep
          · rename_i hcond; cases hstep
            obtain ⟨hbase, hidx⟩ := hcond
            have hidxBv : fs.regs.get idx = BitVec.ofNat 64 (fs.regs.get idx).toNat := by
              apply BitVec.eq_of_toNat_eq; simp
            have haddr : s.regs base + s.regs idx = 0x20000#64 + BitVec.ofNat 64 (fs.regs.get idx).toNat := by
              rw [hm.regs_eq base, hm.regs_eq idx, hbase, ← hidxBv]
            have hin : inAnyRangeSpanB (s.regs base + s.regs idx) 1 (entry op input).readable = true := by
              rw [haddr, hrr]; exact inReadable_input input hLen hidx
            have hbyte : X86_64CallLinkSem.readLoadWidth s.mem (s.regs base + s.regs idx) .u8 =
                (input.getD (fs.regs.get idx).toNat 0).toBitVec.zeroExtend 64 := by
              rw [haddr]
              simp only [X86_64CallLinkSem.readLoadWidth, NobleMemSem.readU8Bv, hm.input_eq _ hidx]
            refine ⟨_, by simp only [stepRANonCall, SubWidth.toLoadWidth,
                X86_64CallLinkSem.LoadWidth.byteWidth, hin, ↓reduceIte, hbody_ne_rsp dst hdst,
                Bool.false_eq_true, hbyte]; rfl, ?_⟩
            refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
              hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, hm.flags_eq,
              hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
              hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
            intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
          · cases hstep
        · cases hdec
      | u16 | u32 => cases hdec
    | loadSpillNeg128 dst =>
      dsimp only at hdec
      split at hdec
      · rename_i hc; cases hdec
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hdst, hvd⟩ := hc
        simp only [fastStep, hdst, hvd, Bool.and_self, ↓reduceIte] at hstep
        cases hstep
        have hvd' := hvd
        simp only [validLocalDisp, Bool.and_eq_true, decide_eq_true_eq] at hvd'
        have hrd : readMem64Le s.mem (s.regs .rbp - 128#64) = fs.slots 128 := by
          rw [hrbp]; exact hm.locals_eq 128 (by decide) hvd'.1.2 (by decide)
        refine ⟨_, by simp only [stepRANonCall, hbody_ne_rsp dst hdst, Bool.false_eq_true, ↓reduceIte, hrd, hpc]; rfl, ?_⟩
        refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
          hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, hm.flags_eq,
          hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
          hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
        intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
      · cases hdec
    | storeSpillNeg128 src =>
      dsimp only at hdec
      split at hdec
      · rename_i hvd; cases hdec
        simp only [fastStep, hvd, ↓reduceIte] at hstep; cases hstep
        have hw := hwriteLocal 128 (fs.regs.get src) hvd
        refine ⟨_, by simp only [stepRANonCall, hrbp, hm.regs_eq src, hpc]; rfl, ?_⟩
        exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
            hm.rbp_eq, hm.rsp_eq, hm.flags_eq, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
            hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · cases hdec
    | loadSpill32 dst disp32 =>
      dsimp only at hdec
      split at hdec
      · rename_i hc; cases hdec
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hdst, hvd⟩ := hc
        simp only [fastStep, hdst, hvd, Bool.and_self, ↓reduceIte] at hstep; cases hstep
        have hvd' := hvd
        simp only [validLocalDisp, Bool.and_eq_true, decide_eq_true_eq] at hvd'
        have hrd : readMem64Le s.mem (s.regs .rbp - BitVec.ofNat 64 disp32) = fs.slots disp32 := by
          rw [hrbp]; exact hm.locals_eq disp32 hvd'.1.1 hvd'.1.2 hvd'.2
        refine ⟨_, by simp only [stepRANonCall, hbody_ne_rsp dst hdst, Bool.false_eq_true, ↓reduceIte, hrd, hpc]; rfl, ?_⟩
        refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
          hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, hm.flags_eq,
          hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
          hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
        intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
      · cases hdec
    | storeSpill32 disp32 src =>
      dsimp only at hdec
      split at hdec
      · rename_i hvd; cases hdec
        simp only [fastStep, hvd, ↓reduceIte] at hstep; cases hstep
        have hw := hwriteLocal disp32 (fs.regs.get src) hvd
        refine ⟨_, by simp only [stepRANonCall, hrbp, hm.regs_eq src, hpc]; rfl, ?_⟩
        exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
            hm.rbp_eq, hm.rsp_eq, hm.flags_eq, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
            hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · cases hdec
    | base b =>
      dsimp only at hdec
      cases b with
      | movRR dst src =>
        dsimp only at hdec; split at hdec
        · rename_i hdst; cases hdec
          simp only [fastStep, hdst, ↓reduceIte] at hstep; cases hstep
          refine ⟨_, by simp only [stepRANonCall, hbody_ne_rsp dst hdst, Bool.false_eq_true, ↓reduceIte, hm.regs_eq src, hpc]; rfl, ?_⟩
          refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
            hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, hm.flags_eq,
            hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
            hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
          intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
        · cases hdec
      | movImm64 dst imm =>
        dsimp only at hdec; split at hdec
        · rename_i hdst; cases hdec
          simp only [fastStep, hdst, ↓reduceIte] at hstep; cases hstep
          refine ⟨_, by simp only [stepRANonCall, hbody_ne_rsp dst hdst, Bool.false_eq_true, ↓reduceIte, hpc]; rfl, ?_⟩
          refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
            hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, hm.flags_eq,
            hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
            hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
          intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
        · cases hdec
      | movImm32Z dst imm =>
        dsimp only at hdec; split at hdec
        · rename_i hdst; cases hdec
          simp only [fastStep, hdst, ↓reduceIte] at hstep; cases hstep
          refine ⟨_, by simp only [stepRANonCall, hbody_ne_rsp dst hdst, Bool.false_eq_true, ↓reduceIte, hpc]; rfl, ?_⟩
          refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
            hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, hm.flags_eq,
            hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
            hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
          intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
        · cases hdec
      | movImm32S dst imm =>
        dsimp only at hdec; split at hdec
        · rename_i hdst; cases hdec
          simp only [fastStep, hdst, ↓reduceIte] at hstep; cases hstep
          refine ⟨_, by simp only [stepRANonCall, hbody_ne_rsp dst hdst, Bool.false_eq_true, ↓reduceIte, hpc]; rfl, ?_⟩
          refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
            hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, hm.flags_eq,
            hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
            hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
          intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
        · cases hdec
      | xorSelf32 dst =>
        dsimp only at hdec; split at hdec
        · rename_i hdst; cases hdec
          simp only [fastStep, hdst, ↓reduceIte] at hstep; cases hstep
          refine ⟨_, by simp only [stepRANonCall, hbody_ne_rsp dst hdst, Bool.false_eq_true, ↓reduceIte, hpc]; rfl, ?_⟩
          refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
            hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, rfl,
            hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
            hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
          intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
        · cases hdec
      | aluRR op dst src =>
        dsimp only at hdec; split at hdec
        · rename_i hdst; cases hdec
          simp only [fastStep, hdst, ↓reduceIte] at hstep; cases hstep
          refine ⟨_, by simp only [stepRANonCall, hbody_ne_rsp dst hdst, Bool.false_eq_true, ↓reduceIte,
              hm.regs_eq dst, hm.regs_eq src, hpc]; rfl, ?_⟩
          refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
            hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, hm.flags_eq,
            hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
            hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
          intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
        · cases hdec
      | aluRI8 op dst imm8 =>
        dsimp only at hdec; split at hdec
        · rename_i hdst; cases hdec
          simp only [fastStep, hdst, ↓reduceIte] at hstep; cases hstep
          refine ⟨_, by simp only [stepRANonCall, hbody_ne_rsp dst hdst, Bool.false_eq_true, ↓reduceIte,
              hm.regs_eq dst, hpc]; rfl, ?_⟩
          refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
            hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, hm.flags_eq,
            hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
            hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
          intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
        · cases hdec
      | aluRI32 op dst imm32 =>
        dsimp only at hdec; split at hdec
        · rename_i hdst; cases hdec
          simp only [fastStep, hdst, ↓reduceIte] at hstep; cases hstep
          refine ⟨_, by simp only [stepRANonCall, hbody_ne_rsp dst hdst, Bool.false_eq_true, ↓reduceIte,
              hm.regs_eq dst, hpc]; rfl, ?_⟩
          refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
            hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, hm.flags_eq,
            hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
            hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
          intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
        · cases hdec
      | shiftImm8 op dst sh =>
        dsimp only at hdec; split at hdec
        · rename_i hdst; cases hdec
          simp only [fastStep, hdst, ↓reduceIte] at hstep; cases hstep
          refine ⟨_, by simp only [stepRANonCall, hbody_ne_rsp dst hdst, Bool.false_eq_true, ↓reduceIte,
              hm.regs_eq dst, hpc]; rfl, ?_⟩
          refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
            hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, hm.flags_eq,
            hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
            hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
          intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
        · cases hdec
      | incReg dst =>
        dsimp only at hdec; split at hdec
        · rename_i hdst; cases hdec
          simp only [fastStep, hdst, ↓reduceIte] at hstep; cases hstep
          refine ⟨_, by simp only [stepRANonCall, hbody_ne_rsp dst hdst, Bool.false_eq_true, ↓reduceIte,
              hm.regs_eq dst, hpc]; rfl, ?_⟩
          refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
            hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, hm.flags_eq,
            hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
            hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
          intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
        · cases hdec
      | cmpRR lhs rhs =>
        dsimp only at hdec; cases hdec; simp only [fastStep] at hstep; cases hstep
        refine ⟨_, by simp only [stepRANonCall, hm.regs_eq lhs, hm.regs_eq rhs, hpc]; rfl, ?_⟩
        exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
          hm.rbp_eq, hm.rsp_eq, rfl, hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13,
          hm.saved_r12, hm.saved_rbx, hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq,
          hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
      | cmpRI8 lhs imm8 =>
        dsimp only at hdec; cases hdec; simp only [fastStep] at hstep; cases hstep
        refine ⟨_, by simp only [stepRANonCall, hm.regs_eq lhs, hpc]; rfl, ?_⟩
        exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
          hm.rbp_eq, hm.rsp_eq, rfl, hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13,
          hm.saved_r12, hm.saved_rbx, hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq,
          hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
      | cmpRI32 lhs imm32 =>
        dsimp only at hdec; cases hdec; simp only [fastStep] at hstep; cases hstep
        refine ⟨_, by simp only [stepRANonCall, hm.regs_eq lhs, hpc]; rfl, ?_⟩
        exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
          hm.rbp_eq, hm.rsp_eq, rfl, hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13,
          hm.saved_r12, hm.saved_rbx, hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq,
          hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
      | testSelf r =>
        dsimp only at hdec; cases hdec; simp only [fastStep] at hstep; cases hstep
        refine ⟨_, by simp only [stepRANonCall, hm.regs_eq r, hpc]; rfl, ?_⟩
        exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
          hm.rbp_eq, hm.rsp_eq, rfl, hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13,
          hm.saved_r12, hm.saved_rbx, hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq,
          hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
      | setccAl cc =>
        dsimp only at hdec; cases hdec; simp only [fastStep] at hstep; cases hstep
        refine ⟨_, by simp only [stepRANonCall, hm.flags_eq, hm.regs_eq .rax, UnivParserRegs.get, hpc]; rfl, ?_⟩
        refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
          hm.rbp_eq, hm.rsp_eq, rfl,
          hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
          hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
        intro r; cases r <;> simp [updateReg, UnivParserRegs.get, hm.regs_eq]
      | movzxAl dst =>
        dsimp only at hdec; split at hdec
        · rename_i hdst; cases hdec
          simp only [fastStep, hdst, ↓reduceIte] at hstep; cases hstep
          refine ⟨_, by simp only [stepRANonCall, hbody_ne_rsp dst hdst, Bool.false_eq_true, ↓reduceIte,
              hm.regs_eq .rax, UnivParserRegs.get, hpc]; rfl, ?_⟩
          refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
            hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, hm.flags_eq,
            hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
            hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
          intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
        · cases hdec
      | loadSpill dst disp8 =>
        dsimp only at hdec; split at hdec
        · rename_i hc; cases hdec
          simp only [Bool.and_eq_true] at hc; obtain ⟨hdst, hvd⟩ := hc
          simp only [fastStep, hdst, hvd, Bool.and_self, ↓reduceIte] at hstep; cases hstep
          have hvd' := hvd; simp only [validLocalDisp, Bool.and_eq_true, decide_eq_true_eq] at hvd'
          have hrd : readMem64Le s.mem (s.regs .rbp - BitVec.ofNat 64 disp8.toNat) = fs.slots disp8.toNat := by
            rw [hrbp]; exact hm.locals_eq disp8.toNat hvd'.1.1 hvd'.1.2 hvd'.2
          refine ⟨_, by simp only [stepRANonCall, hbody_ne_rsp dst hdst, Bool.false_eq_true, ↓reduceIte, hrd, hpc]; rfl, ?_⟩
          refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
            hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, hm.flags_eq,
            hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
            hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
          intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
        · cases hdec
      | storeSpill disp8 src =>
        dsimp only at hdec; split at hdec
        · rename_i hvd; cases hdec
          simp only [fastStep, hvd, ↓reduceIte] at hstep; cases hstep
          have hw := hwriteLocal disp8.toNat (fs.regs.get src) hvd
          refine ⟨_, by simp only [stepRANonCall, hrbp, hm.regs_eq src, hpc]; rfl, ?_⟩
          exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
            hm.rbp_eq, hm.rsp_eq, hm.flags_eq, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
            hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2⟩
        · cases hdec
      | jmpRel32 rel32 =>
        dsimp only at hdec
        cases hrel : applyRel32 (fs.pc + len) rel32 with
        | none => rw [hrel] at hdec; cases hdec
        | some tgt =>
          rw [hrel] at hdec; cases hdec
          simp only [fastStep] at hstep; cases hstep
          refine ⟨_, by simp only [stepRANonCall, hpc, hrel]; rfl, ?_⟩
          exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
            hm.rbp_eq, hm.rsp_eq, hm.flags_eq, hm.saved_rbp, hm.saved_r15, hm.saved_r14,
            hm.saved_r13, hm.saved_r12, hm.saved_rbx, hm.saved_ret, hm.locals_eq,
            hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
      | jccRel32 cc rel32 =>
        dsimp only at hdec
        cases hrel : applyRel32 (fs.pc + len) rel32 with
        | none => rw [hrel] at hdec; cases hdec
        | some tgt =>
          rw [hrel] at hdec; cases hdec
          simp only [fastStep] at hstep; cases hstep
          by_cases hcond : evalCond cc fs.flags = true
          · simp only [hcond, ↓reduceIte]
            refine ⟨_, by simp only [stepRANonCall, hm.flags_eq, hcond, ↓reduceIte, hpc, hrel]; rfl, ?_⟩
            exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
              hm.rbp_eq, hm.rsp_eq, rfl, hm.saved_rbp, hm.saved_r15, hm.saved_r14,
              hm.saved_r13, hm.saved_r12, hm.saved_rbx, hm.saved_ret, hm.locals_eq,
              hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
          · have hcf : evalCond cc fs.flags = false := Bool.eq_false_iff.mpr hcond
            simp only [hcf, Bool.false_eq_true, ↓reduceIte]
            refine ⟨_, by simp only [stepRANonCall, hm.flags_eq, hcf, Bool.false_eq_true, ↓reduceIte, hpc]; rfl, ?_⟩
            exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
              hm.rbp_eq, hm.rsp_eq, rfl, hm.saved_rbp, hm.saved_r15, hm.saved_r14,
              hm.saved_r13, hm.saved_r12, hm.saved_rbx, hm.saved_ret, hm.locals_eq,
              hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
      | _ => cases hdec
    | _ => cases hdec
  | none =>
    rw [hpref] at hdec
    dsimp only at hdec ⊢
    -- Shallow 3-byte dispatch on `decodeUnivExt` (zero deep-pattern splitter blowup)
    unfold decodeUnivExt at hdec
    rcases hcs : p.code.drop fs.pc with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, tail⟩⟩⟩
    · rw [hcs] at hdec; cases hdec
    · rw [hcs] at hdec; cases hdec
    · rw [hcs] at hdec; cases hdec
    · rw [hcs] at hdec; dsimp only at hdec
      unfold extension; dsimp only
      split at hdec
      · -- 0x48 0x83 0x7d
        rename_i hb
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb
        rcases tail with _ | ⟨d, _ | ⟨v, rest⟩⟩
        · cases hdec
        · cases hdec
        · dsimp only at hdec
          split at hdec
          · rename_i hc; cases hdec
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨hvd, _⟩ := hc
            simp only [fastStep, hvd, ↓reduceIte] at hstep; cases hstep
            have hvd' := hvd; simp only [validLocalDisp, Bool.and_eq_true, decide_eq_true_eq] at hvd'
            have haddr : s.regs .rbp + sx8 d = 0x7ffd8#64 - BitVec.ofNat 64 (0#64 - sx8 d).toNat := by
              have hsub : BitVec.ofNat 64 (0#64 - sx8 d).toNat = 0#64 - sx8 d := by
                apply BitVec.eq_of_toNat_eq; simp
              rw [hrbp, hsub, BitVec.zero_sub, BitVec.sub_neg]
            have hin : inAnyRangeSpanB (s.regs .rbp + sx8 d) 8 [(s.regs .rsp, BitVec.ofNat 64 s.stackDepth)] = true := by
              rw [haddr, hrsp, hm.depth_eq]; exact inStack_local p hvd'.1.1 hvd'.1.2
            have hrd : readMem64Le s.mem (s.regs .rbp + sx8 d) = fs.slots (0#64 - sx8 d).toNat := by
              rw [haddr]; exact hm.locals_eq _ hvd'.1.1 hvd'.1.2 hvd'.2
            refine ⟨_, by simp only [hin, ↓reduceIte, hrd, hpc]; rfl, ?_⟩
            exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
              hm.rbp_eq, hm.rsp_eq, rfl, hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13,
              hm.saved_r12, hm.saved_rbx, hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq,
              hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
          · cases hdec
      · split at hdec
        · -- 0x48 0x83 0xbd
          rename_i _ hb
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb
          rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨v, rest⟩⟩⟩⟩⟩
          · cases hdec
          · cases hdec
          · cases hdec
          · cases hdec
          · cases hdec
          · dsimp only at hdec
            split at hdec
            · rename_i hc; cases hdec
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              obtain ⟨hvd, _⟩ := hc
              simp only [fastStep, hvd, ↓reduceIte] at hstep; cases hstep
              have hvd' := hvd; simp only [validLocalDisp, Bool.and_eq_true, decide_eq_true_eq] at hvd'
              have haddr : s.regs .rbp + (leBytesToU32 a b c d).signExtend 64 =
                  0x7ffd8#64 - BitVec.ofNat 64 (0#64 - (leBytesToU32 a b c d).signExtend 64).toNat := by
                have hsub : BitVec.ofNat 64 (0#64 - (leBytesToU32 a b c d).signExtend 64).toNat =
                    0#64 - (leBytesToU32 a b c d).signExtend 64 := by
                  apply BitVec.eq_of_toNat_eq; simp
                rw [hrbp, hsub, BitVec.zero_sub, BitVec.sub_neg]
              have hin : inAnyRangeSpanB (s.regs .rbp + (leBytesToU32 a b c d).signExtend 64) 8
                  [(s.regs .rsp, BitVec.ofNat 64 s.stackDepth)] = true := by
                rw [haddr, hrsp, hm.depth_eq]; exact inStack_local p hvd'.1.1 hvd'.1.2
              have hrd : readMem64Le s.mem (s.regs .rbp + (leBytesToU32 a b c d).signExtend 64) =
                  fs.slots (0#64 - (leBytesToU32 a b c d).signExtend 64).toNat := by
                rw [haddr]; exact hm.locals_eq _ hvd'.1.1 hvd'.1.2 hvd'.2
              refine ⟨_, by simp only [hin, ↓reduceIte, hrd, hpc]; rfl, ?_⟩
              exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
                hm.rbp_eq, hm.rsp_eq, rfl, hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13,
                hm.saved_r12, hm.saved_rbx, hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq,
                hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
            · cases hdec
        · split at hdec
          · -- 0x48 0x81 0xbd
            rename_i _ _ hb
            simp only [Bool.and_eq_true, beq_iff_eq] at hb
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb
            rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨l, rest⟩⟩⟩⟩⟩⟩⟩⟩
            · cases hdec
            · cases hdec
            · cases hdec
            · cases hdec
            · cases hdec
            · cases hdec
            · cases hdec
            · cases hdec
            · dsimp only at hdec
              split at hdec
              · rename_i hc; cases hdec
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                obtain ⟨hvd, _⟩ := hc
                simp only [fastStep, hvd, ↓reduceIte] at hstep; cases hstep
                have hvd' := hvd; simp only [validLocalDisp, Bool.and_eq_true, decide_eq_true_eq] at hvd'
                have haddr : s.regs .rbp + (leBytesToU32 a b c d).signExtend 64 =
                    0x7ffd8#64 - BitVec.ofNat 64 (0#64 - (leBytesToU32 a b c d).signExtend 64).toNat := by
                  have hsub : BitVec.ofNat 64 (0#64 - (leBytesToU32 a b c d).signExtend 64).toNat =
                      0#64 - (leBytesToU32 a b c d).signExtend 64 := by
                    apply BitVec.eq_of_toNat_eq; simp
                  rw [hrbp, hsub, BitVec.zero_sub, BitVec.sub_neg]
                have hin : inAnyRangeSpanB (s.regs .rbp + (leBytesToU32 a b c d).signExtend 64) 8
                    [(s.regs .rsp, BitVec.ofNat 64 s.stackDepth)] = true := by
                  rw [haddr, hrsp, hm.depth_eq]; exact inStack_local p hvd'.1.1 hvd'.1.2
                have hrd : readMem64Le s.mem (s.regs .rbp + (leBytesToU32 a b c d).signExtend 64) =
                    fs.slots (0#64 - (leBytesToU32 a b c d).signExtend 64).toNat := by
                  rw [haddr]; exact hm.locals_eq _ hvd'.1.1 hvd'.1.2 hvd'.2
                refine ⟨_, by simp only [hin, ↓reduceIte, hrd, hpc]; rfl, ?_⟩
                exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
                  hm.rbp_eq, hm.rsp_eq, rfl, hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13,
                  hm.saved_r12, hm.saved_rbx, hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq,
                  hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
              · cases hdec
          · split at hdec
            · -- 0x0f 0xb6 b2 sib rest
              rename_i _ _ _ hb
              simp only [Bool.and_eq_true, beq_iff_eq] at hb
              obtain ⟨rfl, rfl⟩ := hb
              rcases tail with _ | ⟨sib, rest⟩
              · cases hdec
              · dsimp only at hdec
                split at hdec
                · rename_i hsib
                  cases hds : decodeSibIdx false false false (b2 :: sib :: rest) with
                  | none => rw [hds] at hdec; cases hdec
                  | some quad =>
                    rw [hds] at hdec
                    rcases quad with ⟨dst, base, idx, len⟩
                    dsimp only at hdec
                    split at hdec
                    · rename_i hdst; cases hdec
                      simp only [fastStep, hdst, Bool.true_and, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hstep
                      split at hstep
                      · rename_i hcond; cases hstep
                        obtain ⟨hbase, hidx⟩ := hcond
                        have hidxBv : fs.regs.get idx = BitVec.ofNat 64 (fs.regs.get idx).toNat := by
                          apply BitVec.eq_of_toNat_eq; simp
                        have haddr : s.regs base + s.regs idx = 0x20000#64 + BitVec.ofNat 64 (fs.regs.get idx).toNat := by
                          rw [hm.regs_eq base, hm.regs_eq idx, hbase, ← hidxBv]
                        have hin : inAnyRangeSpanB (s.regs base + s.regs idx) 1 (entry op input).readable = true := by
                          rw [haddr, hrr]; exact inReadable_input input hLen hidx
                        have hbyte : X86_64CallLinkSem.readLoadWidth s.mem (s.regs base + s.regs idx) .u8 =
                            (input.getD (fs.regs.get idx).toNat 0).toBitVec.zeroExtend 64 := by
                          rw [haddr]
                          simp only [X86_64CallLinkSem.readLoadWidth, NobleMemSem.readU8Bv, hm.input_eq _ hidx]
                        refine ⟨_, by simp only [bind, Option.bind, guard, hsib, ↓reduceIte, pure, hds, stepRANonCall,
                            SubWidth.toLoadWidth, X86_64CallLinkSem.LoadWidth.byteWidth, hin,
                            hbody_ne_rsp dst hdst, Bool.false_eq_true, hbyte, hpc, Nat.add_assoc]; rfl, ?_⟩
                        refine ⟨by simp [UnivParserInst.byteLen], hm.live, hm.retPc_zero, hm.depth_eq,
                          hm.peak_eq, ?_, hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, hm.flags_eq,
                          hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
                          hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
                        intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
                      · cases hstep
                    · cases hdec
                · cases hdec
            · split at hdec
              · -- 0x44 0x0f 0xb6 modrm d rest
                rename_i _ _ _ _ hb
                simp only [Bool.and_eq_true, beq_iff_eq] at hb
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb
                rcases tail with _ | ⟨modrm, _ | ⟨d, rest⟩⟩
                · cases hdec
                · cases hdec
                · dsimp only at hdec
                  split at hdec
                  · rename_i hmod
                    cases hdstOpt : Gpr.ofExtLow3 true ((modrm >>> 3) &&& 7) with
                    | none => rw [hdstOpt] at hdec; cases hdec
                    | some dst =>
                      rw [hdstOpt] at hdec
                      dsimp only at hdec
                      split at hdec
                      · rename_i hc; cases hdec
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                        obtain ⟨⟨hdst, _⟩, hsx⟩ := hc
                        simp only [fastStep, hdst, Bool.true_and, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hstep
                        split at hstep
                        · rename_i hcond; cases hstep
                          obtain ⟨hrdi, hdlt⟩ := hcond
                          have haddr : s.regs .rdi + sx8 d = 0x20000#64 + BitVec.ofNat 64 d.toNat := by
                            rw [hm.regs_eq .rdi, UnivParserRegs.get, hrdi, ← hsx]
                          have hin' : inAnyRangeSpanB (0x20000#64 + BitVec.ofNat 64 d.toNat) 1 (entry op input).readable = true :=
                            inReadable_input input hLen hdlt
                          refine ⟨_, by simp only [bind, Option.bind, guard, hmod, ↓reduceIte, pure, hdstOpt,
                              haddr, hin', hm.input_eq _ hdlt, hpc]; rfl, ?_⟩
                          refine ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, ?_,
                            hbody_rbp dst _ hdst, hbody_rsp dst _ hdst, hm.flags_eq,
                            hm.saved_rbp, hm.saved_r15, hm.saved_r14, hm.saved_r13, hm.saved_r12, hm.saved_rbx,
                            hm.saved_ret, hm.locals_eq, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq, hm.input_eq⟩
                          intro r; rw [univRegs_get_set]; simp only [updateReg]; split <;> simp [hm.regs_eq]
                        · cases hstep
                      · cases hdec
                  · cases hdec
              · split at hdec
                · -- 0x48 0x89 0x07
                  rename_i _ _ _ _ _ hb
                  simp only [Bool.and_eq_true, beq_iff_eq] at hb
                  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb
                  cases hdec
                  simp only [fastStep] at hstep
                  split at hstep
                  · rename_i hrdi; cases hstep
                    simp only [beq_iff_eq] at hrdi
                    have haddr : s.regs .rdi + 0#64 = 0x10000#64 + BitVec.ofNat 64 0 := by
                      rw [hm.regs_eq .rdi, UnivParserRegs.get, hrdi]
                    have hin' : inAnyRangeSpanB (0x10000#64 + BitVec.ofNat 64 0) 8 writable = true :=
                      inWritable_ctx (Or.inl rfl)
                    have hw := hwriteCtx 0 fs.regs.rax (Or.inl rfl)
                    refine ⟨_, by simp only [haddr, hin', ↓reduceIte, hm.regs_eq .rax, UnivParserRegs.get, hpc]; rfl, ?_⟩
                    exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
                      hm.rbp_eq, hm.rsp_eq, hm.flags_eq, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
                      hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1,
                      by simpa using hw.2.2.2.2.2.2.2.2.1, by simpa using hw.2.2.2.2.2.2.2.2.2.1,
                      by simpa using hw.2.2.2.2.2.2.2.2.2.2.1, by simpa using hw.2.2.2.2.2.2.2.2.2.2.2.1,
                      hw.2.2.2.2.2.2.2.2.2.2.2.2⟩
                  · cases hstep
                · split at hdec
                  · -- 0x48 0x89 0x47 d
                    rename_i _ _ _ _ _ _ hb
                    simp only [Bool.and_eq_true, beq_iff_eq] at hb
                    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb
                    rcases tail with _ | ⟨d, rest⟩
                    · cases hdec
                    · dsimp only at hdec
                      split at hdec
                      · rename_i hc; cases hdec
                        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
                        obtain ⟨hdval, hsx⟩ := hc
                        simp only [fastStep] at hstep
                        split at hstep
                        · rename_i hrdi
                          simp only [beq_iff_eq] at hrdi
                          have haddr : s.regs .rdi + sx8 d = 0x10000#64 + BitVec.ofNat 64 d.toNat := by
                            rw [hm.regs_eq .rdi, UnivParserRegs.get, hrdi, ← hsx]
                          rcases hdval with (rfl | rfl) | rfl
                          · simp only [UInt8.toNat_ofNat] at hstep haddr; cases hstep
                            have hin' : inAnyRangeSpanB (0x10000#64 + BitVec.ofNat 64 8) 8 writable = true :=
                              inWritable_ctx (Or.inr (Or.inl rfl))
                            have hw := hwriteCtx 8 fs.regs.rax (Or.inr (Or.inl rfl))
                            refine ⟨_, by simp only [haddr, hin', ↓reduceIte, hm.regs_eq .rax, UnivParserRegs.get, hpc]; rfl, ?_⟩
                            exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
                              hm.rbp_eq, hm.rsp_eq, hm.flags_eq, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
                              hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1,
                              by simpa using hw.2.2.2.2.2.2.2.2.1, by simpa using hw.2.2.2.2.2.2.2.2.2.1,
                              by simpa using hw.2.2.2.2.2.2.2.2.2.2.1, by simpa using hw.2.2.2.2.2.2.2.2.2.2.2.1,
                              hw.2.2.2.2.2.2.2.2.2.2.2.2⟩
                          · simp only [UInt8.toNat_ofNat] at hstep haddr; cases hstep
                            have hin' : inAnyRangeSpanB (0x10000#64 + BitVec.ofNat 64 16) 8 writable = true :=
                              inWritable_ctx (Or.inr (Or.inr (Or.inl rfl)))
                            have hw := hwriteCtx 16 fs.regs.rax (Or.inr (Or.inr (Or.inl rfl)))
                            refine ⟨_, by simp only [haddr, hin', ↓reduceIte, hm.regs_eq .rax, UnivParserRegs.get, hpc]; rfl, ?_⟩
                            exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
                              hm.rbp_eq, hm.rsp_eq, hm.flags_eq, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
                              hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1,
                              by simpa using hw.2.2.2.2.2.2.2.2.1, by simpa using hw.2.2.2.2.2.2.2.2.2.1,
                              by simpa using hw.2.2.2.2.2.2.2.2.2.2.1, by simpa using hw.2.2.2.2.2.2.2.2.2.2.2.1,
                              hw.2.2.2.2.2.2.2.2.2.2.2.2⟩
                          · simp only [UInt8.toNat_ofNat] at hstep haddr; cases hstep
                            have hin' : inAnyRangeSpanB (0x10000#64 + BitVec.ofNat 64 24) 8 writable = true :=
                              inWritable_ctx (Or.inr (Or.inr (Or.inr rfl)))
                            have hw := hwriteCtx 24 fs.regs.rax (Or.inr (Or.inr (Or.inr rfl)))
                            refine ⟨_, by simp only [haddr, hin', ↓reduceIte, hm.regs_eq .rax, UnivParserRegs.get, hpc]; rfl, ?_⟩
                            exact ⟨rfl, hm.live, hm.retPc_zero, hm.depth_eq, hm.peak_eq, hm.regs_eq,
                              hm.rbp_eq, hm.rsp_eq, hm.flags_eq, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
                              hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1,
                              by simpa using hw.2.2.2.2.2.2.2.2.1, by simpa using hw.2.2.2.2.2.2.2.2.2.1,
                              by simpa using hw.2.2.2.2.2.2.2.2.2.2.1, by simpa using hw.2.2.2.2.2.2.2.2.2.2.2.1,
                              hw.2.2.2.2.2.2.2.2.2.2.2.2⟩
                        · cases hstep
                      · cases hdec
                  · cases hdec

/-! ### Linear-Scan Block Validator (`checkUnivBlocks`) & `runUnivBlock_sound` -/

/-- Check that every instruction in a contiguous straight-line block matches `decodeUnivAt`
starting from byte suffix `cs` at `pc`, returning the remaining suffix and ending PC. -/
def checkStraightAux (localsSize : Nat) :
    Nat → List UInt8 → List UnivParserInst → Option (Nat × List UInt8)
  | pc, cs, [] => some (pc, cs)
  | pc, cs, ui :: rest =>
    if decodeUnivAt localsSize pc cs == some ui then
      checkStraightAux localsSize (pc + ui.byteLen) (cs.drop ui.byteLen) rest
    else none

/-- Every instruction in `blk` is valid in `p.code` starting sequentially from `pc`. -/
def UnivBlockValid (p : Parser) : Nat → List UnivParserInst → Prop
  | _, [] => True
  | pc, ui :: rest =>
    decodeUnivAt (parserLocalsSize p) pc (p.code.drop pc) = some ui ∧
    UnivBlockValid p (pc + ui.byteLen) rest

theorem checkStraightAux_sound (p : Parser) :
    ∀ (blk : List UnivParserInst) (pc : Nat) (cs : List UInt8) (res : Nat × List UInt8),
      cs = p.code.drop pc →
      checkStraightAux (parserLocalsSize p) pc cs blk = some res →
      UnivBlockValid p pc blk ∧ res = (pc + (blk.map UnivParserInst.byteLen).sum, p.code.drop (pc + (blk.map UnivParserInst.byteLen).sum))
  | [], pc, cs, res, hcs, hchk => by
    simp only [checkStraightAux, Option.some.injEq] at hchk
    subst hchk
    exact ⟨trivial, by simp [hcs]⟩
  | ui :: rest, pc, cs, res, hcs, hchk => by
    simp only [checkStraightAux] at hchk
    split at hchk
    · rename_i heq
      simp only [beq_iff_eq] at heq
      have hcs' : cs.drop ui.byteLen = p.code.drop (pc + ui.byteLen) := by
        rw [hcs, List.drop_drop, Nat.add_comm]
      obtain ⟨hv, hres⟩ := checkStraightAux_sound p rest (pc + ui.byteLen) (cs.drop ui.byteLen) res hcs' hchk
      refine ⟨⟨by rw [← hcs]; exact heq, hv⟩, ?_⟩
      simpa [List.map_cons, List.sum_cons, Nat.add_assoc] using hres
    · cases hchk

/-- Straight-line (non-branching except possibly the last instruction) block soundness. -/
def isNonBranching : UnivParserInst → Bool
  | .jmp _ _ | .jcc _ _ _ => false
  | _ => true

private theorem fastStep_pc_nonBranch {localsSize : Nat} {rd : Nat → UInt8} {len : Nat}
    {ui : UnivParserInst} {fs fs' : UnivParserFrame}
    (hnb : isNonBranching ui = true)
    (hs : fastStep localsSize rd len ui fs = some fs') :
    fs'.pc = fs.pc + ui.byteLen := by
  cases ui with
  | jmp _ _ | jcc _ _ _ => simp [isNonBranching] at hnb
  | movRR _ _ _ | movImm _ _ _ | xorZero _ _ | aluRR _ _ _ _ | aluRI _ _ _ _
  | shiftImm _ _ _ _ | incReg _ _ | movzxAl _ _ | loadSpill _ _ _
  | storeSpill _ _ _ | cmpStack _ _ _ | loadU8Idx _ _ _ _ | loadU8RdiDisp _ _ _ =>
    simp only [fastStep] at hs
    split at hs <;> cases hs
    rfl
  | cmpRR _ _ _ | cmpRI _ _ _ | testSelf _ _ | setccAl _ _ =>
    simp only [fastStep] at hs
    cases hs
    rfl
  | storeCtx disp _ =>
    simp only [fastStep] at hs
    split at hs
    · split at hs <;> cases hs <;> rfl
    · cases hs

theorem runUnivBlock_sound {p : Parser} {op : BitVec 64} {input : List UInt8}
    (hLen : input.length ≤ 4097) :
    ∀ (blk : List UnivParserInst) (fs0 fs1 : UnivParserFrame) (s0 : RALinkedState),
      UnivBlockValid p fs0.pc blk →
      (∀ ui ∈ blk.dropLast, isNonBranching ui = true) →
      UnivParserStateMatches p input fs0 s0 →
      runUnivBlock (parserLocalsSize p) (fun i => input.getD i 0) input.length blk fs0 = some fs1 →
      ∃ s1, UnivParserPath p (entry op input).readable blk.length s0 s1 ∧
            UnivParserStateMatches p input fs1 s1
  | [], fs0, fs1, s0, _, _, hm, hrun => by
    simp only [runUnivBlock, Option.some.injEq] at hrun
    subst hrun
    exact ⟨s0, .refl, hm⟩
  | ui :: rest, fs0, fs1, s0, hval, hnb, hm, hrun => by
    simp only [runUnivBlock] at hrun
    cases hst : fastStep (parserLocalsSize p) (fun i => input.getD i 0) input.length ui fs0 with
    | none => rw [hst] at hrun; cases hrun
    | some fs' =>
      rw [hst] at hrun
      obtain ⟨s', hstep, hm'⟩ := fastStep_sound hLen hval.1 hm hst
      cases rest with
      | nil =>
        simp only [runUnivBlock, Option.some.injEq] at hrun
        subst hrun
        exact ⟨s', .cons hm.live hstep .refl, hm'⟩
      | cons ui2 rest2 =>
        have hnb1 : isNonBranching ui = true := hnb ui (by simp [List.dropLast])
        have hpc' : fs'.pc = fs0.pc + ui.byteLen := fastStep_pc_nonBranch hnb1 hst
        have hval' : UnivBlockValid p fs'.pc (ui2 :: rest2) := by rw [hpc']; exact hval.2
        have hnb' : ∀ u ∈ (ui2 :: rest2).dropLast, isNonBranching u = true := by
          intro u hu; exact hnb u (by simp [List.dropLast, hu])
        obtain ⟨s1, hpath, hm1⟩ := runUnivBlock_sound hLen (ui2 :: rest2) fs' fs1 s' hval' hnb' hm' hrun
        exact ⟨s1, .cons hm.live hstep hpath, hm1⟩

/-- Verify a contiguous sequence of basic blocks in one linear pass over `p.code`. -/
def checkBlockListAux (localsSize : Nat) :
    Nat → List UInt8 → List (Nat × List UnivParserInst) → Bool
  | _, _, [] => true
  | curPc, cs, (blkPc, blk) :: rest =>
    if curPc == blkPc then
      match checkStraightAux localsSize curPc cs blk with
      | some (nextPc, cs') => checkBlockListAux localsSize nextPc cs' rest
      | none => false
    else false

theorem checkBlockListAux_sound (p : Parser) :
    ∀ (blks : List (Nat × List UnivParserInst)) (curPc : Nat) (cs : List UInt8),
      cs = p.code.drop curPc →
      checkBlockListAux (parserLocalsSize p) curPc cs blks = true →
      ∀ pc blk, (pc, blk) ∈ blks → UnivBlockValid p pc blk
  | [], _, _, _, _, _, _, hmem => by cases hmem
  | (blkPc, blk) :: rest, curPc, cs, hcs, hchk, pc, b, hmem => by
    simp only [checkBlockListAux] at hchk
    split at hchk
    · rename_i heq
      simp only [beq_iff_eq] at heq
      subst heq
      cases hst : checkStraightAux (parserLocalsSize p) curPc cs blk with
      | none => rw [hst] at hchk; cases hchk
      | some res =>
        rw [hst] at hchk
        obtain ⟨hval, hres⟩ := checkStraightAux_sound p blk curPc cs res hcs hst
        rcases List.mem_cons.mp hmem with hhead | htail
        · cases hhead; exact hval
        · rcases res with ⟨nextPc, cs'⟩
          cases hres
          exact checkBlockListAux_sound p rest (curPc + (blk.map UnivParserInst.byteLen).sum)
            (p.code.drop (curPc + (blk.map UnivParserInst.byteLen).sum)) rfl hchk pc b htail
    · cases hchk

/-- Execute a concrete sequence of basic blocks identified by index into `allBlks`. -/
def runUnivIdxSeq (localsSize : Nat) (allBlks : List (Nat × List UnivParserInst))
    (rd : Nat → UInt8) (len : Nat) :
    List Nat → UnivParserFrame → Option (Nat × UnivParserFrame)
  | [], fs => some (0, fs)
  | idx :: rest, fs =>
    match allBlks[idx]? with
    | some (pc, blk) =>
      if fs.pc == pc then
        match runUnivBlock localsSize rd len blk fs with
        | some fs' =>
          match runUnivIdxSeq localsSize allBlks rd len rest fs' with
          | some (n, fs'') => some (blk.length + n, fs'')
          | none => none
        | none => none
      else none
    | none => none

theorem runUnivIdxSeq_sound {p : Parser} {op : BitVec 64} {input : List UInt8}
    (hLen : input.length ≤ 4097)
    (allBlks : List (Nat × List UnivParserInst))
    (hallVal : ∀ pc blk, (pc, blk) ∈ allBlks → UnivBlockValid p pc blk)
    (hallNb : allBlks.all (fun x => x.2.dropLast.all isNonBranching) = true) :
    ∀ (idxs : List Nat) (fs0 fs1 : UnivParserFrame) (n : Nat) (s0 : RALinkedState),
      UnivParserStateMatches p input fs0 s0 →
      runUnivIdxSeq (parserLocalsSize p) allBlks (fun i => input.getD i 0) input.length idxs fs0 = some (n, fs1) →
      ∃ s1, UnivParserPath p (entry op input).readable n s0 s1 ∧
            UnivParserStateMatches p input fs1 s1
  | [], fs0, fs1, n, s0, hm, hrun => by
    simp only [runUnivIdxSeq, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨s0, .refl, hm⟩
  | idx :: rest, fs0, fs1, n, s0, hm, hrun => by
    simp only [runUnivIdxSeq] at hrun
    cases hget : allBlks[idx]? with
    | none => rw [hget] at hrun; cases hrun
    | some pair =>
      rw [hget] at hrun
      rcases pair with ⟨pc, blk⟩
      dsimp only at hrun
      split at hrun
      · rename_i hpc
        simp only [beq_iff_eq] at hpc
        cases hblk : runUnivBlock (parserLocalsSize p) (fun i => input.getD i 0) input.length blk fs0 with
        | none => rw [hblk] at hrun; cases hrun
        | some fs' =>
          rw [hblk] at hrun
          dsimp only at hrun
          cases hrest : runUnivIdxSeq (parserLocalsSize p) allBlks (fun i => input.getD i 0) input.length rest fs' with
          | none => rw [hrest] at hrun; cases hrun
          | some pair2 =>
            rw [hrest] at hrun
            rcases pair2 with ⟨n2, fs2⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            have hmem : (pc, blk) ∈ allBlks := List.mem_of_getElem? hget
            have hval : UnivBlockValid p fs0.pc blk := by rw [hpc]; exact hallVal pc blk hmem
            have hnbAll : blk.dropLast.all isNonBranching = true :=
              List.all_eq_true.mp hallNb (pc, blk) hmem
            have hnb : ∀ ui ∈ blk.dropLast, isNonBranching ui = true :=
              fun ui hui => List.all_eq_true.mp hnbAll ui hui
            obtain ⟨s', hp1, hm'⟩ := runUnivBlock_sound hLen blk fs0 fs' s0 hval hnb hm hblk
            obtain ⟨s1, hp2, hm1⟩ := runUnivIdxSeq_sound hLen allBlks hallVal hallNb rest fs' fs2 n2 s' hm' hrest
            exact ⟨s1, univPath_trans hp1 hp2, hm1⟩
      · cases hrun

/-! ============================================================================
    SECTION 2: Unified Prologue & Epilogue Soundness (Arbitrary `stack : Mem`)
    ============================================================================ -/

def parserBodyStartPc : Parser → Nat
  | .http => 0x14
  | .dns  => 0x11

def parserEpiStartPc : Parser → Nat
  | .http => 0xe50
  | .dns  => 0x48d

/-- Initial abstract frame immediately after the 8-instruction System V prologue. -/
def initUnivFrame (p : Parser) (op : BitVec 64) (input : List UInt8) (stack : Mem) : UnivParserFrame where
  pc := parserBodyStartPc p
  regs := {
    rax := 0xa5#64, rcx := BitVec.ofNat 64 input.length, rdx := op, rbx := 1#64,
    rsp := 0x80008#64 - BitVec.ofNat 64 p.stack, rbp := 0x7ffd8#64,
    rsi := 0x20000#64, rdi := 0x10000#64,
    r8 := 3#64, r9 := 4#64, r10 := 5#64, r11 := 6#64,
    r12 := 7#64, r13 := 8#64, r14 := 9#64, r15 := 10#64
  }
  flags := { zf := false, cf := false, sf := false, of_ := false }
  slots := fun d => readMem64Le (mkUnifiedMem 0x80008#64 p.stack (entry op input).mem0 stack 0x90000#64)
                      (0x7ffd8#64 - BitVec.ofNat 64 d)
  ctx0 := 0xaaaaaaaaaaaaaaaa#64
  ctx1 := 0xaaaaaaaaaaaaaaaa#64
  ctx2 := 0xaaaaaaaaaaaaaaaa#64
  ctx3 := 0xaaaaaaaaaaaaaaaa#64

private theorem prologue_decode_dns :
    decodeLinkedAt dnsShippedBytes 0 = some (.base (.pushReg .rbx), 1) ∧
    decodeLinkedAt dnsShippedBytes 1 = some (.base (.pushReg .r12), 3) ∧
    decodeLinkedAt dnsShippedBytes 3 = some (.base (.pushReg .r13), 5) ∧
    decodeLinkedAt dnsShippedBytes 5 = some (.base (.pushReg .r14), 7) ∧
    decodeLinkedAt dnsShippedBytes 7 = some (.base (.pushReg .r15), 9) ∧
    decodeLinkedAt dnsShippedBytes 9 = some (.base (.pushReg .rbp), 10) ∧
    decodeLinkedAt dnsShippedBytes 10 = some (.base (.movRR .rbp .rsp), 13) ∧
    decodeLinkedAt dnsShippedBytes 13 = some (.base (.aluRI8 .sub .rsp 0x70#8), 17) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem prologue_decode_http :
    decodeLinkedAt http1ShippedBytes 0 = some (.base (.pushReg .rbx), 1) ∧
    decodeLinkedAt http1ShippedBytes 1 = some (.base (.pushReg .r12), 3) ∧
    decodeLinkedAt http1ShippedBytes 3 = some (.base (.pushReg .r13), 5) ∧
    decodeLinkedAt http1ShippedBytes 5 = some (.base (.pushReg .r14), 7) ∧
    decodeLinkedAt http1ShippedBytes 7 = some (.base (.pushReg .r15), 9) ∧
    decodeLinkedAt http1ShippedBytes 9 = some (.base (.pushReg .rbp), 10) ∧
    decodeLinkedAt http1ShippedBytes 10 = some (.base (.movRR .rbp .rsp), 13) ∧
    decodeLinkedAt http1ShippedBytes 13 = some (.base (.aluRI32 .sub .rsp 0x130#32), 20) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem decodeLinkedAt_shift {code tail : List UInt8} {base off : Nat}
    (hd : code.drop base = tail) :
    decodeLinkedAt code (base + off) =
      match decodeLinkedPrefix (tail.drop off) with
      | some (inst, len) => some (inst, base + off + len)
      | none => none := by
  unfold decodeLinkedAt
  rw [← hd, List.drop_drop, Nat.add_comm]
  rfl

private def dropN64 {α : Type} : Nat → List α → List α
  | 0, l => l
  | n + 1, l => dropN64 n (l.drop 64)

private theorem dropN64_eq {α : Type} : ∀ (n : Nat) (l : List α), dropN64 n l = l.drop (64 * n)
  | 0, l => by simp [dropN64]
  | n + 1, l => by
    rw [dropN64, dropN64_eq n (l.drop 64), List.drop_drop]
    congr 1; omega

private theorem drop_via_dropN64 {α : Type} (n r : Nat) (l tail : List α)
    (h : (dropN64 n l).drop r = tail) : l.drop (64 * n + r) = tail := by
  rw [← h, dropN64_eq, List.drop_drop, Nat.add_comm]

private theorem epilogue_decode_dns :
    decodeLinkedAt dnsShippedBytes 0x48d = some (.base (.aluRI8 .add .rsp 0x70#8), 0x491) ∧
    decodeLinkedAt dnsShippedBytes 0x491 = some (.base (.popReg .rbp), 0x492) ∧
    decodeLinkedAt dnsShippedBytes 0x492 = some (.base (.popReg .r15), 0x494) ∧
    decodeLinkedAt dnsShippedBytes 0x494 = some (.base (.popReg .r14), 0x496) ∧
    decodeLinkedAt dnsShippedBytes 0x496 = some (.base (.popReg .r13), 0x498) ∧
    decodeLinkedAt dnsShippedBytes 0x498 = some (.base (.popReg .r12), 0x49a) ∧
    decodeLinkedAt dnsShippedBytes 0x49a = some (.base (.popReg .rbx), 0x49b) ∧
    decodeLinkedAt dnsShippedBytes 0x49b = some (.base .ret, 0x49c) := by
  have hd : dnsShippedBytes.drop 0x48d =
      [0x48, 0x83, 0xc4, 0x70, 0x5d, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3] :=
    drop_via_dropN64 18 13 dnsShippedBytes _ rfl
  exact ⟨
    (decodeLinkedAt_shift (off := 0) hd).trans rfl,
    (decodeLinkedAt_shift (off := 4) hd).trans rfl,
    (decodeLinkedAt_shift (off := 5) hd).trans rfl,
    (decodeLinkedAt_shift (off := 7) hd).trans rfl,
    (decodeLinkedAt_shift (off := 9) hd).trans rfl,
    (decodeLinkedAt_shift (off := 11) hd).trans rfl,
    (decodeLinkedAt_shift (off := 13) hd).trans rfl,
    (decodeLinkedAt_shift (off := 14) hd).trans rfl⟩

private theorem epilogue_decode_http :
    decodeLinkedAt http1ShippedBytes 0xe50 = some (.base (.aluRI32 .add .rsp 0x130#32), 0xe57) ∧
    decodeLinkedAt http1ShippedBytes 0xe57 = some (.base (.popReg .rbp), 0xe58) ∧
    decodeLinkedAt http1ShippedBytes 0xe58 = some (.base (.popReg .r15), 0xe5a) ∧
    decodeLinkedAt http1ShippedBytes 0xe5a = some (.base (.popReg .r14), 0xe5c) ∧
    decodeLinkedAt http1ShippedBytes 0xe5c = some (.base (.popReg .r13), 0xe5e) ∧
    decodeLinkedAt http1ShippedBytes 0xe5e = some (.base (.popReg .r12), 0xe60) ∧
    decodeLinkedAt http1ShippedBytes 0xe60 = some (.base (.popReg .rbx), 0xe61) ∧
    decodeLinkedAt http1ShippedBytes 0xe61 = some (.base .ret, 0xe62) := by
  have hd : http1ShippedBytes.drop 0xe50 =
      [0x48, 0x81, 0xc4, 0x30, 0x01, 0x00, 0x00, 0x5d, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3] :=
    drop_via_dropN64 57 16 http1ShippedBytes _ rfl
  exact ⟨
    (decodeLinkedAt_shift (off := 0) hd).trans rfl,
    (decodeLinkedAt_shift (off := 7) hd).trans rfl,
    (decodeLinkedAt_shift (off := 8) hd).trans rfl,
    (decodeLinkedAt_shift (off := 10) hd).trans rfl,
    (decodeLinkedAt_shift (off := 12) hd).trans rfl,
    (decodeLinkedAt_shift (off := 14) hd).trans rfl,
    (decodeLinkedAt_shift (off := 16) hd).trans rfl,
    (decodeLinkedAt_shift (off := 17) hd).trans rfl⟩

private theorem mem0_ctx_canary (op : BitVec 64) (input : List UInt8) (hLen : input.length ≤ 4097)
    (a : BitVec 64) (ha1 : 0x10000 ≤ a.toNat) (ha2 : a.toNat < 0x10020) :
    (entry op input).mem0 a = 0xaa := by
  simp only [entry]
  have hsub : (a - 0x20000#64).toNat ≥ 2 ^ 64 - 0x10000 := by
    rw [BitVec.toNat_sub]
    change (2 ^ 64 - 0x20000 + a.toNat) % 2 ^ 64 ≥ _
    omega
  have hge : input.length ≤ (a - 0x20000#64).toNat := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]

private theorem mem0_input_byte (op : BitVec 64) (input : List UInt8) (hLen : input.length ≤ 4097)
    (k : Nat) (hk : k < input.length) :
    (entry op input).mem0 (0x20000#64 + BitVec.ofNat 64 k) = input.getD k 0 := by
  simp only [entry]
  have hsub : (0x20000#64 + BitVec.ofNat 64 k - 0x20000#64 : BitVec 64) = BitVec.ofNat 64 k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub]
  have hkt : (BitVec.ofNat 64 k).toNat = k := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)
  rw [hkt]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

private theorem mkUnifiedMem_outside_parser (p : Parser) (op : BitVec 64) (input : List UInt8)
    (stack : Mem) (a : BitVec 64) (ha : a.toNat < 0x7fea8) :
    mkUnifiedMem 0x80008#64 p.stack (entry op input).mem0 stack 0x90000#64 a = (entry op input).mem0 a := by
  apply X86_64RegAllocLinkedSem.mkUnifiedMem_outside
  · cases p <;> decide
  intro h
  simp only [X86_64RegAllocLinkedSem.inStackRegion, X86_64RegAllocLinkedSem.inAddrRange] at h
  rcases h with ⟨off, hoff, ha_eq⟩
  have hnat := congrArg BitVec.toNat ha_eq
  cases p with
  | dns =>
    simp only [Parser.stack] at hoff hnat
    have hbase : (0x80008#64 - BitVec.ofNat 64 160).toNat = 0x7ff68 := by decide
    rw [BitVec.toNat_add, hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)] at hnat
    omega
  | http =>
    simp only [Parser.stack] at hoff hnat
    have hbase : (0x80008#64 - BitVec.ofNat 64 352).toNat = 0x7fea8 := by decide
    rw [BitVec.toNat_add, hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)] at hnat
    omega

private theorem readMem64Le_canary_word {m : Mem} {base : BitVec 64}
    (h : ∀ k : Nat, k < 8 → m (base + BitVec.ofNat 64 k) = 0xaa) :
    readMem64Le m base = 0xaaaaaaaaaaaaaaaa#64 := by
  unfold readMem64Le; dsimp only
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]
  rfl

/-- Executing the 8-instruction prologue of either parser from `mkInitialRAState` reaches
`initUnivFrame` with `UnivParserStateMatches` holding for arbitrary `stack : Mem`. -/
theorem parser_prologue_sound (p : Parser) (op : BitVec 64) (input : List UInt8)
    (stack : Mem) (hLen : input.length ≤ 4097) :
    ∃ s1, UnivParserPath p (entry op input).readable 8
            (mkInitialRAState (entry op input) p.stack stack) s1 ∧
          UnivParserStateMatches p input (initUnivFrame p op input stack) s1 := by
  let m0 := mkUnifiedMem 0x80008#64 p.stack (entry op input).mem0 stack 0x90000#64
  -- Memory after the 6 prologue pushes
  let m1 := writeMem64Le m0 0x80000#64 1#64
  let m2 := writeMem64Le m1 0x7fff8#64 7#64
  let m3 := writeMem64Le m2 0x7fff0#64 8#64
  let m4 := writeMem64Le m3 0x7ffe8#64 9#64
  let m5 := writeMem64Le m4 0x7ffe0#64 10#64
  let m6 := writeMem64Le m5 0x7ffd8#64 2#64
  -- Verify m6 preserves every address outside [0x7ffd8, 0x80008)
  have hm6_out : ∀ a : BitVec 64, a.toNat < 0x7ffd8 ∨ 0x80008 ≤ a.toNat → m6 a = m0 a := by
    intro a ha
    have hstep : ∀ (m : Mem) (base val : BitVec 64),
        0x7ffd8 ≤ base.toNat → base.toNat + 8 ≤ 0x80008 →
        writeMem64Le m base val a = m a := by
      intro m base val hb1 hb2
      apply writeMem64Le_outside
      intro k hk heq
      have hkt : (base + BitVec.ofNat 64 k).toNat = base.toNat + k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
        exact Nat.mod_eq_of_lt (show base.toNat + k < 2 ^ 64 by omega)
      have := congrArg BitVec.toNat heq
      omega
    dsimp only [m6, m5, m4, m3, m2, m1]
    rw [hstep _ 0x7ffd8#64 2#64 (by decide) (by decide)]
    rw [hstep _ 0x7ffe0#64 10#64 (by decide) (by decide)]
    rw [hstep _ 0x7ffe8#64 9#64 (by decide) (by decide)]
    rw [hstep _ 0x7fff0#64 8#64 (by decide) (by decide)]
    rw [hstep _ 0x7fff8#64 7#64 (by decide) (by decide)]
    rw [hstep _ 0x80000#64 1#64 (by decide) (by decide)]
  -- Saved register reads on m6
  have hs_rbp : readMem64Le m6 0x7ffd8#64 = 2#64 := readMem64Le_writeMem64Le_eq m5 0x7ffd8#64 2#64
  have hs_r15 : readMem64Le m6 0x7ffe0#64 = 10#64 := by
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]
    exact readMem64Le_writeMem64Le_eq m4 0x7ffe0#64 10#64
  have hs_r14 : readMem64Le m6 0x7ffe8#64 = 9#64 := by
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]
    exact readMem64Le_writeMem64Le_eq m3 0x7ffe8#64 9#64
  have hs_r13 : readMem64Le m6 0x7fff0#64 = 8#64 := by
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]
    exact readMem64Le_writeMem64Le_eq m2 0x7fff0#64 8#64
  have hs_r12 : readMem64Le m6 0x7fff8#64 = 7#64 := by
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]
    exact readMem64Le_writeMem64Le_eq m1 0x7fff8#64 7#64
  have hs_rbx : readMem64Le m6 0x80000#64 = 1#64 := by
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ (rangesDisjoint_of_toNat (by decide) (by decide) (by right; decide))]
    exact readMem64Le_writeMem64Le_eq m0 0x80000#64 1#64
  have hs_ret : readMem64Le m6 0x80008#64 = 0x90000#64 := by
    have hcongr : readMem64Le m6 0x80008#64 = readMem64Le m0 0x80008#64 := by
      apply readMem64Le_congr
      intro k hk
      apply hm6_out; right
      have hkt : (0x80008#64 + BitVec.ofNat 64 k).toNat = 0x80008 + k := by
        rw [BitVec.toNat_add]
        have hbase : (0x80008#64).toNat = 0x80008 := rfl
        rw [hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
        exact Nat.mod_eq_of_lt (show 0x80008 + k < 2 ^ 64 by omega)
      omega
    rw [hcongr]
    exact X86_64RegAllocLinkedSem.mkUnifiedMem_retAddr 0x80008#64 p.stack (by cases p <;> decide)
      (entry op input).mem0 stack 0x90000#64
  have hlocals : ∀ d : Nat, 8 ≤ d → d ≤ parserLocalsSize p → d % 8 = 0 →
      readMem64Le m6 (0x7ffd8#64 - BitVec.ofNat 64 d) = readMem64Le m0 (0x7ffd8#64 - BitVec.ofNat 64 d) := by
    intro d hd1 hd2 _
    have hp := parser_localsSize_le p
    have hlat := localAddr_toNat (by omega : d ≤ 304)
    apply readMem64Le_congr
    intro k hk
    apply hm6_out; left
    rw [BitVec.toNat_add, hlat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 0x7ffd8 - d + k < 2 ^ 64 by omega)]
    omega
  have hctx_word : ∀ base : BitVec 64, 0x10000 ≤ base.toNat → base.toNat + 8 ≤ 0x10020 →
      readMem64Le m6 base = 0xaaaaaaaaaaaaaaaa#64 := by
    intro base hb1 hb2
    apply readMem64Le_canary_word
    intro k hk
    have hkt : (base + BitVec.ofNat 64 k).toNat = base.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
      exact Nat.mod_eq_of_lt (show base.toNat + k < 2 ^ 64 by omega)
    rw [hm6_out _ (Or.inl (by omega))]
    dsimp only [m0]
    rw [mkUnifiedMem_outside_parser p op input stack _ (by omega)]
    exact mem0_ctx_canary op input hLen _ (by omega) (by omega)
  have hinput : ∀ k : Nat, k < input.length → m6 (0x20000#64 + BitVec.ofNat 64 k) = input.getD k 0 := by
    intro k hk
    have hkt : (0x20000#64 + BitVec.ofNat 64 k).toNat = 0x20000 + k := by
      rw [BitVec.toNat_add]; change (0x20000 + (BitVec.ofNat 64 k).toNat) % 2 ^ 64 = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
      exact Nat.mod_eq_of_lt (show 0x20000 + k < 2 ^ 64 by omega)
    rw [hm6_out _ (Or.inl (by omega))]
    dsimp only [m0]
    rw [mkUnifiedMem_outside_parser p op input stack _ (by omega)]
    exact mem0_input_byte op input hLen k hk
  let s0 := mkInitialRAState (entry op input) p.stack stack
  let r0 := s0.regs
  let r1 := updateReg r0 .rsp 0x80000#64
  let r2 := updateReg r1 .rsp 0x7fff8#64
  let r3 := updateReg r2 .rsp 0x7fff0#64
  let r4 := updateReg r3 .rsp 0x7ffe8#64
  let r5 := updateReg r4 .rsp 0x7ffe0#64
  let r6 := updateReg r5 .rsp 0x7ffd8#64
  let r7 := updateReg r6 .rbp 0x7ffd8#64
  have hr0_rsp : s0.regs .rsp = 0x80008#64 := rfl
  have hr0_rbx : s0.regs .rbx = 1#64 := rfl
  have hr1_rsp : r1 .rsp = 0x80000#64 := rfl
  have hr1_r12 : r1 .r12 = 7#64 := rfl
  have hr2_rsp : r2 .rsp = 0x7fff8#64 := rfl
  have hr2_r13 : r2 .r13 = 8#64 := rfl
  have hr3_rsp : r3 .rsp = 0x7fff0#64 := rfl
  have hr3_r14 : r3 .r14 = 9#64 := rfl
  have hr4_rsp : r4 .rsp = 0x7ffe8#64 := rfl
  have hr4_r15 : r4 .r15 = 10#64 := rfl
  have hr5_rsp : r5 .rsp = 0x7ffe0#64 := rfl
  have hr5_rbp : r5 .rbp = 2#64 := rfl
  have hr6_rsp : r6 .rsp = 0x7ffd8#64 := rfl
  have hr7_rsp : r7 .rsp = 0x7ffd8#64 := rfl
  let s1 : RALinkedState := { s0 with regs := r1, mem := m1, pc := 1, stackDepth := 8, peakStack := 8 }
  let s2 : RALinkedState := { s0 with regs := r2, mem := m2, pc := 3, stackDepth := 16, peakStack := 16 }
  let s3 : RALinkedState := { s0 with regs := r3, mem := m3, pc := 5, stackDepth := 24, peakStack := 24 }
  let s4 : RALinkedState := { s0 with regs := r4, mem := m4, pc := 7, stackDepth := 32, peakStack := 32 }
  let s5 : RALinkedState := { s0 with regs := r5, mem := m5, pc := 9, stackDepth := 40, peakStack := 40 }
  let s6 : RALinkedState := { s0 with regs := r6, mem := m6, pc := 10, stackDepth := 48, peakStack := 48 }
  let s7 : RALinkedState := { s0 with regs := r7, mem := m6, pc := 13, stackDepth := 48, peakStack := 48 }
  cases p with
  | dns =>
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := prologue_decode_dns
    let r8 := updateReg r7 .rsp 0x7ff68#64
    let s8 : RALinkedState := { s0 with regs := r8, mem := m6, pc := 17, stackDepth := 160, peakStack := 160 }
    have h0_pc : s0.pc = 0 := rfl
    have h0 : step .dns (entry op input).readable s0 = some s1 := by
      simp only [step, Parser.code, h0_pc, d0, stepRANonCall, hr0_rsp, hr0_rbx]; rfl
    have h1 : step .dns (entry op input).readable s1 = some s2 := by
      simp only [step, Parser.code, s1, d1, stepRANonCall, hr1_rsp, hr1_r12]; rfl
    have h2 : step .dns (entry op input).readable s2 = some s3 := by
      simp only [step, Parser.code, s2, d2, stepRANonCall, hr2_rsp, hr2_r13]; rfl
    have h3 : step .dns (entry op input).readable s3 = some s4 := by
      simp only [step, Parser.code, s3, d3, stepRANonCall, hr3_rsp, hr3_r14]; rfl
    have h4 : step .dns (entry op input).readable s4 = some s5 := by
      simp only [step, Parser.code, s4, d4, stepRANonCall, hr4_rsp, hr4_r15]; rfl
    have h5 : step .dns (entry op input).readable s5 = some s6 := by
      simp only [step, Parser.code, s5, d5, stepRANonCall, hr5_rsp, hr5_rbp]; rfl
    have h6 : step .dns (entry op input).readable s6 = some s7 := by
      simp only [step, Parser.code, s6, d6, stepRANonCall, hr6_rsp]; rfl
    have h7 : step .dns (entry op input).readable s7 = some s8 := by
      simp only [step, Parser.code, s7, d7, stepRANonCall, hr7_rsp, evalAluOp]; rfl
    refine ⟨s8, .cons rfl h0 (.cons rfl h1 (.cons rfl h2 (.cons rfl h3
      (.cons rfl h4 (.cons rfl h5 (.cons rfl h6 (.cons rfl h7 .refl))))))), ?_⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl,
      hs_rbp, hs_r15, hs_r14, hs_r13, hs_r12, hs_rbx, hs_ret, hlocals,
      hctx_word 0x10000#64 (by decide) (by decide),
      hctx_word 0x10008#64 (by decide) (by decide),
      hctx_word 0x10010#64 (by decide) (by decide),
      hctx_word 0x10018#64 (by decide) (by decide), hinput⟩
    intro r; cases r <;> rfl
  | http =>
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := prologue_decode_http
    let r8 := updateReg r7 .rsp 0x7fea8#64
    let s8 : RALinkedState := { s0 with regs := r8, mem := m6, pc := 20, stackDepth := 352, peakStack := 352 }
    have h0_pc : s0.pc = 0 := rfl
    have h0 : step .http (entry op input).readable s0 = some s1 := by
      simp only [step, Parser.code, h0_pc, d0, stepRANonCall, hr0_rsp, hr0_rbx]; rfl
    have h1 : step .http (entry op input).readable s1 = some s2 := by
      simp only [step, Parser.code, s1, d1, stepRANonCall, hr1_rsp, hr1_r12]; rfl
    have h2 : step .http (entry op input).readable s2 = some s3 := by
      simp only [step, Parser.code, s2, d2, stepRANonCall, hr2_rsp, hr2_r13]; rfl
    have h3 : step .http (entry op input).readable s3 = some s4 := by
      simp only [step, Parser.code, s3, d3, stepRANonCall, hr3_rsp, hr3_r14]; rfl
    have h4 : step .http (entry op input).readable s4 = some s5 := by
      simp only [step, Parser.code, s4, d4, stepRANonCall, hr4_rsp, hr4_r15]; rfl
    have h5 : step .http (entry op input).readable s5 = some s6 := by
      simp only [step, Parser.code, s5, d5, stepRANonCall, hr5_rsp, hr5_rbp]; rfl
    have h6 : step .http (entry op input).readable s6 = some s7 := by
      simp only [step, Parser.code, s6, d6, stepRANonCall, hr6_rsp]; rfl
    have h7 : step .http (entry op input).readable s7 = some s8 := by
      simp only [step, Parser.code, s7, d7, stepRANonCall, hr7_rsp, evalAluOp]; rfl
    refine ⟨s8, .cons rfl h0 (.cons rfl h1 (.cons rfl h2 (.cons rfl h3
      (.cons rfl h4 (.cons rfl h5 (.cons rfl h6 (.cons rfl h7 .refl))))))), ?_⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl,
      hs_rbp, hs_r15, hs_r14, hs_r13, hs_r12, hs_rbx, hs_ret, hlocals,
      hctx_word 0x10000#64 (by decide) (by decide),
      hctx_word 0x10008#64 (by decide) (by decide),
      hctx_word 0x10010#64 (by decide) (by decide),
      hctx_word 0x10018#64 (by decide) (by decide), hinput⟩
    intro r; cases r <;> rfl

/-- Executing the 8-instruction epilogue from `fs.pc = parserEpiStartPc p` halts cleanly,
restores the full System V ABI frame, and exposes `fs.regs.rax` and `[ctx0..ctx3]`. -/
theorem parser_epilogue_sound (p : Parser) (op : BitVec 64) (input : List UInt8)
    {fs : UnivParserFrame} {s0 : RALinkedState}
    (hm : UnivParserStateMatches p input fs s0) (hpc : fs.pc = parserEpiStartPc p) :
    ∃ sf, Exec p (entry op input).readable 8 s0 sf ∧
          sf.halted = true ∧
          returned sf (entry op input) p.stack = true ∧
          sf.regs .rax = fs.regs.rax ∧
          words sf.mem = [fs.ctx0, fs.ctx1, fs.ctx2, fs.ctx3] := by
  have hs_pc : s0.pc = parserEpiStartPc p := hm.pc_eq.trans hpc
  have hs_rsp : s0.regs .rsp = 0x80008#64 - BitVec.ofNat 64 p.stack := by
    rw [hm.regs_eq, UnivParserRegs.get, hm.rsp_eq]
  have hs_rax : s0.regs .rax = fs.regs.rax := hm.regs_eq .rax
  let r1 := updateReg s0.regs .rsp 0x7ffd8#64
  let r2 := updateReg (updateReg r1 .rsp 0x7ffe0#64) .rbp 2#64
  let r3 := updateReg (updateReg r2 .rsp 0x7ffe8#64) .r15 10#64
  let r4 := updateReg (updateReg r3 .rsp 0x7fff0#64) .r14 9#64
  let r5 := updateReg (updateReg r4 .rsp 0x7fff8#64) .r13 8#64
  let r6 := updateReg (updateReg r5 .rsp 0x80000#64) .r12 7#64
  let r7 := updateReg (updateReg r6 .rsp 0x80008#64) .rbx 1#64
  let r8 := updateReg r7 .rsp 0x80010#64
  have hr1_rsp : r1 .rsp = 0x7ffd8#64 := rfl
  have hr2_rsp : r2 .rsp = 0x7ffe0#64 := rfl
  have hr3_rsp : r3 .rsp = 0x7ffe8#64 := rfl
  have hr4_rsp : r4 .rsp = 0x7fff0#64 := rfl
  have hr5_rsp : r5 .rsp = 0x7fff8#64 := rfl
  have hr6_rsp : r6 .rsp = 0x80000#64 := rfl
  have hr7_rsp : r7 .rsp = 0x80008#64 := rfl
  have hr8_rsp : r8 .rsp = 0x80010#64 := rfl
  have hr8_rbx : r8 .rbx = 1#64 := rfl
  have hr8_rbp : r8 .rbp = 2#64 := rfl
  have hr8_r12 : r8 .r12 = 7#64 := rfl
  have hr8_r13 : r8 .r13 = 8#64 := rfl
  have hr8_r14 : r8 .r14 = 9#64 := rfl
  have hr8_r15 : r8 .r15 = 10#64 := rfl
  have hr8_rax : r8 .rax = fs.regs.rax := hs_rax
  cases p with
  | dns =>
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := epilogue_decode_dns
    let s1 : RALinkedState := { s0 with regs := r1, pc := 0x491, stackDepth := 48 }
    let s2 : RALinkedState := { s0 with regs := r2, pc := 0x492, stackDepth := 40 }
    let s3 : RALinkedState := { s0 with regs := r3, pc := 0x494, stackDepth := 32 }
    let s4 : RALinkedState := { s0 with regs := r4, pc := 0x496, stackDepth := 24 }
    let s5 : RALinkedState := { s0 with regs := r5, pc := 0x498, stackDepth := 16 }
    let s6 : RALinkedState := { s0 with regs := r6, pc := 0x49a, stackDepth := 8 }
    let s7 : RALinkedState := { s0 with regs := r7, pc := 0x49b, stackDepth := 0 }
    let s8 : RALinkedState := { s0 with regs := r8, pc := 0x49c, stackDepth := 0, halted := true, retPc := 0x90000#64 }
    have h0 : step .dns (entry op input).readable s0 = some s1 := by
      simp only [step, Parser.code, hs_pc, parserEpiStartPc, e0, stepRANonCall,
        hm.depth_eq, Parser.stack, hs_rsp, evalAluOp]; rfl
    have h1 : step .dns (entry op input).readable s1 = some s2 := by
      simp only [step, Parser.code, s1, e1, stepRANonCall, hr1_rsp, hm.saved_rbp]; rfl
    have h2 : step .dns (entry op input).readable s2 = some s3 := by
      simp only [step, Parser.code, s2, e2, stepRANonCall, hr2_rsp, hm.saved_r15]; rfl
    have h3 : step .dns (entry op input).readable s3 = some s4 := by
      simp only [step, Parser.code, s3, e3, stepRANonCall, hr3_rsp, hm.saved_r14]; rfl
    have h4 : step .dns (entry op input).readable s4 = some s5 := by
      simp only [step, Parser.code, s4, e4, stepRANonCall, hr4_rsp, hm.saved_r13]; rfl
    have h5 : step .dns (entry op input).readable s5 = some s6 := by
      simp only [step, Parser.code, s5, e5, stepRANonCall, hr5_rsp, hm.saved_r12]; rfl
    have h6 : step .dns (entry op input).readable s6 = some s7 := by
      simp only [step, Parser.code, s6, e6, stepRANonCall, hr6_rsp, hm.saved_rbx]; rfl
    have h7 : step .dns (entry op input).readable s7 = some s8 := by
      simp only [step, Parser.code, s7, e7, stepRANonCall, hr7_rsp, hm.saved_ret]; rfl
    refine ⟨s8, .cons hm.live h0 (.cons hm.live h1 (.cons hm.live h2 (.cons hm.live h3
      (.cons hm.live h4 (.cons hm.live h5 (.cons hm.live h6 (.cons hm.live h7 (.ret rfl)))))))),
      rfl, ?_, hr8_rax, ?_⟩
    · simp only [returned, entry, s8, hr8_rsp, hr8_rbx, hr8_rbp,
        hr8_r12, hr8_r13, hr8_r14, hr8_r15, hm.peak_eq, Parser.stack]
      decide
    · simp only [words, s8, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq]
  | http =>
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := epilogue_decode_http
    let s1 : RALinkedState := { s0 with regs := r1, pc := 0xe57, stackDepth := 48 }
    let s2 : RALinkedState := { s0 with regs := r2, pc := 0xe58, stackDepth := 40 }
    let s3 : RALinkedState := { s0 with regs := r3, pc := 0xe5a, stackDepth := 32 }
    let s4 : RALinkedState := { s0 with regs := r4, pc := 0xe5c, stackDepth := 24 }
    let s5 : RALinkedState := { s0 with regs := r5, pc := 0xe5e, stackDepth := 16 }
    let s6 : RALinkedState := { s0 with regs := r6, pc := 0xe60, stackDepth := 8 }
    let s7 : RALinkedState := { s0 with regs := r7, pc := 0xe61, stackDepth := 0 }
    let s8 : RALinkedState := { s0 with regs := r8, pc := 0xe62, stackDepth := 0, halted := true, retPc := 0x90000#64 }
    have h0 : step .http (entry op input).readable s0 = some s1 := by
      simp only [step, Parser.code, hs_pc, parserEpiStartPc, e0, stepRANonCall,
        hm.depth_eq, Parser.stack, hs_rsp, evalAluOp]; rfl
    have h1 : step .http (entry op input).readable s1 = some s2 := by
      simp only [step, Parser.code, s1, e1, stepRANonCall, hr1_rsp, hm.saved_rbp]; rfl
    have h2 : step .http (entry op input).readable s2 = some s3 := by
      simp only [step, Parser.code, s2, e2, stepRANonCall, hr2_rsp, hm.saved_r15]; rfl
    have h3 : step .http (entry op input).readable s3 = some s4 := by
      simp only [step, Parser.code, s3, e3, stepRANonCall, hr3_rsp, hm.saved_r14]; rfl
    have h4 : step .http (entry op input).readable s4 = some s5 := by
      simp only [step, Parser.code, s4, e4, stepRANonCall, hr4_rsp, hm.saved_r13]; rfl
    have h5 : step .http (entry op input).readable s5 = some s6 := by
      simp only [step, Parser.code, s5, e5, stepRANonCall, hr5_rsp, hm.saved_r12]; rfl
    have h6 : step .http (entry op input).readable s6 = some s7 := by
      simp only [step, Parser.code, s6, e6, stepRANonCall, hr6_rsp, hm.saved_rbx]; rfl
    have h7 : step .http (entry op input).readable s7 = some s8 := by
      simp only [step, Parser.code, s7, e7, stepRANonCall, hr7_rsp, hm.saved_ret]; rfl
    refine ⟨s8, .cons hm.live h0 (.cons hm.live h1 (.cons hm.live h2 (.cons hm.live h3
      (.cons hm.live h4 (.cons hm.live h5 (.cons hm.live h6 (.cons hm.live h7 (.ret rfl)))))))),
      rfl, ?_, hr8_rax, ?_⟩
    · simp only [returned, entry, s8, hr8_rsp, hr8_rbx, hr8_rbp,
        hr8_r12, hr8_r13, hr8_r14, hr8_r15, hm.peak_eq, Parser.stack]
      decide
    · simp only [words, s8, hm.ctx0_eq, hm.ctx1_eq, hm.ctx2_eq, hm.ctx3_eq]

/-! ============================================================================
    SECTION 3: Pure BitVec, Flag & Specification Well-Formedness Helpers
    ============================================================================ -/

private theorem bv64_toInt_eq_one_iff (op : BitVec 64) : op.toInt = 1 ↔ op = 1#64 := by
  constructor
  · intro h
    apply BitVec.eq_of_toInt_eq
    simpa using h
  · intro h; subst h; rfl

private theorem evalCond_eq_sub (a b : BitVec 64) : evalCond .eq (flagsOfSub a b) = (a == b) := rfl
private theorem evalCond_ne_sub (a b : BitVec 64) : evalCond .ne (flagsOfSub a b) = !(a == b) := rfl
private theorem evalCond_ult_sub (a b : BitVec 64) :
    evalCond .ult (flagsOfSub a b) = decide (a.toNat < b.toNat) := rfl
private theorem evalCond_uge_sub (a b : BitVec 64) :
    evalCond .uge (flagsOfSub a b) = decide (b.toNat ≤ a.toNat) := by
  simp only [evalCond, flagsOfSub, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  cases h : decide (a.toNat < b.toNat) <;> simp_all <;> omega
private theorem evalCond_ule_sub (a b : BitVec 64) :
    evalCond .ule (flagsOfSub a b) = decide (a.toNat ≤ b.toNat) := by
  simp only [evalCond, flagsOfSub]
  by_cases h1 : a.toNat < b.toNat
  · simp [h1, show a.toNat ≤ b.toNat by omega]
  · by_cases h2 : a = b
    · subst h2; simp
    · have hne : (a == b) = false := beq_eq_false_iff_ne.mpr h2
      have hnt : ¬(a.toNat ≤ b.toNat) := by
        intro hle; apply h2; apply BitVec.eq_of_toNat_eq; omega
      simp [h1, hne, hnt]
private theorem evalCond_ugt_sub (a b : BitVec 64) :
    evalCond .ugt (flagsOfSub a b) = decide (b.toNat < a.toNat) := by
  simp only [evalCond, flagsOfSub]
  by_cases h1 : a.toNat < b.toNat
  · simp [h1, show ¬(b.toNat < a.toNat) by omega]
  · by_cases h2 : a = b
    · subst h2; simp
    · have hne : (a == b) = false := beq_eq_false_iff_ne.mpr h2
      have hgt : b.toNat < a.toNat := by
        have : a.toNat ≠ b.toNat := fun he => h2 (BitVec.eq_of_toNat_eq he)
        omega
      simp [h1, hne, hgt]
private theorem evalCond_eq_test (a : BitVec 64) : evalCond .eq (flagsOfTest a) = (a == 0#64) := rfl
private theorem evalCond_ne_test (a : BitVec 64) : evalCond .ne (flagsOfTest a) = !(a == 0#64) := rfl

private theorem dnsParseRecordsEnd_fst (pkt : List Nat) (qd totalRrs : Nat) :
    ∀ (rem idx off : Nat),
      (dnsParseRecordsEnd pkt qd totalRrs rem idx off).1 = dnsParseRecords pkt qd rem idx off
  | 0, _, _ => rfl
  | rem + 1, idx, off => by
    simp only [dnsParseRecordsEnd, dnsParseRecords]
    rcases dnsDecodeName pkt off with ⟨nErr, nextOff⟩
    dsimp only
    split
    · rfl
    · split
      · split
        · rfl
        · exact dnsParseRecordsEnd_fst pkt qd totalRrs rem (idx + 1) (nextOff + 4)
      · split
        · rfl
        · split
          · rfl
          · exact dnsParseRecordsEnd_fst pkt qd totalRrs rem (idx + 1) _

private theorem map_toNat_getD (input : List UInt8) (i : Nat) :
    (input.map UInt8.toNat).getD i 0 = (input.getD i 0).toNat := by
  by_cases hi : i < input.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]
  · have hge : input.length ≤ i := Nat.le_of_not_lt hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hge] : (input.map UInt8.toNat).length ≤ i),
      List.getElem?_eq_none hge, Option.getD_none]
    rfl

private theorem u8_zeroExtend_eq_ofNat (b : UInt8) :
    b.toBitVec.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 256 := b.toBitVec.isLt
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change b.toNat % 2 ^ 64 = b.toNat % 2 ^ 64
  rfl

private theorem bv64_ofInt_eq_zero_iff {e : Int} (hlo : -64 ≤ e) (hhi : e ≤ 0) :
    (BitVec.ofInt 64 e == 0#64) = (e == 0) := by
  by_cases h : e = 0
  · subst h; rfl
  · have hne : (e == 0) = false := beq_eq_false_iff_ne.mpr h
    rw [hne]
    apply beq_eq_false_iff_ne.mpr
    intro heq
    have h1 := congrArg BitVec.toInt heq
    have h2 : (BitVec.ofInt 64 e).toInt = e := by
      rw [BitVec.toInt_ofInt]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [h2] at h1
    exact h h1

private theorem bv64_ofNat_and_mask {n m : Nat} (hm : m = 511 ∨ m = 4095) (hn : n ≤ m) :
    BitVec.ofNat 64 n &&& BitVec.ofNat 64 m = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rcases hm with rfl | rfl
  · simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod n 9]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod n 12]
    exact Nat.mod_eq_of_lt (by omega)

/-- Well-formedness invariant for `DnsNameState` during the 64-step name walk. -/
structure UnivDnsNameWF (len : Nat) (st : DnsNameState) : Prop where
  err_range  : -5 ≤ st.err ∧ st.err ≤ 0
  cur_le     : st.cur ≤ len
  nameLen_le : st.nameLen ≤ 255
  wireEnd_le : st.wireEnd ≤ len

private theorem dnsNameStep_wf (pkt : List Nat) (st : DnsNameState)
    (hwf : UnivDnsNameWF pkt.length st) :
    UnivDnsNameWF pkt.length (dnsNameStep pkt st) := by
  have ⟨herr, hcur, hnl, hwe⟩ := hwf
  unfold dnsNameStep
  by_cases hstop : (st.err != 0 || st.done) = true
  · simp only [hstop, ↓reduceIte]; exact ⟨herr, hcur, hnl, hwe⟩
  · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
    by_cases hcurGe : st.cur ≥ pkt.length
    · simp only [hcurGe, ↓reduceIte]
      exact ⟨by dsimp only; omega, hcur, hnl, hwe⟩
    · simp only [hcurGe, ↓reduceIte]
      by_cases htag0 : (pkt.getD st.cur 0 == 0) = true
      · simp only [htag0, ↓reduceIte]
        by_cases hnlGt : st.nameLen + 1 > 255
        · simp only [hnlGt, ↓reduceIte]
          exact ⟨by dsimp only; omega, hcur, hnl, hwe⟩
        · simp only [hnlGt, ↓reduceIte]
          refine ⟨herr, hcur, by dsimp only; omega, ?_⟩
          dsimp only; split
          · exact hwe
          · omega
      · simp only [htag0, Bool.false_eq_true, ↓reduceIte]
        by_cases hptr : ((pkt.getD st.cur 0 &&& 0xC0) == 0xC0) = true
        · simp only [hptr, ↓reduceIte]
          by_cases hcur1 : st.cur + 1 ≥ pkt.length
          · simp only [hcur1, ↓reduceIte]
            exact ⟨by dsimp only; omega, hcur, hnl, hwe⟩
          · simp only [hcur1, ↓reduceIte]
            split
            · rename_i hok
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
              refine ⟨herr, by dsimp only; omega, hnl, ?_⟩
              dsimp only; split
              · exact hwe
              · omega
            · exact ⟨by dsimp only; omega, hcur, hnl, hwe⟩
        · simp only [hptr, Bool.false_eq_true, ↓reduceIte]
          by_cases hlbl : ((pkt.getD st.cur 0 &&& 0xC0) == 0) = true
          · simp only [hlbl, ↓reduceIte]
            by_cases hnc : st.cur + (pkt.getD st.cur 0 + 1) > pkt.length
            · simp only [hnc, ↓reduceIte]
              exact ⟨by dsimp only; omega, hcur, hnl, hwe⟩
            · simp only [hnc, ↓reduceIte]
              by_cases hnl2 : st.nameLen + (pkt.getD st.cur 0 + 1) > 255
              · simp only [hnl2, ↓reduceIte]
                exact ⟨by dsimp only; omega, hcur, hnl, hwe⟩
              · simp only [hnl2, ↓reduceIte]
                exact ⟨herr, by dsimp only; omega, by dsimp only; omega, hwe⟩
          · simp only [hlbl, Bool.false_eq_true, ↓reduceIte]
            exact ⟨by dsimp only; omega, hcur, hnl, hwe⟩

private theorem dnsWalkNameFuel_wf (pkt : List Nat) :
    ∀ (k : Nat) (st : DnsNameState),
      UnivDnsNameWF pkt.length st → UnivDnsNameWF pkt.length (dnsWalkNameFuel pkt k st)
  | 0, _, hwf => hwf
  | k + 1, st, hwf => dnsWalkNameFuel_wf pkt k (dnsNameStep pkt st) (dnsNameStep_wf pkt st hwf)

/-- Well-formedness invariant for `Http1State` at byte index `i`. -/
structure UnivHttpStateWF (i : Nat) (st : Http1State) : Prop where
  err_range   : -8 ≤ st.err ∧ st.err ≤ 0
  lineIdx_le  : st.lineIdx ≤ i
  lineStart_le : st.lineStart ≤ i
  clCount_le  : st.clCount ≤ i
  teCount_le  : st.teCount ≤ i
  bodyOff_le  : st.bodyOff ≤ i
  reqSp_le    : st.reqSpCount ≤ i
  sp1_lt      : st.reqSpCount ≥ 1 → st.sp1Off < i ∧ (st.expectLf = true → st.sp1Off + 1 < i)
  sp2_lt      : st.reqSpCount ≥ 2 → st.sp1Off < st.sp2Off ∧ st.sp2Off < i ∧
                  (st.expectLf = true → st.sp2Off + 1 < i)
  expectLf_ge : st.expectLf = true → st.lineStart + 1 ≤ i
  reqLine_ls  : st.lineIdx = 0 → st.lineStart = 0
  colon_wf    : st.seenColon = true → st.lineStart ≤ st.colonOff ∧ st.colonOff < i ∧
                  (st.expectLf = true → st.colonOff + 1 < i)

private theorem http1InitState_wf : UnivHttpStateWF 0 http1InitState := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [http1InitState] at h
  · intro h; simp [http1InitState] at h
  · intro h; simp [http1InitState] at h
  · intro _; rfl
  · intro h; simp [http1InitState] at h

private theorem http1StepByte_wf (bs : List Nat) (st : Http1State) (i : Nat)
    (hwf : UnivHttpStateWF i st) :
    UnivHttpStateWF (i + 1) (http1StepByte bs st i) := by
  have ⟨herr, hli, hls, hcl, hte, hbo, hrsp, hsp1, hsp2, helf, hrls, hcol⟩ := hwf
  have hstep_same : ∀ (err' : Int), (-8 ≤ err' ∧ err' ≤ 0) →
      UnivHttpStateWF (i + 1) { st with err := err' } := fun err' he =>
    ⟨he, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega,
      (fun h => ⟨by dsimp only at h ⊢; have := (hsp1 h).1; omega, fun h' => by dsimp only at h h' ⊢; have := (hsp1 h).2 h'; omega⟩),
      (fun h => ⟨by dsimp only at h ⊢; exact (hsp2 h).1, by dsimp only at h ⊢; have := (hsp2 h).2.1; omega, fun h' => by dsimp only at h h' ⊢; have := (hsp2 h).2.2 h'; omega⟩),
      (fun h' => by dsimp only at h' ⊢; have := helf h'; omega),
      hrls,
      (fun hc => ⟨by dsimp only at hc ⊢; exact (hcol hc).1, by dsimp only at hc ⊢; have := (hcol hc).2.1; omega, fun h' => by dsimp only at hc h' ⊢; have := (hcol hc).2.2 h'; omega⟩)⟩
  unfold http1StepByte
  dsimp only
  by_cases hstop : (st.err != 0 || st.done) = true
  · simp only [hstop, ↓reduceIte]
    exact ⟨herr, by omega, by omega, by omega, by omega, by omega, by omega,
      fun h => ⟨by have := (hsp1 h).1; omega, fun h' => by have := (hsp1 h).2 h'; omega⟩,
      fun h => ⟨(hsp2 h).1, by have := (hsp2 h).2.1; omega, fun h' => by have := (hsp2 h).2.2 h'; omega⟩,
      fun h' => by have := helf h'; omega, hrls,
      fun hc => ⟨(hcol hc).1, by have := (hcol hc).2.1; omega, fun h' => by have := (hcol hc).2.2 h'; omega⟩⟩
  · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
    split
    · exact hstep_same (-3) (by omega)
    · split
      · -- expectLf = true
        split
        · -- isLf = true: advance line
          have hfin : ∀ (stN : Http1State),
              (-8 ≤ stN.err ∧ stN.err ≤ 0) → stN.clCount ≤ i + 1 → stN.teCount ≤ i + 1 →
              stN.bodyOff ≤ i + 1 → stN.reqSpCount = st.reqSpCount →
              stN.sp1Off = st.sp1Off → stN.sp2Off = st.sp2Off →
              UnivHttpStateWF (i + 1) { stN with
                expectLf := false, lineIdx := st.lineIdx + 1, lineStart := i + 1,
                seenColon := false, colonOff := 0 } := by
            intro stN herr' hcl' hte' hbo' hrsp' hsp1' hsp2'
            refine ⟨herr', by dsimp only; omega, Nat.le_refl _, hcl', hte', hbo',
              by dsimp only; rw [hrsp']; omega, ?_, ?_, ?_, ?_, ?_⟩
            · intro h; dsimp only at h ⊢; rw [hrsp'] at h; rw [hsp1']
              exact ⟨by have := (hsp1 h).1; omega, fun hf => by cases hf⟩
            · intro h; dsimp only at h ⊢; rw [hrsp'] at h; rw [hsp1', hsp2']
              exact ⟨(hsp2 h).1, by have := (hsp2 h).2.1; omega, fun hf => by cases hf⟩
            · intro hf; cases hf
            · intro h0; dsimp only at h0; omega
            · intro hf; cases hf
          split
          · split
            · split
              · exact hfin st herr (by omega) (by omega) (by omega) rfl rfl rfl
              · exact hfin { st with err := -5 } (by dsimp only; omega) (by dsimp only; omega)
                  (by dsimp only; omega) (by dsimp only; omega) rfl rfl rfl
            · exact hfin { st with err := -5 } (by dsimp only; omega) (by dsimp only; omega)
                (by dsimp only; omega) (by dsimp only; omega) rfl rfl rfl
          · split
            · exact hfin { st with done := true, bodyOff := i + 1 } herr
                (by dsimp only; omega) (by dsimp only; omega) (Nat.le_refl _) rfl rfl rfl
            · split
              · split
                · exact hfin { st with err := -4 } (by dsimp only; omega) (by dsimp only; omega)
                    (by dsimp only; omega) (by dsimp only; omega) rfl rfl rfl
                · refine hfin _ herr ?_ ?_ (by dsimp only; omega) rfl rfl rfl
                  · dsimp only; split <;> omega
                  · dsimp only; split <;> omega
              · exact hfin { st with err := -5 } (by dsimp only; omega) (by dsimp only; omega)
                  (by dsimp only; omega) (by dsimp only; omega) rfl rfl rfl
        · exact hstep_same (-2) (by omega)
      · rename_i hnelf
        have hnelf' : st.expectLf = false := by cases h : st.expectLf <;> simp_all
        split
        · exact ⟨herr, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
            (fun h => ⟨by dsimp only at h ⊢; have := (hsp1 h).1; omega, fun _ => by dsimp only at h ⊢; have := (hsp1 h).1; omega⟩),
            (fun h => ⟨by dsimp only at h ⊢; exact (hsp2 h).1, by dsimp only at h ⊢; have := (hsp2 h).2.1; omega, fun _ => by dsimp only at h ⊢; have := (hsp2 h).2.1; omega⟩),
            (fun _ => by dsimp only; omega), hrls,
            (fun hc => ⟨by dsimp only at hc ⊢; exact (hcol hc).1, by dsimp only at hc ⊢; have := (hcol hc).2.1; omega, fun _ => by dsimp only at hc ⊢; have := (hcol hc).2.1; omega⟩)⟩
        · split
          · exact hstep_same (-2) (by omega)
          · split
            · split
              · refine ⟨herr, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
                  by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_, ?_,
                  (fun he => by dsimp only at he; rw [hnelf'] at he; cases he), hrls,
                  (fun hc => ⟨by dsimp only at hc ⊢; exact (hcol hc).1, by dsimp only at hc ⊢; have := (hcol hc).2.1; omega,
                    fun he => by dsimp only at he; rw [hnelf'] at he; cases he⟩)⟩
                · intro _
                  dsimp only
                  split
                  · exact ⟨by omega, fun he => by rw [hnelf'] at he; cases he⟩
                  · rename_i hne1
                    have hge1 : st.reqSpCount ≥ 1 := by
                      have : st.reqSpCount + 1 ≠ 1 := by simpa using hne1
                      omega
                    exact ⟨by have := (hsp1 hge1).1; omega, fun he => by rw [hnelf'] at he; cases he⟩
                · intro hge2
                  dsimp only at hge2 ⊢
                  by_cases hc1 : st.reqSpCount = 0
                  · omega
                  · have hne1 : (st.reqSpCount + 1 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
                    simp only [hne1, Bool.false_eq_true, ↓reduceIte]
                    by_cases hc2 : st.reqSpCount = 1
                    · have heq2 : (st.reqSpCount + 1 == 2) = true := by simp [hc2]
                      simp only [heq2, ↓reduceIte]
                      have h1 := (hsp1 (by omega)).1
                      exact ⟨h1, by omega, fun he => by rw [hnelf'] at he; cases he⟩
                    · have hne2 : (st.reqSpCount + 1 == 2) = false := beq_eq_false_iff_ne.mpr (by omega)
                      simp only [hne2, Bool.false_eq_true, ↓reduceIte]
                      have h2 := hsp2 (by omega)
                      exact ⟨h2.1, by omega, fun he => by rw [hnelf'] at he; cases he⟩
              · exact hstep_same st.err herr
            · split
              · exact hstep_same (-4) (by omega)
              · split
                · exact ⟨herr, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
                    by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
                    (fun h => ⟨by dsimp only at h ⊢; have := (hsp1 h).1; omega, fun he => by dsimp only at he; rw [hnelf'] at he; cases he⟩),
                    (fun h => ⟨by dsimp only at h ⊢; exact (hsp2 h).1, by dsimp only at h ⊢; have := (hsp2 h).2.1; omega, fun he => by dsimp only at he; rw [hnelf'] at he; cases he⟩),
                    (fun he => by dsimp only at he; rw [hnelf'] at he; cases he), hrls,
                    (fun _ => ⟨by dsimp only; exact hls, by dsimp only; omega, fun he => by dsimp only at he; rw [hnelf'] at he; cases he⟩)⟩
                · exact hstep_same st.err herr

private theorem http1RunLoop_wf (bs : List Nat) :
    ∀ (n : Nat), UnivHttpStateWF n (http1RunLoop bs n http1InitState)
  | 0 => http1InitState_wf
  | n + 1 => http1StepByte_wf bs (http1RunLoop bs n http1InitState) n (http1RunLoop_wf bs n)

/-! ### Reachability Combinator (`UnivReach`), Chunked Block Validation & BitVec Helpers -/

/-- Reachability between abstract body frames backed by concrete `UnivParserPath` steps. -/
def UnivReach (p : Parser) (op : BitVec 64) (input : List UInt8)
    (fs0 fs1 : UnivParserFrame) : Prop :=
  ∀ s0, UnivParserStateMatches p input fs0 s0 →
    ∃ n s1, UnivParserPath p (entry op input).readable n s0 s1 ∧
            UnivParserStateMatches p input fs1 s1

theorem UnivReach.refl {p op input fs} : UnivReach p op input fs fs :=
  fun s0 hm => ⟨0, s0, .refl, hm⟩

theorem UnivReach.trans {p op input fs0 fs1 fs2}
    (h1 : UnivReach p op input fs0 fs1) (h2 : UnivReach p op input fs1 fs2) :
    UnivReach p op input fs0 fs2 := by
  intro s0 hm0
  obtain ⟨n1, s1, hp1, hm1⟩ := h1 s0 hm0
  obtain ⟨n2, s2, hp2, hm2⟩ := h2 s1 hm1
  exact ⟨n1 + n2, s2, univPath_trans hp1 hp2, hm2⟩

theorem univReach_of_block {p : Parser} {op : BitVec 64} {input : List UInt8}
    (hLen : input.length ≤ 4097)
    {allBlks : List (Nat × List UnivParserInst)}
    (hallVal : ∀ pc blk, (pc, blk) ∈ allBlks → UnivBlockValid p pc blk)
    (hallNb : allBlks.all (fun x => x.2.dropLast.all isNonBranching) = true)
    (idx : Nat) {pc : Nat} {blk : List UnivParserInst}
    (hget : allBlks[idx]? = some (pc, blk))
    {fs0 fs1 : UnivParserFrame}
    (hpc : fs0.pc = pc)
    (hrun : runUnivBlock (parserLocalsSize p) (fun i => input.getD i 0) input.length blk fs0 = some fs1) :
    UnivReach p op input fs0 fs1 := by
  intro s0 hm0
  have hmem : (pc, blk) ∈ allBlks := List.mem_of_getElem? hget
  have hval : UnivBlockValid p fs0.pc blk := by rw [hpc]; exact hallVal pc blk hmem
  have hnbAll : blk.dropLast.all isNonBranching = true :=
    List.all_eq_true.mp hallNb (pc, blk) hmem
  have hnb : ∀ ui ∈ blk.dropLast, isNonBranching ui = true :=
    fun ui hui => List.all_eq_true.mp hnbAll ui hui
  obtain ⟨s1, hp, hm1⟩ := runUnivBlock_sound hLen blk fs0 fs1 s0 hval hnb hm0 hrun
  exact ⟨blk.length, s1, hp, hm1⟩

theorem univStep_ex {p : Parser} {op : BitVec 64} {input : List UInt8}
    (hLen : input.length ≤ 4097)
    {allBlks : List (Nat × List UnivParserInst)}
    (hallVal : ∀ pc blk, (pc, blk) ∈ allBlks → UnivBlockValid p pc blk)
    (hallNb : allBlks.all (fun x => x.2.dropLast.all isNonBranching) = true)
    (idx : Nat) {pc : Nat} {blk : List UnivParserInst}
    (hget : allBlks[idx]? = some (pc, blk))
    {fs0 : UnivParserFrame} (hpc : fs0.pc = pc)
    {P : UnivParserFrame → Prop}
    (h : match runUnivBlock (parserLocalsSize p) (fun i => input.getD i 0) input.length blk fs0 with
         | some fs1 => P fs1
         | none => False) :
    ∃ fs1, UnivReach p op input fs0 fs1 ∧ P fs1 := by
  cases hrun : runUnivBlock (parserLocalsSize p) (fun i => input.getD i 0) input.length blk fs0 with
  | none => rw [hrun] at h; exact False.elim h
  | some fs1 => rw [hrun] at h; exact ⟨fs1, univReach_of_block hLen hallVal hallNb idx hget hpc hrun, h⟩

theorem univReach_to_refines (p : Parser) (op : BitVec 64) (input : List UInt8) (stack : Mem)
    (hLen : input.length ≤ 4097) {fsEnd : UnivParserFrame}
    (hreach : UnivReach p op input (initUnivFrame p op input stack) fsEnd)
    (hepi : fsEnd.pc = parserEpiStartPc p)
    (hrax : fsEnd.regs.rax = BitVec.ofInt 64 (p.spec op.toInt (input.map UInt8.toNat)))
    (hwords : [fsEnd.ctx0, fsEnd.ctx1, fsEnd.ctx2, fsEnd.ctx3] =
              expectedWords (p.outputs op.toInt (input.map UInt8.toNat))) :
    ∃ fuel, Refines p op input stack fuel := by
  obtain ⟨s0, hp0, hm0⟩ := parser_prologue_sound p op input stack hLen
  obtain ⟨n1, s1, hp1, hm1⟩ := hreach s0 hm0
  obtain ⟨sf, hepiExec, hhalt, hret, hsrax, hswords⟩ := parser_epilogue_sound p op input hm1 hepi
  refine ⟨8 + n1 + 8, 8 + n1 + 8, sf, Nat.le_refl _,
    univPath_append_exec (univPath_trans hp0 hp1) hepiExec,
    hhalt, hret, hsrax.trans hrax, hswords.trans hwords⟩

/-- Chunkable linear block checker returning the ending `(pc, remainingBytes)` so large
programs (HTTP/1.1) can be validated in shallow chunks without exceeding `maxRecDepth`
or `nanoda_bin`'s strict 8 MiB stack. -/
def checkBlockListEnd (localsSize : Nat) :
    Nat → List UInt8 → List (Nat × List UnivParserInst) → Option (Nat × List UInt8)
  | pc, cs, [] => some (pc, cs)
  | pc, cs, (bpc, blk) :: rest =>
    if pc == bpc then
      match checkStraightAux localsSize pc cs blk with
      | some (pc', cs') => checkBlockListEnd localsSize pc' cs' rest
      | none => none
    else none

theorem checkBlockListEnd_sound (p : Parser) :
    ∀ (blks : List (Nat × List UnivParserInst)) (pc : Nat) (cs : List UInt8) (res : Nat × List UInt8),
      cs = p.code.drop pc →
      checkBlockListEnd (parserLocalsSize p) pc cs blks = some res →
      (∀ bpc blk, (bpc, blk) ∈ blks → UnivBlockValid p bpc blk) ∧
      res.2 = p.code.drop res.1
  | [], pc, cs, res, hcs, hchk => by
    simp only [checkBlockListEnd, Option.some.injEq] at hchk
    subst hchk
    exact ⟨(fun _ _ h => by cases h), hcs⟩
  | (bpc, blk) :: rest, pc, cs, res, hcs, hchk => by
    simp only [checkBlockListEnd] at hchk
    split at hchk
    · rename_i heq
      simp only [beq_iff_eq] at heq
      subst heq
      cases hst : checkStraightAux (parserLocalsSize p) pc cs blk with
      | none => rw [hst] at hchk; cases hchk
      | some pair =>
        rw [hst] at hchk
        rcases pair with ⟨pc', cs'⟩
        obtain ⟨hv, hpair⟩ := checkStraightAux_sound p blk pc cs (pc', cs') hcs hst
        simp only [Prod.mk.injEq] at hpair
        have hcs' : cs' = p.code.drop pc' := by rw [hpair.2, ← hpair.1]
        obtain ⟨hrest, hend⟩ := checkBlockListEnd_sound p rest pc' cs' res hcs' hchk
        refine ⟨?_, hend⟩
        intro q b hmem
        simp only [List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | hmem
        · exact hv
        · exact hrest q b hmem
    · cases hchk

private theorem bv64_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  have h1 : 2 ^ 64 - b + a = 2 ^ 64 + (a - b) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]

private theorem bv64_ofNat_and {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 b = BitVec.ofNat 64 (a &&& b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left ha)]

private theorem bv64_ofNat_or {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hor : a ||| b < 2 ^ 64 := Nat.or_lt_two_pow ha hb
  rw [Nat.mod_eq_of_lt hor]

private theorem bv64_ofNat_shl8 {a : Nat} (ha : a < 256) :
    BitVec.ofNat 64 a <<< (8 : Nat) = BitVec.ofNat 64 (a <<< 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have hsh : a <<< 8 = a * 256 := Nat.shiftLeft_eq a 8
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ofNat_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : (a == b) = false := beq_eq_false_iff_ne.mpr h
    rw [hne]
    apply beq_eq_false_iff_ne.mpr
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact h this

private theorem bv64_ofNat_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide ((BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat) = decide (a < b) := by
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_ofNat_ule {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide ((BitVec.ofNat 64 a).toNat ≤ (BitVec.ofNat 64 b).toNat) = decide (a ≤ b) := by
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem setUnivSlot_eq (s : Nat → BitVec 64) (d : Nat) (v : BitVec 64) :
    setUnivSlot s d v d = v := by simp [setUnivSlot]

private theorem setUnivSlot_ne (s : Nat → BitVec 64) (d d' : Nat) (v : BitVec 64)
    (h : (d' == d) = false) :
    setUnivSlot s d v d' = s d' := by simp [setUnivSlot, h]

private theorem setcc_bit (b : Bool) :
    ((if b then 1#64 else 0#64) &&& 0xff#64) = (if b then 1#64 else 0#64) := by
  cases b <;> rfl

private theorem setcc_clear_or (x : BitVec 64) (b : Bool) :
    (((x &&& ~~~0xff#64) ||| (if b then 1#64 else 0#64)) &&& 0xff#64) = (if b then 1#64 else 0#64) := by
  have h1 : ∀ (a c d : BitVec 64), ((a ||| c) &&& d) = (a &&& d) ||| (c &&& d) := by
    intro a c d; apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or]; cases a[i] <;> cases c[i] <;> cases d[i] <;> rfl
  have h2 : (x &&& ~~~0xff#64) &&& 0xff#64 = 0#64 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
    cases (0xff#64)[i] <;> simp
  rw [h1, h2, BitVec.zero_or]
  cases b <;> rfl

private theorem setcc_clear_or_ite (x : BitVec 64) (p : Prop) [Decidable p] :
    (((x &&& ~~~0xff#64) ||| (if p then 1#64 else 0#64)) &&& 0xff#64) = (if p then 1#64 else 0#64) := by
  by_cases hp : p
  · simpa [hp] using setcc_clear_or x true
  · simpa [hp] using setcc_clear_or x false

private theorem setcc_clear_or_1 (x : BitVec 64) :
    (((x &&& ~~~0xff#64) ||| 1#64) &&& 0xff#64) = 1#64 :=
  setcc_clear_or x true

private theorem setcc_clear_or_0 (x : BitVec 64) :
    (((x &&& ~~~0xff#64) ||| 0#64) &&& 0xff#64) = 0#64 :=
  setcc_clear_or x false


/-! ============================================================================
    SECTION 4: Universal All-Input DNS Parser Refinement (`dns_universal`)
    ============================================================================ -/

-- dnsBodyBlocks: 271 insns, 60 blocks, check=true, nb=true
private def dnsBodyBlocks : List (Nat × List UnivParserInst) := [
  -- #0 @ 0x11 (8 insns)
  (0x11, [.storeSpill 0x60 .rdi 4, .storeSpill 0x8 .rsi 4, .movRR .r8 .rdx 3, .movRR .r13 .rcx 3, .movImm .rax 0xffffffffffffffd4#64 7, .storeSpill 0x58 .rax 4, .cmpRI .r8 0x1#64 4, .jcc .ne 0x489 6]),
  -- #1 @ 0x34 (11 insns)
  (0x34, [.movImm .rax 0xc#64 5, .cmpRR .rax .r13 3, .setccAl .ule 3, .movzxAl .r8 4, .cmpRI .r13 0x200#64 7, .setccAl .ule 3, .movzxAl .r9 4, .movRR .r10 .r8 3, .aluRR .band .r10 .r9 3, .testSelf .r10 3, .jcc .eq 0x47e 6]),
  -- #2 @ 0x60 (49 insns)
  (0x60, [.loadSpill .rdi 0x8 4, .loadU8RdiDisp .r8 4 5, .loadSpill .rdi 0x8 4, .loadU8RdiDisp .r9 5 5, .movRR .r10 .r8 3, .shiftImm .shl .r10 8 4, .movRR .rax .r10 3, .aluRR .bor .rax .r9 3, .storeSpill 0x48 .rax 4, .loadSpill .rdi 0x8 4, .loadU8RdiDisp .r8 6 5, .loadSpill .rdi 0x8 4, .loadU8RdiDisp .r9 7 5, .movRR .r10 .r8 3, .shiftImm .shl .r10 8 4, .movRR .r8 .r10 3, .aluRR .bor .r8 .r9 3, .loadSpill .rdi 0x8 4, .loadU8RdiDisp .r9 8 5, .loadSpill .rdi 0x8 4, .loadU8RdiDisp .r10 9 5, .movRR .r11 .r9 3, .shiftImm .shl .r11 8 4, .movRR .r9 .r11 3, .aluRR .bor .r9 .r10 3, .loadSpill .rdi 0x8 4, .loadU8RdiDisp .r10 10 5, .loadSpill .rdi 0x8 4, .loadU8RdiDisp .r11 11 5, .movRR .rbx .r10 3, .shiftImm .shl .rbx 8 4, .movRR .r10 .rbx 3, .aluRR .bor .r10 .r11 3, .movRR .r11 .r8 3, .aluRR .add .r11 .r9 3, .movRR .rax .r11 3, .aluRR .add .rax .r10 3, .storeSpill 0x68 .rax 4, .loadSpill .rax 0x48 4, .loadSpill .rcx 0x68 4, .aluRR .add .rax .rcx 3, .storeSpill 0x50 .rax 4, .xorZero .r9 3, .movImm .rax 0xc#64 5, .storeSpill 0x38 .rax 4, .movImm .r8 0x80#64 6, .loadSpill .rax 0x50 4, .cmpRR .rax .r8 3, .jcc .ugt 0x43f 6]),
  -- #3 @ 0x11e (2 insns)
  (0x11e, [.xorZero .rax 2, .storeSpill 0x40 .rax 4]),
  -- #4 @ 0x124 (4 insns)
  (0x124, [.loadSpill .rax 0x40 4, .loadSpill .rcx 0x50 4, .cmpRR .rax .rcx 3, .jcc .uge 0x43a 6]),
  -- #5 @ 0x135 (2 insns)
  (0x135, [.cmpRI .r9 0x0#64 4, .jcc .ne 0x42a 6]),
  -- #6 @ 0x13f (8 insns)
  (0x13f, [.loadSpill .r8 0x38 4, .xorZero .r10 3, .xorZero .r14 3, .loadSpill .rax 0x38 4, .storeSpill 0x10 .rax 4, .xorZero .rax 2, .storeSpill 0x18 .rax 4, .xorZero .rbx 2]),
  -- #7 @ 0x159 (2 insns)
  (0x159, [.cmpRI .rbx 0x40#64 4, .jcc .uge 0x34b 6]),
  -- #8 @ 0x163 (10 insns)
  (0x163, [.cmpRI .r9 0x0#64 4, .setccAl .eq 3, .movzxAl .r11 4, .cmpStack 0x18 0x0#64 5, .setccAl .eq 3, .movzxAl .r12 4, .movRR .r15 .r11 3, .aluRR .band .r15 .r12 3, .testSelf .r15 3, .jcc .eq 0x343 6]),
  -- #9 @ 0x189 (2 insns)
  (0x189, [.cmpRR .r8 .r13 3, .jcc .uge 0x33c 6]),
  -- #10 @ 0x192 (6 insns)
  (0x192, [.movRR .r12 .r8 3, .aluRI .band .r12 0x1ff#64 7, .loadSpill .rdi 0x8 4, .loadU8Idx .r11 .rdi .r12 5, .cmpRI .r11 0x0#64 4, .jcc .ne 0x1f6 6]),
  -- #11 @ 0x1af (6 insns)
  (0x1af, [.movRR .r12 .r10 3, .aluRI .add .r12 0x1#64 4, .movRR .r10 .r12 3, .movImm .rax 0xff#64 5, .cmpRR .rax .r10 3, .jcc .uge 0x1d3 6]),
  -- #12 @ 0x1c7 (2 insns)
  (0x1c7, [.movImm .r9 0xfffffffffffffffb#64 7, .jmp 0x1f1 5]),
  -- #13 @ 0x1d3 (2 insns)
  (0x1d3, [.cmpRI .r14 0x0#64 4, .jcc .ne 0x1e8 6]),
  -- #14 @ 0x1dd (3 insns)
  (0x1dd, [.movRR .r12 .r8 3, .aluRI .add .r12 0x1#64 4, .storeSpill 0x10 .r12 4]),
  -- #15 @ 0x1e8 (2 insns)
  (0x1e8, [.movImm .rax 0x1#64 5, .storeSpill 0x18 .rax 4]),
  -- #16 @ 0x1f1 (1 insns)
  (0x1f1, [.jmp 0x337 5]),
  -- #17 @ 0x1f6 (4 insns)
  (0x1f6, [.movRR .r15 .r11 3, .aluRI .band .r15 0xc0#64 7, .cmpRI .r15 0xc0#64 7, .jcc .ne 0x2d9 6]),
  -- #18 @ 0x20d (4 insns)
  (0x20d, [.movRR .r12 .r8 3, .aluRI .add .r12 0x1#64 4, .cmpRR .r12 .r13 3, .jcc .uge 0x2cd 6]),
  -- #19 @ 0x21d (32 insns)
  (0x21d, [.movRR .rax .r12 3, .aluRI .band .rax 0x1ff#64 7, .storeSpill 0x20 .rax 4, .loadSpill .rdi 0x8 4, .loadSpill .rcx 0x20 4, .loadU8Idx .rax .rdi .rcx 4, .storeSpill 0x28 .rax 4, .movRR .r12 .r11 3, .aluRI .band .r12 0x3f#64 4, .movRR .rax .r12 3, .shiftImm .shl .rax 8 4, .storeSpill 0x20 .rax 4, .loadSpill .rax 0x20 4, .loadSpill .rcx 0x28 4, .aluRR .bor .rax .rcx 3, .movRR .r12 .rax 3, .cmpRR .r12 .r8 3, .setccAl .ult 3, .movzxAl .rax 3, .storeSpill 0x20 .rax 4, .movImm .rax 0xc#64 5, .cmpRR .rax .r12 3, .setccAl .ule 3, .movzxAl .rax 3, .storeSpill 0x28 .rax 4, .loadSpill .rax 0x20 4, .loadSpill .rcx 0x28 4, .aluRR .band .rax .rcx 3, .storeSpill 0x30 .rax 4, .loadSpill .rax 0x30 4, .testSelf .rax 3, .jcc .eq 0x2c1 6]),
  -- #20 @ 0x296 (2 insns)
  (0x296, [.cmpRI .r14 0x0#64 4, .jcc .ne 0x2b9 6]),
  -- #21 @ 0x2a0 (6 insns)
  (0x2a0, [.movRR .rax .r8 3, .aluRI .add .rax 0x2#64 4, .storeSpill 0x20 .rax 4, .loadSpill .rax 0x20 4, .storeSpill 0x10 .rax 4, .movImm .r14 0x1#64 6]),
  -- #22 @ 0x2b9 (2 insns)
  (0x2b9, [.movRR .r8 .r12 3, .jmp 0x2c8 5]),
  -- #23 @ 0x2c1 (1 insns)
  (0x2c1, [.movImm .r9 0xfffffffffffffffd#64 7]),
  -- #24 @ 0x2c8 (1 insns)
  (0x2c8, [.jmp 0x2d4 5]),
  -- #25 @ 0x2cd (1 insns)
  (0x2cd, [.movImm .r9 0xfffffffffffffffe#64 7]),
  -- #26 @ 0x2d4 (1 insns)
  (0x2d4, [.jmp 0x337 5]),
  -- #27 @ 0x2d9 (2 insns)
  (0x2d9, [.cmpRI .r15 0x0#64 4, .jcc .ne 0x330 6]),
  -- #28 @ 0x2e3 (6 insns)
  (0x2e3, [.movRR .r12 .r11 3, .aluRI .add .r12 0x1#64 4, .movRR .r11 .r8 3, .aluRR .add .r11 .r12 3, .cmpRR .r11 .r13 3, .jcc .ugt 0x324 6]),
  -- #29 @ 0x2f9 (6 insns)
  (0x2f9, [.movRR .r15 .r10 3, .aluRR .add .r15 .r12 3, .movRR .r10 .r15 3, .movImm .rax 0xff#64 5, .cmpRR .rax .r10 3, .jcc .uge 0x31c 6]),
  -- #30 @ 0x310 (2 insns)
  (0x310, [.movImm .r9 0xfffffffffffffffb#64 7, .jmp 0x31f 5]),
  -- #31 @ 0x31c (1 insns)
  (0x31c, [.movRR .r8 .r11 3]),
  -- #32 @ 0x31f (1 insns)
  (0x31f, [.jmp 0x32b 5]),
  -- #33 @ 0x324 (1 insns)
  (0x324, [.movImm .r9 0xfffffffffffffffe#64 7]),
  -- #34 @ 0x32b (1 insns)
  (0x32b, [.jmp 0x337 5]),
  -- #35 @ 0x330 (1 insns)
  (0x330, [.movImm .r9 0xfffffffffffffffc#64 7]),
  -- #36 @ 0x337 (1 insns)
  (0x337, [.jmp 0x343 5]),
  -- #37 @ 0x33c (1 insns)
  (0x33c, [.movImm .r9 0xfffffffffffffffe#64 7]),
  -- #38 @ 0x343 (2 insns)
  (0x343, [.incReg .rbx 3, .jmp 0x159 5]),
  -- #39 @ 0x34b (2 insns)
  (0x34b, [.cmpRI .r9 0x0#64 4, .jcc .ne 0x42a 6]),
  -- #40 @ 0x355 (2 insns)
  (0x355, [.cmpStack 0x18 0x1#64 5, .jcc .ne 0x423 6]),
  -- #41 @ 0x360 (6 insns)
  (0x360, [.loadSpill .rax 0x10 4, .storeSpill 0x38 .rax 4, .loadSpill .rax 0x40 4, .loadSpill .rcx 0x48 4, .cmpRR .rax .rcx 3, .jcc .uge 0x39f 6]),
  -- #42 @ 0x379 (4 insns)
  (0x379, [.loadSpill .r11 0x38 4, .aluRI .add .r11 0x4#64 4, .cmpRR .r11 .r13 3, .jcc .ugt 0x393 6]),
  -- #43 @ 0x38a (2 insns)
  (0x38a, [.storeSpill 0x38 .r11 4, .jmp 0x39a 5]),
  -- #44 @ 0x393 (1 insns)
  (0x393, [.movImm .r9 0xfffffffffffffffe#64 7]),
  -- #45 @ 0x39a (1 insns)
  (0x39a, [.jmp 0x41e 5]),
  -- #46 @ 0x39f (4 insns)
  (0x39f, [.loadSpill .r11 0x38 4, .aluRI .add .r11 0xa#64 4, .cmpRR .r11 .r13 3, .jcc .ugt 0x417 6]),
  -- #47 @ 0x3b0 (20 insns)
  (0x3b0, [.loadSpill .rbx 0x38 4, .aluRI .add .rbx 0x8#64 4, .loadSpill .r12 0x38 4, .aluRI .add .r12 0x9#64 4, .movRR .r15 .rbx 3, .aluRI .band .r15 0x1ff#64 7, .movRR .rbx .r12 3, .aluRI .band .rbx 0x1ff#64 7, .loadSpill .rdi 0x8 4, .loadU8Idx .r12 .rdi .r15 5, .loadSpill .rdi 0x8 4, .loadU8Idx .r15 .rdi .rbx 5, .movRR .rbx .r12 3, .shiftImm .shl .rbx 8 4, .movRR .r12 .rbx 3, .aluRR .bor .r12 .r15 3, .movRR .rbx .r11 3, .aluRR .add .rbx .r12 3, .cmpRR .rbx .r13 3, .jcc .ugt 0x40b 6]),
  -- #48 @ 0x402 (2 insns)
  (0x402, [.storeSpill 0x38 .rbx 4, .jmp 0x412 5]),
  -- #49 @ 0x40b (1 insns)
  (0x40b, [.movImm .r9 0xfffffffffffffffe#64 7]),
  -- #50 @ 0x412 (1 insns)
  (0x412, [.jmp 0x41e 5]),
  -- #51 @ 0x417 (1 insns)
  (0x417, [.movImm .r9 0xfffffffffffffffe#64 7]),
  -- #52 @ 0x41e (1 insns)
  (0x41e, [.jmp 0x42a 5]),
  -- #53 @ 0x423 (1 insns)
  (0x423, [.movImm .r9 0xfffffffffffffffd#64 7]),
  -- #54 @ 0x42a (4 insns)
  (0x42a, [.loadSpill .rax 0x40 4, .incReg .rax 3, .storeSpill 0x40 .rax 4, .jmp 0x124 5]),
  -- #55 @ 0x43a (1 insns)
  (0x43a, [.jmp 0x446 5]),
  -- #56 @ 0x43f (1 insns)
  (0x43f, [.movImm .r9 0xfffffffffffffffe#64 7]),
  -- #57 @ 0x446 (14 insns)
  (0x446, [.storeSpill 0x58 .r9 4, .loadSpill .rdi 0x60 4, .loadSpill .rax 0x58 4, .storeCtx 0 3, .loadSpill .rdi 0x60 4, .loadSpill .rax 0x48 4, .storeCtx 8 4, .loadSpill .rdi 0x60 4, .loadSpill .rax 0x68 4, .storeCtx 16 4, .loadSpill .rdi 0x60 4, .loadSpill .rax 0x38 4, .storeCtx 24 4, .jmp 0x489 5]),
  -- #58 @ 0x47e (2 insns)
  (0x47e, [.movImm .rax 0xffffffffffffffff#64 7, .storeSpill 0x58 .rax 4]),
  -- #59 @ 0x489 (1 insns)
  (0x489, [.loadSpill .rax 0x58 4])
]

private theorem dnsBodyBlocks_valid :
    ∀ pc blk, (pc, blk) ∈ dnsBodyBlocks → UnivBlockValid .dns pc blk :=
  checkBlockListAux_sound .dns dnsBodyBlocks 0x11 (dnsShippedBytes.drop 0x11) rfl rfl

private theorem dnsBodyBlocks_nb :
    dnsBodyBlocks.all (fun x => x.2.dropLast.all isNonBranching) = true := rfl

private theorem dnsStepBlk {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    (idx : Nat) {pc : Nat} {blk : List UnivParserInst}
    (hget : dnsBodyBlocks[idx]? = some (pc, blk))
    {fs0 fs1 : UnivParserFrame}
    (hpc : fs0.pc = pc)
    (hrun : runUnivBlock 112 (fun i => input.getD i 0) input.length blk fs0 = some fs1) :
    UnivReach .dns op input fs0 fs1 :=
  univReach_of_block hLen dnsBodyBlocks_valid dnsBodyBlocks_nb idx hget hpc hrun

/-- Helper: `BitVec.ofInt 64 e = 0#64 ↔ e = 0` for small negative-or-zero error codes. -/
private theorem bv64_ofInt_ne_zero {e : Int} (hlo : -64 ≤ e) (hhi : e ≤ 0) (hne : e ≠ 0) :
    (BitVec.ofInt 64 e == 0#64) = false := by
  rw [bv64_ofInt_eq_zero_iff hlo hhi]
  exact beq_eq_false_iff_ne.mpr hne

/-- Helper: `((if b then 1#64 else 0#64) == 0#64) = !b`. -/
private theorem bv64_ite_bool_beq0 (b : Bool) :
    ((if b then (1#64 : BitVec 64) else 0#64) == 0#64) = !b := by
  cases b <;> rfl

/-- Helper: `((if b then 1#64 else 0#64) == 1#64) = b`. -/
private theorem bv64_ite_bool_beq1 (b : Bool) :
    ((if b then (1#64 : BitVec 64) else 0#64) == 1#64) = b := by
  cases b <;> rfl

/-- Helper: `(if a then 1#64 else 0#64) &&& (if b then 1#64 else 0#64)`. -/
private theorem bv64_ite_and (a b : Bool) :
    ((if a then (1#64 : BitVec 64) else 0#64) &&& (if b then 1#64 else 0#64)) =
      if (a && b) then 1#64 else 0#64 := by
  cases a <;> cases b <;> rfl

/-- Helper: `(if a then 1#64 else 0#64) ||| (if b then 1#64 else 0#64)`. -/
private theorem bv64_ite_or (a b : Bool) :
    ((if a then (1#64 : BitVec 64) else 0#64) ||| (if b then 1#64 else 0#64)) =
      if (a || b) then 1#64 else 0#64 := by
  cases a <;> cases b <;> rfl

/-- Helper: read an input byte as `BitVec.ofNat 64 ((input.map UInt8.toNat).getD idx 0)`. -/
private theorem input_u8_to_bv64 (input : List UInt8) (idx : Nat) :
    (input.getD idx 0).toBitVec.zeroExtend 64 =
      BitVec.ofNat 64 ((input.map UInt8.toNat).getD idx 0) := by
  rw [u8_zeroExtend_eq_ofNat, map_toNat_getD]

/-- Helper: any byte in `input.map UInt8.toNat` is `< 256`. -/
private theorem map_toNat_getD_lt (input : List UInt8) (idx : Nat) :
    (input.map UInt8.toNat).getD idx 0 < 256 := by
  rw [map_toNat_getD]
  exact (input.getD idx 0).toBitVec.isLt

/-- Invariant at the head of the DNS 64-step name-walk loop (`0x159`).
Fields `r8_cur`, `r10_nlen`, `r14_jmp`, `slot_wend`, `slot_done` are guarded by `st.err = 0`
because once an error is latched (`r9 ≠ 0`), remaining iterations skip the loop body and
`dnsDecodeName` / `dnsParseRecordsEnd` ignore them. -/
private structure UnivDnsNameInv (len qd totalRrs totalRecs recIdx off step : Nat)
    (st : DnsNameState) (fs : UnivParserFrame) : Prop where
  pc_eq     : fs.pc = 0x159
  r13_len   : fs.regs.r13 = BitVec.ofNat 64 len
  rbx_step  : fs.regs.rbx = BitVec.ofNat 64 step
  r9_err    : fs.regs.r9 = BitVec.ofInt 64 st.err
  r8_cur    : st.err = 0 → fs.regs.r8 = BitVec.ofNat 64 st.cur
  r10_nlen  : st.err = 0 → fs.regs.r10 = BitVec.ofNat 64 st.nameLen
  r14_jmp   : st.err = 0 → fs.regs.r14 = if st.jumped then 1#64 else 0#64
  slot_wend : st.err = 0 → fs.slots 0x10 = BitVec.ofNat 64 st.wireEnd
  slot_done : st.err = 0 → fs.slots 0x18 = if st.done then 1#64 else 0#64
  slot_ctx  : fs.slots 0x60 = 0x10000#64
  slot_io   : fs.slots 0x08 = 0x20000#64
  slot_qd   : fs.slots 0x48 = BitVec.ofNat 64 qd
  slot_rrs  : fs.slots 0x68 = BitVec.ofNat 64 totalRrs
  slot_recs : fs.slots 0x50 = BitVec.ofNat 64 totalRecs
  slot_ridx : fs.slots 0x40 = BitVec.ofNat 64 recIdx
  slot_off  : fs.slots 0x38 = BitVec.ofNat 64 off

/-- Invariant at the head of the DNS outer record loop (`0x124`). -/
private structure UnivDnsRecInv (len qd totalRrs totalRecs recIdx off : Nat)
    (err : Int) (fs : UnivParserFrame) : Prop where
  pc_eq     : fs.pc = 0x124
  r13_len   : fs.regs.r13 = BitVec.ofNat 64 len
  r9_err    : fs.regs.r9 = BitVec.ofInt 64 err
  slot_ctx  : fs.slots 0x60 = 0x10000#64
  slot_io   : fs.slots 0x08 = 0x20000#64
  slot_qd   : fs.slots 0x48 = BitVec.ofNat 64 qd
  slot_rrs  : fs.slots 0x68 = BitVec.ofNat 64 totalRrs
  slot_recs : fs.slots 0x50 = BitVec.ofNat 64 totalRecs
  slot_ridx : fs.slots 0x40 = BitVec.ofNat 64 recIdx
  slot_off  : fs.slots 0x38 = BitVec.ofNat 64 off

private theorem dnsStep_ex {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    (idx : Nat) {pc : Nat} {blk : List UnivParserInst}
    (hget : dnsBodyBlocks[idx]? = some (pc, blk))
    {fs0 : UnivParserFrame} (hpc : fs0.pc = pc)
    {P : UnivParserFrame → Prop}
    (h : match runUnivBlock 112 (fun i => input.getD i 0) input.length blk fs0 with
         | some fs1 => P fs1
         | none => False) :
    ∃ fs1, UnivReach .dns op input fs0 fs1 ∧ P fs1 :=
  univStep_ex hLen dnsBodyBlocks_valid dnsBodyBlocks_nb idx hget hpc h

/-- Join helper for DNS name-walk loop back-edge `#38 @ 0x343` (`inc rbx; jmp 0x159`). -/
private theorem dns_tail_38 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {fs : UnivParserFrame} (hpc : fs.pc = 0x343) :
    UnivReach .dns op input fs
      { fs with pc := 0x159, regs := fs.regs.set .rbx (fs.regs.rbx + 1#64) } := by
  refine dnsStepBlk hLen 38 rfl hpc ?_
  simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen, UnivParserRegs.get, UnivParserRegs.set, ↓reduceIte]

private theorem dns_tail_36 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {fs : UnivParserFrame} (hpc : fs.pc = 0x337) :
    UnivReach .dns op input fs
      { fs with pc := 0x159, regs := fs.regs.set .rbx (fs.regs.rbx + 1#64) } := by
  have h1 : UnivReach .dns op input fs { fs with pc := 0x343 } :=
    dnsStepBlk hLen 36 rfl hpc (by simp [runUnivBlock, fastStep])
  exact h1.trans (dns_tail_38 hLen rfl)

private theorem dns_tail_26 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {fs : UnivParserFrame} (hpc : fs.pc = 0x2d4) :
    UnivReach .dns op input fs
      { fs with pc := 0x159, regs := fs.regs.set .rbx (fs.regs.rbx + 1#64) } := by
  have h1 : UnivReach .dns op input fs { fs with pc := 0x337 } :=
    dnsStepBlk hLen 26 rfl hpc (by simp [runUnivBlock, fastStep])
  exact h1.trans (dns_tail_36 hLen rfl)

private theorem dns_tail_24 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {fs : UnivParserFrame} (hpc : fs.pc = 0x2c8) :
    UnivReach .dns op input fs
      { fs with pc := 0x159, regs := fs.regs.set .rbx (fs.regs.rbx + 1#64) } := by
  have h1 : UnivReach .dns op input fs { fs with pc := 0x2d4 } :=
    dnsStepBlk hLen 24 rfl hpc (by simp [runUnivBlock, fastStep])
  exact h1.trans (dns_tail_26 hLen rfl)

private theorem dns_tail_16 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {fs : UnivParserFrame} (hpc : fs.pc = 0x1f1) :
    UnivReach .dns op input fs
      { fs with pc := 0x159, regs := fs.regs.set .rbx (fs.regs.rbx + 1#64) } := by
  have h1 : UnivReach .dns op input fs { fs with pc := 0x337 } :=
    dnsStepBlk hLen 16 rfl hpc (by simp [runUnivBlock, fastStep])
  exact h1.trans (dns_tail_36 hLen rfl)

private theorem dns_tail_34 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {fs : UnivParserFrame} (hpc : fs.pc = 0x32b) :
    UnivReach .dns op input fs
      { fs with pc := 0x159, regs := fs.regs.set .rbx (fs.regs.rbx + 1#64) } := by
  have h1 : UnivReach .dns op input fs { fs with pc := 0x337 } :=
    dnsStepBlk hLen 34 rfl hpc (by simp [runUnivBlock, fastStep])
  exact h1.trans (dns_tail_36 hLen rfl)

private theorem dns_tail_32 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {fs : UnivParserFrame} (hpc : fs.pc = 0x31f) :
    UnivReach .dns op input fs
      { fs with pc := 0x159, regs := fs.regs.set .rbx (fs.regs.rbx + 1#64) } := by
  have h1 : UnivReach .dns op input fs { fs with pc := 0x32b } :=
    dnsStepBlk hLen 32 rfl hpc (by simp [runUnivBlock, fastStep])
  exact h1.trans (dns_tail_34 hLen rfl)

/-- Single iteration of the DNS 64-step name-walk loop (`0x159 → 0x159`), matching `dnsNameStep`. -/
private theorem dns_name_step_run {op : BitVec 64} {input : List UInt8}
    (hLenLo : 12 ≤ input.length) (hLenHi : input.length ≤ 512)
    {qd totalRrs totalRecs recIdx off step : Nat}
    (hStepLt : step < 64)
    {st : DnsNameState} (hwf : UnivDnsNameWF input.length st)
    {fs : UnivParserFrame}
    (hinv : UnivDnsNameInv input.length qd totalRrs totalRecs recIdx off step st fs) :
    ∃ fs', UnivReach .dns op input fs fs' ∧
      UnivDnsNameInv input.length qd totalRrs totalRecs recIdx off (step + 1)
        (dnsNameStep (input.map UInt8.toNat) st) fs' := by
  have hLen4097 : input.length ≤ 4097 := by omega
  have hpktLen : (input.map UInt8.toNat).length = input.length := List.length_map _
  have herrRg : -5 ≤ st.err ∧ st.err ≤ 0 := hwf.err_range
  have hcurLe : st.cur ≤ input.length := hwf.cur_le
  have hnlLe : st.nameLen ≤ 255 := hwf.nameLen_le
  have hstep_inc : BitVec.ofNat 64 step + 1#64 = BitVec.ofNat 64 (step + 1) := bv64_ofNat_add step 1
  -- Block #7 @ 0x159: cmp rbx, 0x40; jae 0x34b (not taken since step < 64)
  have h7 : ∃ fs7, UnivReach .dns op input fs fs7 ∧
      fs7.pc = 0x163 ∧ fs7.regs = fs.regs ∧ fs7.slots = fs.slots := by
    have hcond : evalCond .uge (flagsOfSub fs.regs.rbx 0x40#64) = false := by
      rw [hinv.rbx_step, evalCond_uge_sub, bv64_ofNat_ule (by decide) (by omega)]
      exact decide_eq_false (by omega)
    apply dnsStep_ex hLen4097 7 rfl hinv.pc_eq
    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
      hinv.pc_eq, hcond, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨fs7, hr7, hpc7, hreg7, hslot7⟩ := h7
  -- Block #8 @ 0x163: check r9 == 0 && [rbp-0x18] == 0
  by_cases hstop : (st.err != 0 || st.done) = true
  · -- Early-skip branch: jump to #38 @ 0x343
    have h8 : ∃ fs8, UnivReach .dns op input fs7 fs8 ∧
        fs8.pc = 0x343 ∧ fs8.regs.r13 = fs.regs.r13 ∧ fs8.regs.rbx = fs.regs.rbx ∧
        fs8.regs.r9 = fs.regs.r9 ∧ fs8.regs.r8 = fs.regs.r8 ∧ fs8.regs.r10 = fs.regs.r10 ∧
        fs8.regs.r14 = fs.regs.r14 ∧ fs8.slots = fs.slots := by
      apply dnsStep_ex hLen4097 8 rfl hpc7
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hstop
      rcases hstop with herr_ne | hdone
      · have hr9_ne : (fs.regs.r9 == 0#64) = false := by
          rw [hinv.r9_err]; exact bv64_ofInt_ne_zero (by omega) (by omega) herr_ne
        cases hs18 : (fs.slots 0x18 == 0#64) <;>
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, evalCond_eq_sub, setcc_clear_or_1, setcc_clear_or_0,
            hreg7, hslot7, hr9_ne, hs18, Bool.false_eq_true, ↓reduceIte]
      · by_cases herr0 : st.err = 0
        · have hr9_eq : (fs.regs.r9 == 0#64) = true := by rw [hinv.r9_err, herr0]; rfl
          have hs18_ne : (fs.slots 0x18 == 0#64) = false := by rw [hinv.slot_done herr0, hdone]; rfl
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, evalCond_eq_sub, setcc_clear_or_1, setcc_clear_or_0,
            hreg7, hslot7, hr9_eq, hs18_ne, Bool.false_eq_true, ↓reduceIte]
        · have hr9_ne : (fs.regs.r9 == 0#64) = false := by
            rw [hinv.r9_err]; exact bv64_ofInt_ne_zero (by omega) (by omega) herr0
          cases hs18 : (fs.slots 0x18 == 0#64) <;>
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, evalAluOp, evalCond_eq_sub, setcc_clear_or_1, setcc_clear_or_0,
              hreg7, hslot7, hr9_ne, hs18, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fs8, hr8, hpc8, hr13_8, hrbx_8, hr9_8, hr8_8, hr10_8, hr14_8, hslot8⟩ := h8
    have hr38 := dns_tail_38 (op := op) (input := input) hLen4097 hpc8
    refine ⟨_, (hr7.trans hr8).trans hr38, ?_⟩
    have hst_eq : dnsNameStep (input.map UInt8.toNat) st = st := by
      unfold dnsNameStep; simp only [hstop, ↓reduceIte]
    rw [hst_eq]
    exact ⟨rfl, by simpa [UnivParserRegs.set, hr13_8] using hinv.r13_len,
      by simp [UnivParserRegs.set, hrbx_8, hinv.rbx_step, hstep_inc],
      by simpa [UnivParserRegs.set, hr9_8] using hinv.r9_err,
      fun h0 => by simpa [UnivParserRegs.set, hr8_8] using hinv.r8_cur h0,
      fun h0 => by simpa [UnivParserRegs.set, hr10_8] using hinv.r10_nlen h0,
      fun h0 => by simpa [UnivParserRegs.set, hr14_8] using hinv.r14_jmp h0,
      fun h0 => by simpa [hslot8] using hinv.slot_wend h0,
      fun h0 => by simpa [hslot8] using hinv.slot_done h0,
      by simpa [hslot8] using hinv.slot_ctx, by simpa [hslot8] using hinv.slot_io,
      by simpa [hslot8] using hinv.slot_qd, by simpa [hslot8] using hinv.slot_rrs,
      by simpa [hslot8] using hinv.slot_recs, by simpa [hslot8] using hinv.slot_ridx,
      by simpa [hslot8] using hinv.slot_off⟩
  · -- Active branch: st.err = 0 ∧ st.done = false
    have herr0 : st.err = 0 := Classical.byContradiction fun hne => hstop (by simp [hne])
    have hdone0 : st.done = false := by cases hd : st.done <;> simp_all
    have hs18_0 : fs.slots 0x18 = 0#64 := by rw [hinv.slot_done herr0, hdone0]; rfl
    have h8 : ∃ fs8, UnivReach .dns op input fs7 fs8 ∧
        fs8.pc = 0x189 ∧ fs8.regs.r13 = BitVec.ofNat 64 input.length ∧
        fs8.regs.rbx = BitVec.ofNat 64 step ∧ fs8.regs.r9 = 0#64 ∧
        fs8.regs.r8 = BitVec.ofNat 64 st.cur ∧ fs8.regs.r10 = BitVec.ofNat 64 st.nameLen ∧
        fs8.regs.r14 = (if st.jumped then 1#64 else 0#64) ∧ fs8.slots = fs.slots := by
      apply dnsStep_ex hLen4097 8 rfl hpc7
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
        UnivParserInst.byteLen, evalAluOp, evalCond_eq_sub, setcc_clear_or_1, setcc_clear_or_0,
        hpc7, hreg7, hslot7, hs18_0, Bool.false_eq_true, ↓reduceIte, hinv.r13_len, hinv.rbx_step, herr0, hinv.r9_err, hinv.r8_cur herr0, hinv.r10_nlen herr0, hinv.r14_jmp herr0]
    obtain ⟨fs8, hr8, hpc8, hr13_8, hrbx_8, hr9_8, hr8_8, hr10_8, hr14_8, hslot8⟩ := h8
    -- Block #9 @ 0x189: cmp r8, r13; jae 0x33c
    by_cases hcurGe : st.cur ≥ input.length
    · have h9c : evalCond .uge (flagsOfSub fs8.regs.r8 fs8.regs.r13) = true := by
        rw [hr8_8, hr13_8, evalCond_uge_sub, bv64_ofNat_ule (by omega) (by omega)]
        exact decide_eq_true hcurGe
      have h9 : ∃ fs9, UnivReach .dns op input fs8 fs9 ∧ fs9.pc = 0x33c ∧ fs9.regs = fs8.regs ∧ fs9.slots = fs8.slots := by
        apply dnsStep_ex hLen4097 9 rfl hpc8
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen, h9c, ↓reduceIte]
      obtain ⟨fs9, hr9, hpc9, hreg9, hslot9⟩ := h9
      have h37 : ∃ fs37, UnivReach .dns op input fs9 fs37 ∧
          fs37.pc = 0x343 ∧ fs37.regs = fs9.regs.set .r9 (BitVec.ofInt 64 (-2)) ∧ fs37.slots = fs9.slots := by
        apply dnsStep_ex hLen4097 37 rfl hpc9
        simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen, hpc9, ↓reduceIte]
        exact ⟨trivial, rfl, trivial⟩
      obtain ⟨fs37, hr37, hpc37, hreg37, hslot37⟩ := h37
      have hr38 := dns_tail_38 (op := op) (input := input) hLen4097 hpc37
      refine ⟨_, (((hr7.trans hr8).trans hr9).trans hr37).trans hr38, ?_⟩
      have hst_eq : dnsNameStep (input.map UInt8.toNat) st = { st with err := -2 } := by
        unfold dnsNameStep; simp only [hstop, Bool.false_eq_true, ↓reduceIte, hpktLen, hcurGe]
      rw [hst_eq]
      exact ⟨rfl, by simp [UnivParserRegs.set, hreg37, hreg9, hr13_8],
        by simp [UnivParserRegs.set, hreg37, hreg9, hrbx_8, hstep_inc],
        by simp [UnivParserRegs.set, hreg37],
        fun h0 => by simp at h0, fun h0 => by simp at h0, fun h0 => by simp at h0,
        fun h0 => by simp at h0, fun h0 => by simp at h0,
        by simpa [hslot37, hslot9, hslot8] using hinv.slot_ctx,
        by simpa [hslot37, hslot9, hslot8] using hinv.slot_io,
        by simpa [hslot37, hslot9, hslot8] using hinv.slot_qd,
        by simpa [hslot37, hslot9, hslot8] using hinv.slot_rrs,
        by simpa [hslot37, hslot9, hslot8] using hinv.slot_recs,
        by simpa [hslot37, hslot9, hslot8] using hinv.slot_ridx,
        by simpa [hslot37, hslot9, hslot8] using hinv.slot_off⟩
    · have hcurLt : st.cur < input.length := by omega
      have h9c : evalCond .uge (flagsOfSub fs8.regs.r8 fs8.regs.r13) = false := by
        rw [hr8_8, hr13_8, evalCond_uge_sub, bv64_ofNat_ule (by omega) (by omega)]
        exact decide_eq_false hcurGe
      have h9 : ∃ fs9, UnivReach .dns op input fs8 fs9 ∧ fs9.pc = 0x192 ∧ fs9.regs = fs8.regs ∧ fs9.slots = fs8.slots := by
        apply dnsStep_ex hLen4097 9 rfl hpc8
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
          hpc8, h9c, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨fs9, hr9, hpc9, hreg9, hslot9⟩ := h9
      let tag := (input.map UInt8.toNat).getD st.cur 0
      have htagLt : tag < 256 := map_toNat_getD_lt input st.cur
      have hmask : BitVec.ofNat 64 st.cur &&& 0x1ff#64 = BitVec.ofNat 64 st.cur :=
        bv64_ofNat_and_mask (Or.inl rfl) (by omega)
      have hcurToNat : (BitVec.ofNat 64 st.cur).toNat = st.cur := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hio9 : fs9.slots 0x08 = 0x20000#64 := by rw [hslot9, hslot8]; exact hinv.slot_io
      by_cases htag0 : tag = 0
      · have hne0 : evalCond .ne (flagsOfSub (BitVec.ofNat 64 tag) 0#64) = false := by
          rw [htag0]; rfl
        have h10 : ∃ fs10, UnivReach .dns op input fs9 fs10 ∧
            fs10.pc = 0x1af ∧ fs10.regs.r13 = BitVec.ofNat 64 input.length ∧
            fs10.regs.rbx = BitVec.ofNat 64 step ∧ fs10.regs.r9 = 0#64 ∧
            fs10.regs.r8 = BitVec.ofNat 64 st.cur ∧ fs10.regs.r10 = BitVec.ofNat 64 st.nameLen ∧
            fs10.regs.r14 = (if st.jumped then 1#64 else 0#64) ∧ fs10.slots = fs.slots := by
          apply dnsStep_ex hLen4097 10 rfl hpc9
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, hpc9, hreg9, hr8_8, hmask, hinv.slot_io, hcurToNat, hcurLt,
            input_u8_to_bv64, tag, hne0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, decide_true, hr13_8, hrbx_8, hr9_8, hr8_8, hr10_8, hr14_8, hslot9.trans hslot8]
        obtain ⟨fs10, hr10, hpc10, hr13_10, hrbx_10, hr9_10, hr8_10, hr10_10, hr14_10, hslot10⟩ := h10
        have hnl1 : BitVec.ofNat 64 st.nameLen + 1#64 = BitVec.ofNat 64 (st.nameLen + 1) :=
          bv64_ofNat_add st.nameLen 1
        by_cases hnlGt : st.nameLen + 1 > 255
        · have h11c : evalCond .uge (flagsOfSub 0xff#64 (BitVec.ofNat 64 (st.nameLen + 1))) = false := by
            rw [evalCond_uge_sub, bv64_ofNat_ule (by omega) (by omega)]
            exact decide_eq_false (by omega)
          have h11 : ∃ fs11, UnivReach .dns op input fs10 fs11 ∧
              fs11.pc = 0x1c7 ∧ fs11.regs.r13 = BitVec.ofNat 64 input.length ∧
              fs11.regs.rbx = BitVec.ofNat 64 step ∧ fs11.slots = fs.slots := by
            apply dnsStep_ex hLen4097 11 rfl hpc10
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, evalAluOp, hpc10, hr10_10, hnl1, h11c, Bool.false_eq_true, ↓reduceIte, hr13_10, hrbx_10, hslot10]
          obtain ⟨fs11, hr11, hpc11, hr13_11, hrbx_11, hslot11⟩ := h11
          have h12 : ∃ fs12, UnivReach .dns op input fs11 fs12 ∧
              fs12.pc = 0x1f1 ∧ fs12.regs.r13 = BitVec.ofNat 64 input.length ∧
              fs12.regs.rbx = BitVec.ofNat 64 step ∧ fs12.regs.r9 = BitVec.ofInt 64 (-5) ∧
              fs12.slots = fs.slots := by
            apply dnsStep_ex hLen4097 12 rfl hpc11
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen, ↓reduceIte, hr13_11, hrbx_11, hslot11]
          obtain ⟨fs12, hr12, hpc12, hr13_12, hrbx_12, hr9_12, hslot12⟩ := h12
          have hr16 := dns_tail_16 (op := op) (input := input) hLen4097 hpc12
          refine ⟨_, (((((hr7.trans hr8).trans hr9).trans hr10).trans hr11).trans hr12).trans hr16, ?_⟩
          have hst_eq : dnsNameStep (input.map UInt8.toNat) st = { st with err := -5 } := by
            unfold dnsNameStep
            simp only [hstop, Bool.false_eq_true, ↓reduceIte, hpktLen, hcurGe,
              show (input.map UInt8.toNat).getD st.cur 0 = 0 from htag0, beq_self_eq_true, hnlGt]
          rw [hst_eq]
          exact ⟨rfl, by simp [UnivParserRegs.set, hr13_12],
            by simp [UnivParserRegs.set, hrbx_12, hstep_inc],
            by simp [UnivParserRegs.set, hr9_12],
            fun h0 => by simp at h0, fun h0 => by simp at h0, fun h0 => by simp at h0,
            fun h0 => by simp at h0, fun h0 => by simp at h0,
            by simpa [hslot12] using hinv.slot_ctx, by simpa [hslot12] using hinv.slot_io,
            by simpa [hslot12] using hinv.slot_qd, by simpa [hslot12] using hinv.slot_rrs,
            by simpa [hslot12] using hinv.slot_recs, by simpa [hslot12] using hinv.slot_ridx,
            by simpa [hslot12] using hinv.slot_off⟩
        · have h11c : evalCond .uge (flagsOfSub 0xff#64 (BitVec.ofNat 64 (st.nameLen + 1))) = true := by
            rw [evalCond_uge_sub, bv64_ofNat_ule (by omega) (by omega)]
            exact decide_eq_true (by omega)
          have h11 : ∃ fs11, UnivReach .dns op input fs10 fs11 ∧
              fs11.pc = 0x1d3 ∧ fs11.regs.r13 = BitVec.ofNat 64 input.length ∧
              fs11.regs.rbx = BitVec.ofNat 64 step ∧ fs11.regs.r9 = 0#64 ∧
              fs11.regs.r8 = BitVec.ofNat 64 st.cur ∧ fs11.regs.r10 = BitVec.ofNat 64 (st.nameLen + 1) ∧
              fs11.regs.r14 = (if st.jumped then 1#64 else 0#64) ∧ fs11.slots = fs.slots := by
            apply dnsStep_ex hLen4097 11 rfl hpc10
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, evalAluOp, hr10_10, hnl1, h11c, ↓reduceIte, hr13_10, hrbx_10, hr9_10, hr8_10, hr14_10, hslot10]
          obtain ⟨fs11, hr11, hpc11, hr13_11, hrbx_11, hr9_11, hr8_11, hr10_11, hr14_11, hslot11⟩ := h11
          have h13_to_15 : ∃ fs15, UnivReach .dns op input fs11 fs15 ∧
              fs15.pc = 0x1e8 ∧ fs15.regs.r13 = BitVec.ofNat 64 input.length ∧
              fs15.regs.rbx = BitVec.ofNat 64 step ∧ fs15.regs.r9 = 0#64 ∧
              fs15.regs.r8 = BitVec.ofNat 64 st.cur ∧ fs15.regs.r10 = BitVec.ofNat 64 (st.nameLen + 1) ∧
              fs15.regs.r14 = (if st.jumped then 1#64 else 0#64) ∧
              fs15.slots 0x10 = BitVec.ofNat 64 (if st.jumped then st.wireEnd else st.cur + 1) ∧
              fs15.slots 0x60 = 0x10000#64 ∧ fs15.slots 0x08 = 0x20000#64 ∧
              fs15.slots 0x48 = BitVec.ofNat 64 qd ∧ fs15.slots 0x68 = BitVec.ofNat 64 totalRrs ∧
              fs15.slots 0x50 = BitVec.ofNat 64 totalRecs ∧ fs15.slots 0x40 = BitVec.ofNat 64 recIdx ∧
              fs15.slots 0x38 = BitVec.ofNat 64 off := by
            cases hjmp : st.jumped
            · have h13 : ∃ fs13, UnivReach .dns op input fs11 fs13 ∧
                  fs13.pc = 0x1dd ∧ fs13.regs = fs11.regs ∧ fs13.slots = fs11.slots := by
                apply dnsStep_ex hLen4097 13 rfl hpc11
                simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
                  hpc11, hr14_11, hjmp, evalCond_ne_sub, ↓reduceIte]
              obtain ⟨fs13, hr13, hpc13, hreg13, hslot13⟩ := h13
              have h14 : ∃ fs15, UnivReach .dns op input fs13 fs15 ∧
                  fs15.pc = 0x1e8 ∧ fs15.regs.r13 = BitVec.ofNat 64 input.length ∧
                  fs15.regs.rbx = BitVec.ofNat 64 step ∧ fs15.regs.r9 = 0#64 ∧
                  fs15.regs.r8 = BitVec.ofNat 64 st.cur ∧ fs15.regs.r10 = BitVec.ofNat 64 (st.nameLen + 1) ∧
                  fs15.regs.r14 = 0#64 ∧ fs15.slots 0x10 = BitVec.ofNat 64 (st.cur + 1) ∧
                  fs15.slots 0x60 = 0x10000#64 ∧ fs15.slots 0x08 = 0x20000#64 ∧
                  fs15.slots 0x48 = BitVec.ofNat 64 qd ∧ fs15.slots 0x68 = BitVec.ofNat 64 totalRrs ∧
                  fs15.slots 0x50 = BitVec.ofNat 64 totalRecs ∧ fs15.slots 0x40 = BitVec.ofNat 64 recIdx ∧
                  fs15.slots 0x38 = BitVec.ofNat 64 off := by
                apply dnsStep_ex hLen4097 14 rfl hpc13
                simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                  UnivParserInst.byteLen, evalAluOp, setUnivSlot, hpc13, hreg13, hslot13, hslot11,
                  hr8_11, bv64_ofNat_add, ↓reduceIte, hr13_11, hrbx_11, hr9_11, hr8_11, hr10_11, hjmp, hr14_11, hinv.slot_ctx, hinv.slot_io, hinv.slot_qd, hinv.slot_rrs, hinv.slot_recs, hinv.slot_ridx, hinv.slot_off]
              obtain ⟨fs15, hr14, rest⟩ := h14
              exact ⟨fs15, hr13.trans hr14, by simpa [hjmp] using rest⟩
            · apply dnsStep_ex hLen4097 13 rfl hpc11
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
                hr14_11, hjmp, evalCond_ne_sub, ↓reduceIte, hr13_11, hrbx_11, hr9_11, hr8_11, hr10_11, hjmp, hr14_11, hslot11, hinv.slot_wend herr0, hslot11, hinv.slot_ctx, hslot11, hinv.slot_io, hslot11, hinv.slot_qd, hslot11, hinv.slot_rrs, hslot11, hinv.slot_recs, hslot11, hinv.slot_ridx, hslot11, hinv.slot_off]
          obtain ⟨fs15, hr15, hpc15, hr13_15, hrbx_15, hr9_15, hr8_15, hr10_15, hr14_15,
            hsw15, hsctx15, hsio15, hsqd15, hsrrs15, hsrecs15, hsridx15, hsoff15⟩ := h13_to_15
          have h15_step : ∃ fs16, UnivReach .dns op input fs15 fs16 ∧
              fs16.pc = 0x1f1 ∧ fs16.regs.r13 = BitVec.ofNat 64 input.length ∧
              fs16.regs.rbx = BitVec.ofNat 64 step ∧ fs16.regs.r9 = 0#64 ∧
              fs16.regs.r8 = BitVec.ofNat 64 st.cur ∧ fs16.regs.r10 = BitVec.ofNat 64 (st.nameLen + 1) ∧
              fs16.regs.r14 = (if st.jumped then 1#64 else 0#64) ∧
              fs16.slots 0x10 = BitVec.ofNat 64 (if st.jumped then st.wireEnd else st.cur + 1) ∧
              fs16.slots 0x18 = 1#64 ∧
              fs16.slots 0x60 = 0x10000#64 ∧ fs16.slots 0x08 = 0x20000#64 ∧
              fs16.slots 0x48 = BitVec.ofNat 64 qd ∧ fs16.slots 0x68 = BitVec.ofNat 64 totalRrs ∧
              fs16.slots 0x50 = BitVec.ofNat 64 totalRecs ∧ fs16.slots 0x40 = BitVec.ofNat 64 recIdx ∧
              fs16.slots 0x38 = BitVec.ofNat 64 off := by
            apply dnsStep_ex hLen4097 15 rfl hpc15
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, setUnivSlot, hpc15, ↓reduceIte, hr13_15, hrbx_15, hr9_15, hr8_15, hr10_15, hr14_15, hsw15, hsctx15, hsio15, hsqd15, hsrrs15, hsrecs15, hsridx15, hsoff15]
          obtain ⟨fs16, hr16a, hpc16, hr13_16, hrbx_16, hr9_16, hr8_16, hr10_16, hr14_16,
            hsw16, hsd16, hsctx16, hsio16, hsqd16, hsrrs16, hsrecs16, hsridx16, hsoff16⟩ := h15_step
          have hr16b := dns_tail_16 (op := op) (input := input) hLen4097 hpc16
          refine ⟨_, ((((((hr7.trans hr8).trans hr9).trans hr10).trans hr11).trans hr15).trans hr16a).trans hr16b, ?_⟩
          have hst_eq : dnsNameStep (input.map UInt8.toNat) st =
              { st with nameLen := st.nameLen + 1,
                        wireEnd := if st.jumped then st.wireEnd else st.cur + 1, done := true } := by
            unfold dnsNameStep
            simp only [hstop, Bool.false_eq_true, ↓reduceIte, hpktLen, hcurGe,
              show (input.map UInt8.toNat).getD st.cur 0 = 0 from htag0, beq_self_eq_true, hnlGt]
          rw [hst_eq]
          exact ⟨rfl, by simp [UnivParserRegs.set, hr13_16],
            by simp [UnivParserRegs.set, hrbx_16, hstep_inc],
            by simp [UnivParserRegs.set, hr9_16, herr0],
            fun _ => by simp [UnivParserRegs.set, hr8_16],
            fun _ => by simp [UnivParserRegs.set, hr10_16],
            fun _ => by simp [UnivParserRegs.set, hr14_16],
            fun _ => by simpa using hsw16, fun _ => by simpa using hsd16,
            hsctx16, hsio16, hsqd16, hsrrs16, hsrecs16, hsridx16, hsoff16⟩
      · -- Case tag ≠ 0 -> #10 jumps to #17 @ 0x1f6
        have htagNe0 : (tag == 0) = false := beq_eq_false_iff_ne.mpr htag0
        have hne0 : evalCond .ne (flagsOfSub (BitVec.ofNat 64 tag) 0#64) = true := by
          rw [evalCond_ne_sub, bv64_ofNat_beq (by omega) (by decide), htagNe0]; rfl
        have h10 : ∃ fs10, UnivReach .dns op input fs9 fs10 ∧
            fs10.pc = 0x1f6 ∧ fs10.regs.r13 = BitVec.ofNat 64 input.length ∧
            fs10.regs.rbx = BitVec.ofNat 64 step ∧ fs10.regs.r9 = 0#64 ∧
            fs10.regs.r8 = BitVec.ofNat 64 st.cur ∧ fs10.regs.r10 = BitVec.ofNat 64 st.nameLen ∧
            fs10.regs.r11 = BitVec.ofNat 64 tag ∧
            fs10.regs.r14 = (if st.jumped then 1#64 else 0#64) ∧ fs10.slots = fs.slots := by
          apply dnsStep_ex hLen4097 10 rfl hpc9
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, hreg9, hr8_8, hmask, hinv.slot_io, hcurToNat, hcurLt,
            input_u8_to_bv64, tag, hne0, ↓reduceIte, beq_self_eq_true, Bool.and_self, decide_true, hr13_8, hrbx_8, hr9_8, hr8_8, hr10_8, hr14_8, hslot9.trans hslot8]
        obtain ⟨fs10, hr10, hpc10, hr13_10, hrbx_10, hr9_10, hr8_10, hr10_10, hr11_10, hr14_10, hslot10⟩ := h10
        have htop : BitVec.ofNat 64 tag &&& 0xc0#64 = BitVec.ofNat 64 (tag &&& 0xc0) :=
          bv64_ofNat_and (by omega) (by decide)
        have htopLt : (tag &&& 0xc0) < 2 ^ 64 :=
          Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
        by_cases hptr : (tag &&& 0xc0) = 0xc0
        · -- Compression pointer -> #18 @ 0x20d
          have h17c : evalCond .ne (flagsOfSub (BitVec.ofNat 64 (tag &&& 0xc0)) 0xc0#64) = false := by
            rw [hptr]; rfl
          have h17 : ∃ fs17, UnivReach .dns op input fs10 fs17 ∧
              fs17.pc = 0x20d ∧ fs17.regs.r13 = BitVec.ofNat 64 input.length ∧
              fs17.regs.rbx = BitVec.ofNat 64 step ∧ fs17.regs.r9 = 0#64 ∧
              fs17.regs.r8 = BitVec.ofNat 64 st.cur ∧ fs17.regs.r10 = BitVec.ofNat 64 st.nameLen ∧
              fs17.regs.r11 = BitVec.ofNat 64 tag ∧
              fs17.regs.r14 = (if st.jumped then 1#64 else 0#64) ∧ fs17.slots = fs.slots := by
            apply dnsStep_ex hLen4097 17 rfl hpc10
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, evalAluOp, hpc10, hr11_10, htop, h17c, Bool.false_eq_true, ↓reduceIte, hr13_10, hrbx_10, hr9_10, hr8_10, hr10_10, hr11_10, hr14_10, hslot10]
          obtain ⟨fs17, hr17, hpc17, hr13_17, hrbx_17, hr9_17, hr8_17, hr10_17, hr11_17, hr14_17, hslot17⟩ := h17
          have hcur1_bv : BitVec.ofNat 64 st.cur + 1#64 = BitVec.ofNat 64 (st.cur + 1) :=
            bv64_ofNat_add st.cur 1
          by_cases hcur1 : st.cur + 1 ≥ input.length
          · have h18c : evalCond .uge (flagsOfSub (BitVec.ofNat 64 (st.cur + 1)) (BitVec.ofNat 64 input.length)) = true := by
              rw [evalCond_uge_sub, bv64_ofNat_ule (by omega) (by omega)]
              exact decide_eq_true hcur1
            have h18 : ∃ fs18, UnivReach .dns op input fs17 fs18 ∧
                fs18.pc = 0x2cd ∧ fs18.regs.r13 = BitVec.ofNat 64 input.length ∧
                fs18.regs.rbx = BitVec.ofNat 64 step ∧ fs18.slots = fs.slots := by
              apply dnsStep_ex hLen4097 18 rfl hpc17
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                UnivParserInst.byteLen, evalAluOp, hr8_17, hr13_17, hcur1_bv, h18c, ↓reduceIte, hr13_17, hrbx_17, hslot17]
            obtain ⟨fs18, hr18, hpc18, hr13_18, hrbx_18, hslot18⟩ := h18
            have h25 : ∃ fs25, UnivReach .dns op input fs18 fs25 ∧
                fs25.pc = 0x2d4 ∧ fs25.regs.r13 = BitVec.ofNat 64 input.length ∧
                fs25.regs.rbx = BitVec.ofNat 64 step ∧ fs25.regs.r9 = BitVec.ofInt 64 (-2) ∧
                fs25.slots = fs.slots := by
              apply dnsStep_ex hLen4097 25 rfl hpc18
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen, hpc18, ↓reduceIte, hr13_18, hrbx_18, hslot18]
            obtain ⟨fs25, hr25, hpc25, hr13_25, hrbx_25, hr9_25, hslot25⟩ := h25
            have hr26 := dns_tail_26 (op := op) (input := input) hLen4097 hpc25
            refine ⟨_, ((((((hr7.trans hr8).trans hr9).trans hr10).trans hr17).trans hr18).trans hr25).trans hr26, ?_⟩
            have hst_eq : dnsNameStep (input.map UInt8.toNat) st = { st with err := -2 } := by
              unfold dnsNameStep
              simp only [hstop, Bool.false_eq_true, ↓reduceIte, hpktLen, hcurGe,
                show ((input.map UInt8.toNat).getD st.cur 0 == 0) = false from htagNe0,
                show ((input.map UInt8.toNat).getD st.cur 0 &&& 0xC0) = 0xC0 from hptr,
                beq_self_eq_true, hcur1]
            rw [hst_eq]
            exact ⟨rfl, by simp [UnivParserRegs.set, hr13_25],
              by simp [UnivParserRegs.set, hrbx_25, hstep_inc],
              by simp [UnivParserRegs.set, hr9_25],
              fun h0 => by simp at h0, fun h0 => by simp at h0, fun h0 => by simp at h0,
              fun h0 => by simp at h0, fun h0 => by simp at h0,
              by simpa [hslot25] using hinv.slot_ctx, by simpa [hslot25] using hinv.slot_io,
              by simpa [hslot25] using hinv.slot_qd, by simpa [hslot25] using hinv.slot_rrs,
              by simpa [hslot25] using hinv.slot_recs, by simpa [hslot25] using hinv.slot_ridx,
              by simpa [hslot25] using hinv.slot_off⟩
          · have hcur1Lt : st.cur + 1 < input.length := by omega
            have h18c : evalCond .uge (flagsOfSub (BitVec.ofNat 64 (st.cur + 1)) (BitVec.ofNat 64 input.length)) = false := by
              rw [evalCond_uge_sub, bv64_ofNat_ule (by omega) (by omega)]
              exact decide_eq_false hcur1
            have h18 : ∃ fs18, UnivReach .dns op input fs17 fs18 ∧
                fs18.pc = 0x21d ∧ fs18.regs.r13 = BitVec.ofNat 64 input.length ∧
                fs18.regs.rbx = BitVec.ofNat 64 step ∧ fs18.regs.r9 = 0#64 ∧
                fs18.regs.r8 = BitVec.ofNat 64 st.cur ∧ fs18.regs.r10 = BitVec.ofNat 64 st.nameLen ∧
                fs18.regs.r11 = BitVec.ofNat 64 tag ∧ fs18.regs.r12 = BitVec.ofNat 64 (st.cur + 1) ∧
                fs18.regs.r14 = (if st.jumped then 1#64 else 0#64) ∧ fs18.slots = fs.slots := by
              apply dnsStep_ex hLen4097 18 rfl hpc17
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                UnivParserInst.byteLen, evalAluOp, hpc17, hr8_17, hr13_17, hcur1_bv, h18c,
                Bool.false_eq_true, ↓reduceIte, hr13_17, hrbx_17, hr9_17, hr8_17, hr10_17, hr11_17, hr14_17, hslot17]
            obtain ⟨fs18, hr18, hpc18, hr13_18, hrbx_18, hr9_18, hr8_18, hr10_18, hr11_18, hr12_18, hr14_18, hslot18⟩ := h18
            let b2 := (input.map UInt8.toNat).getD (st.cur + 1) 0
            have hb2Lt : b2 < 256 := map_toNat_getD_lt input (st.cur + 1)
            let target := ((tag &&& 0x3f) <<< 8) ||| b2
            have htag3fLt : (tag &&& 0x3f) < 256 := Nat.lt_of_le_of_lt Nat.and_le_left htagLt
            have hshLt : ((tag &&& 0x3f) <<< 8) < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
            have htargetLt : target < 2 ^ 64 := Nat.or_lt_two_pow hshLt (by omega)
            have hmask1 : BitVec.ofNat 64 (st.cur + 1) &&& 0x1ff#64 = BitVec.ofNat 64 (st.cur + 1) :=
              bv64_ofNat_and_mask (Or.inl rfl) (by omega)
            have hcur1ToNat : (BitVec.ofNat 64 (st.cur + 1)).toNat = st.cur + 1 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hio18 : fs18.slots 0x08 = 0x20000#64 := by rw [hslot18]; exact hinv.slot_io
            have htarget_bv :
                (((BitVec.ofNat 64 tag &&& 0x3f#64) <<< (8 : Nat)) ||| BitVec.ofNat 64 b2) =
                  BitVec.ofNat 64 target := by
              rw [bv64_ofNat_and (by omega) (by decide), bv64_ofNat_shl8 htag3fLt,
                  bv64_ofNat_or hshLt (by omega)]
            have hult_t : evalCond .ult (flagsOfSub (BitVec.ofNat 64 target) (BitVec.ofNat 64 st.cur)) =
                decide (target < st.cur) := by
              rw [evalCond_ult_sub, bv64_ofNat_ult htargetLt (by omega)]
            have hule_t : evalCond .ule (flagsOfSub 0xc#64 (BitVec.ofNat 64 target)) =
                decide (12 ≤ target) := by
              rw [evalCond_ule_sub, bv64_ofNat_ule (by decide) htargetLt]
            have h19 : ∃ fs19, UnivReach .dns op input fs18 fs19 ∧
                fs19.pc = (if (target < st.cur && target ≥ 12) then 0x296 else 0x2c1) ∧
                fs19.regs.r13 = BitVec.ofNat 64 input.length ∧ fs19.regs.rbx = BitVec.ofNat 64 step ∧
                fs19.regs.r9 = 0#64 ∧ fs19.regs.r8 = BitVec.ofNat 64 st.cur ∧
                fs19.regs.r10 = BitVec.ofNat 64 st.nameLen ∧ fs19.regs.r12 = BitVec.ofNat 64 target ∧
                fs19.regs.r14 = (if st.jumped then 1#64 else 0#64) ∧
                fs19.slots 0x10 = fs.slots 0x10 ∧ fs19.slots 0x18 = fs.slots 0x18 ∧
                fs19.slots 0x60 = 0x10000#64 ∧ fs19.slots 0x08 = 0x20000#64 ∧
                fs19.slots 0x48 = BitVec.ofNat 64 qd ∧ fs19.slots 0x68 = BitVec.ofNat 64 totalRrs ∧
                fs19.slots 0x50 = BitVec.ofNat 64 totalRecs ∧ fs19.slots 0x40 = BitVec.ofNat 64 recIdx ∧
                fs19.slots 0x38 = BitVec.ofNat 64 off := by
              apply dnsStep_ex hLen4097 19 rfl hpc18
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                UnivParserInst.byteLen, evalAluOp, evalShiftOp, setUnivSlot,
                hpc18, hr12_18, hmask1, hio18, hcur1ToNat, hcur1Lt, hr11_18, hr8_18,
                input_u8_to_bv64, b2, htarget_bv, hult_t, hule_t, setcc_clear_or, setcc_clear_or_ite,
                bv64_ite_and, evalCond_eq_test, bv64_ite_bool_beq0,
                ↓reduceIte, beq_self_eq_true, Bool.and_self, decide_true,
                hr13_18, hrbx_18, hr9_18, hr10_18, hr14_18, hslot18,
                hinv.slot_ctx, hinv.slot_io, hinv.slot_qd, hinv.slot_rrs,
                hinv.slot_recs, hinv.slot_ridx, hinv.slot_off]
              cases h1 : decide (target < st.cur) <;> cases h2 : decide (12 ≤ target) <;> simp
            obtain ⟨fs19, hr19, hpc19, hr13_19, hrbx_19, hr9_19, hr8_19, hr10_19, hr12_19, hr14_19,
              hsw19, hsd19, hsctx19, hsio19, hsqd19, hsrrs19, hsrecs19, hsridx19, hsoff19⟩ := h19
            have htok_comm : (decide (12 ≤ target) && decide (target < st.cur)) =
                (target < st.cur && target ≥ 12) := by
              cases decide (12 ≤ target) <;> cases decide (target < st.cur) <;> rfl
            by_cases htok : (target < st.cur && target ≥ 12) = true
            · simp only [htok, ↓reduceIte] at hpc19
              have h20_to_22 : ∃ fs22, UnivReach .dns op input fs19 fs22 ∧
                  fs22.pc = 0x2b9 ∧ fs22.regs.r13 = BitVec.ofNat 64 input.length ∧
                  fs22.regs.rbx = BitVec.ofNat 64 step ∧ fs22.regs.r9 = 0#64 ∧
                  fs22.regs.r10 = BitVec.ofNat 64 st.nameLen ∧ fs22.regs.r12 = BitVec.ofNat 64 target ∧
                  fs22.regs.r14 = 1#64 ∧
                  fs22.slots 0x10 = BitVec.ofNat 64 (if st.jumped then st.wireEnd else st.cur + 2) ∧
                  fs22.slots 0x18 = 0#64 ∧
                  fs22.slots 0x60 = 0x10000#64 ∧ fs22.slots 0x08 = 0x20000#64 ∧
                  fs22.slots 0x48 = BitVec.ofNat 64 qd ∧ fs22.slots 0x68 = BitVec.ofNat 64 totalRrs ∧
                  fs22.slots 0x50 = BitVec.ofNat 64 totalRecs ∧ fs22.slots 0x40 = BitVec.ofNat 64 recIdx ∧
                  fs22.slots 0x38 = BitVec.ofNat 64 off := by
                have hsd0 : fs19.slots 0x18 = 0#64 := by
                  rw [hsd19, hinv.slot_done herr0, hdone0]; rfl
                cases hjmp : st.jumped
                · have h20 : ∃ fs20, UnivReach .dns op input fs19 fs20 ∧
                      fs20.pc = 0x2a0 ∧ fs20.regs = fs19.regs ∧ fs20.slots = fs19.slots := by
                    apply dnsStep_ex hLen4097 20 rfl hpc19
                    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
                      hpc19, hr14_19, hjmp, evalCond_ne_sub, ↓reduceIte]
                  obtain ⟨fs20, hr20, hpc20, hreg20, hslot20⟩ := h20
                  have h21 : ∃ fs22, UnivReach .dns op input fs20 fs22 ∧
                      fs22.pc = 0x2b9 ∧ fs22.regs.r13 = BitVec.ofNat 64 input.length ∧
                      fs22.regs.rbx = BitVec.ofNat 64 step ∧ fs22.regs.r9 = 0#64 ∧
                      fs22.regs.r10 = BitVec.ofNat 64 st.nameLen ∧ fs22.regs.r12 = BitVec.ofNat 64 target ∧
                      fs22.regs.r14 = 1#64 ∧ fs22.slots 0x10 = BitVec.ofNat 64 (st.cur + 2) ∧
                      fs22.slots 0x18 = 0#64 ∧
                      fs22.slots 0x60 = 0x10000#64 ∧ fs22.slots 0x08 = 0x20000#64 ∧
                      fs22.slots 0x48 = BitVec.ofNat 64 qd ∧ fs22.slots 0x68 = BitVec.ofNat 64 totalRrs ∧
                      fs22.slots 0x50 = BitVec.ofNat 64 totalRecs ∧ fs22.slots 0x40 = BitVec.ofNat 64 recIdx ∧
                      fs22.slots 0x38 = BitVec.ofNat 64 off := by
                    apply dnsStep_ex hLen4097 21 rfl hpc20
                    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                      UnivParserInst.byteLen, evalAluOp, setUnivSlot, hpc20, hreg20, hslot20,
                      hr8_19, bv64_ofNat_add, ↓reduceIte, hr13_19, hrbx_19, hr9_19, hr10_19, hr12_19, hsd0, hsctx19, hsio19, hsqd19, hsrrs19, hsrecs19, hsridx19, hsoff19]
                  obtain ⟨fs22, hr21, rest⟩ := h21
                  exact ⟨fs22, hr20.trans hr21, by simpa [hjmp] using rest⟩
                · apply dnsStep_ex hLen4097 20 rfl hpc19
                  simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
                    hr14_19, hjmp, evalCond_ne_sub, ↓reduceIte, hr13_19, hrbx_19, hr9_19, hr10_19, hr12_19, hjmp, hr14_19, hsw19, hinv.slot_wend herr0, hsd0, hsctx19, hsio19, hsqd19, hsrrs19, hsrecs19, hsridx19, hsoff19]
              obtain ⟨fs22, hr22a, hpc22, hr13_22, hrbx_22, hr9_22, hr10_22, hr12_22, hr14_22,
                hsw22, hsd22, hsctx22, hsio22, hsqd22, hsrrs22, hsrecs22, hsridx22, hsoff22⟩ := h20_to_22
              have h22 : ∃ fs24, UnivReach .dns op input fs22 fs24 ∧
                  fs24.pc = 0x2c8 ∧ fs24.regs.r13 = BitVec.ofNat 64 input.length ∧
                  fs24.regs.rbx = BitVec.ofNat 64 step ∧ fs24.regs.r9 = 0#64 ∧
                  fs24.regs.r8 = BitVec.ofNat 64 target ∧ fs24.regs.r10 = BitVec.ofNat 64 st.nameLen ∧
                  fs24.regs.r14 = 1#64 ∧ fs24.slots = fs22.slots := by
                apply dnsStep_ex hLen4097 22 rfl hpc22
                simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                  UnivParserInst.byteLen, ↓reduceIte, hr13_22, hrbx_22, hr9_22, hr12_22, hr10_22, hr14_22]
              obtain ⟨fs24, hr24a, hpc24, hr13_24, hrbx_24, hr9_24, hr8_24, hr10_24, hr14_24, hslot24⟩ := h22
              have hr24b := dns_tail_24 (op := op) (input := input) hLen4097 hpc24
              refine ⟨_, ((((((((hr7.trans hr8).trans hr9).trans hr10).trans hr17).trans hr18).trans hr19).trans hr22a).trans hr24a).trans hr24b, ?_⟩
              have hst_eq : dnsNameStep (input.map UInt8.toNat) st =
                  { st with cur := target, jumped := true,
                            wireEnd := if st.jumped then st.wireEnd else st.cur + 2 } := by
                unfold dnsNameStep
                have htok' : (decide (12 ≤ (((input.map UInt8.toNat).getD st.cur 0 &&& 63) <<< 8 |||
                    (input.map UInt8.toNat).getD (st.cur + 1) 0)) &&
                    decide ((((input.map UInt8.toNat).getD st.cur 0 &&& 63) <<< 8 |||
                    (input.map UInt8.toNat).getD (st.cur + 1) 0) < st.cur)) = true := by
                  rw [htok_comm]; exact htok
                simp only [hstop, Bool.false_eq_true, ↓reduceIte, hpktLen, hcurGe,
                  show ((input.map UInt8.toNat).getD st.cur 0 == 0) = false from htagNe0,
                  show ((input.map UInt8.toNat).getD st.cur 0 &&& 0xC0) = 0xC0 from hptr,
                  beq_self_eq_true, hcur1, htok']
                rfl
              rw [hst_eq]
              exact ⟨rfl, by simp [UnivParserRegs.set, hr13_24],
                by simp [UnivParserRegs.set, hrbx_24, hstep_inc],
                by simp [UnivParserRegs.set, hr9_24, herr0],
                fun _ => by simp [UnivParserRegs.set, hr8_24],
                fun _ => by simp [UnivParserRegs.set, hr10_24],
                fun _ => by simp [UnivParserRegs.set, hr14_24],
                fun _ => by simpa [hslot24] using hsw22,
                fun _ => by simpa [hslot24, hdone0] using hsd22,
                by simpa [hslot24] using hsctx22, by simpa [hslot24] using hsio22,
                by simpa [hslot24] using hsqd22, by simpa [hslot24] using hsrrs22,
                by simpa [hslot24] using hsrecs22, by simpa [hslot24] using hsridx22,
                by simpa [hslot24] using hsoff22⟩
            · simp only [htok, Bool.false_eq_true, ↓reduceIte] at hpc19
              have h23 : ∃ fs23, UnivReach .dns op input fs19 fs23 ∧
                  fs23.pc = 0x2c8 ∧ fs23.regs.r13 = BitVec.ofNat 64 input.length ∧
                  fs23.regs.rbx = BitVec.ofNat 64 step ∧ fs23.regs.r9 = BitVec.ofInt 64 (-3) ∧
                  fs23.slots = fs19.slots := by
                apply dnsStep_ex hLen4097 23 rfl hpc19
                simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen, hpc19, ↓reduceIte, hr13_19, hrbx_19]
              obtain ⟨fs23, hr23, hpc23, hr13_23, hrbx_23, hr9_23, hslot23⟩ := h23
              have hr24 := dns_tail_24 (op := op) (input := input) hLen4097 hpc23
              refine ⟨_, (((((((hr7.trans hr8).trans hr9).trans hr10).trans hr17).trans hr18).trans hr19).trans hr23).trans hr24, ?_⟩
              have hst_eq : dnsNameStep (input.map UInt8.toNat) st = { st with err := -3 } := by
                unfold dnsNameStep
                have htok' : (decide (12 ≤ (((input.map UInt8.toNat).getD st.cur 0 &&& 63) <<< 8 |||
                    (input.map UInt8.toNat).getD (st.cur + 1) 0)) &&
                    decide ((((input.map UInt8.toNat).getD st.cur 0 &&& 63) <<< 8 |||
                    (input.map UInt8.toNat).getD (st.cur + 1) 0) < st.cur)) = false := by
                  rw [htok_comm]; exact Bool.eq_false_iff.mpr htok
                simp only [hstop, Bool.false_eq_true, ↓reduceIte, hpktLen, hcurGe,
                  show ((input.map UInt8.toNat).getD st.cur 0 == 0) = false from htagNe0,
                  show ((input.map UInt8.toNat).getD st.cur 0 &&& 0xC0) = 0xC0 from hptr,
                  beq_self_eq_true, hcur1, htok']
              rw [hst_eq]
              exact ⟨rfl, by simp [UnivParserRegs.set, hr13_23],
                by simp [UnivParserRegs.set, hrbx_23, hstep_inc],
                by simp [UnivParserRegs.set, hr9_23],
                fun h0 => by simp at h0, fun h0 => by simp at h0, fun h0 => by simp at h0,
                fun h0 => by simp at h0, fun h0 => by simp at h0,
                by simpa [hslot23] using hsctx19, by simpa [hslot23] using hsio19,
                by simpa [hslot23] using hsqd19, by simpa [hslot23] using hsrrs19,
                by simpa [hslot23] using hsrecs19, by simpa [hslot23] using hsridx19,
                by simpa [hslot23] using hsoff19⟩
        · -- Not a compression pointer: #17 jumps to #27 @ 0x2d9
          have hptrF : ((tag &&& 0xc0) == 0xc0) = false := beq_eq_false_iff_ne.mpr hptr
          have h17c : evalCond .ne (flagsOfSub (BitVec.ofNat 64 (tag &&& 0xc0)) 0xc0#64) = true := by
            rw [evalCond_ne_sub, bv64_ofNat_beq htopLt (by decide), hptrF]; rfl
          have h17 : ∃ fs17, UnivReach .dns op input fs10 fs17 ∧
              fs17.pc = 0x2d9 ∧ fs17.regs.r13 = BitVec.ofNat 64 input.length ∧
              fs17.regs.rbx = BitVec.ofNat 64 step ∧ fs17.regs.r9 = 0#64 ∧
              fs17.regs.r8 = BitVec.ofNat 64 st.cur ∧ fs17.regs.r10 = BitVec.ofNat 64 st.nameLen ∧
              fs17.regs.r11 = BitVec.ofNat 64 tag ∧ fs17.regs.r15 = BitVec.ofNat 64 (tag &&& 0xc0) ∧
              fs17.regs.r14 = (if st.jumped then 1#64 else 0#64) ∧ fs17.slots = fs.slots := by
            apply dnsStep_ex hLen4097 17 rfl hpc10
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, evalAluOp, hr11_10, htop, h17c, ↓reduceIte, hr13_10, hrbx_10, hr9_10, hr8_10, hr10_10, hr11_10, hr14_10, hslot10]
          obtain ⟨fs17, hr17, hpc17, hr13_17, hrbx_17, hr9_17, hr8_17, hr10_17, hr11_17, hr15_17, hr14_17, hslot17⟩ := h17
          by_cases hlbl : (tag &&& 0xc0) = 0
          · have h27 : ∃ fs27, UnivReach .dns op input fs17 fs27 ∧
                fs27.pc = 0x2e3 ∧ fs27.regs = fs17.regs ∧ fs27.slots = fs17.slots := by
              apply dnsStep_ex hLen4097 27 rfl hpc17
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
                hpc17, hr15_17, hlbl, evalCond_ne_sub, ↓reduceIte]
            obtain ⟨fs27, hr27, hpc27, hreg27, hslot27⟩ := h27
            have hstep_bv : BitVec.ofNat 64 tag + 1#64 = BitVec.ofNat 64 (tag + 1) := bv64_ofNat_add tag 1
            have hnc_bv : BitVec.ofNat 64 st.cur + BitVec.ofNat 64 (tag + 1) =
                BitVec.ofNat 64 (st.cur + (tag + 1)) := bv64_ofNat_add st.cur (tag + 1)
            by_cases hncGt : st.cur + (tag + 1) > input.length
            · have h28c : evalCond .ugt (flagsOfSub (BitVec.ofNat 64 (st.cur + (tag + 1))) (BitVec.ofNat 64 input.length)) = true := by
                rw [evalCond_ugt_sub, bv64_ofNat_ult (by omega) (by omega)]
                exact decide_eq_true hncGt
              have h28 : ∃ fs28, UnivReach .dns op input fs27 fs28 ∧
                  fs28.pc = 0x324 ∧ fs28.regs.r13 = BitVec.ofNat 64 input.length ∧
                  fs28.regs.rbx = BitVec.ofNat 64 step ∧ fs28.slots = fs.slots := by
                apply dnsStep_ex hLen4097 28 rfl hpc27
                simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                  UnivParserInst.byteLen, evalAluOp, hreg27, hr11_17, hr8_17, hr13_17, hstep_bv, hnc_bv, h28c, ↓reduceIte, hr13_17, hrbx_17, hslot27.trans hslot17]
              obtain ⟨fs28, hr28, hpc28, hr13_28, hrbx_28, hslot28⟩ := h28
              have h33 : ∃ fs33, UnivReach .dns op input fs28 fs33 ∧
                  fs33.pc = 0x32b ∧ fs33.regs.r13 = BitVec.ofNat 64 input.length ∧
                  fs33.regs.rbx = BitVec.ofNat 64 step ∧ fs33.regs.r9 = BitVec.ofInt 64 (-2) ∧
                  fs33.slots = fs.slots := by
                apply dnsStep_ex hLen4097 33 rfl hpc28
                simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen, hpc28, ↓reduceIte, hr13_28, hrbx_28, hslot28]
              obtain ⟨fs33, hr33, hpc33, hr13_33, hrbx_33, hr9_33, hslot33⟩ := h33
              have hr34 := dns_tail_34 (op := op) (input := input) hLen4097 hpc33
              refine ⟨_, (((((((hr7.trans hr8).trans hr9).trans hr10).trans hr17).trans hr27).trans hr28).trans hr33).trans hr34, ?_⟩
              have hst_eq : dnsNameStep (input.map UInt8.toNat) st = { st with err := -2 } := by
                unfold dnsNameStep
                dsimp only [tag] at hncGt
                simp only [hstop, Bool.false_eq_true, ↓reduceIte, hpktLen, hcurGe,
                  show ((input.map UInt8.toNat).getD st.cur 0 == 0) = false from htagNe0,
                  show ((input.map UInt8.toNat).getD st.cur 0 &&& 0xC0) = 0 from hlbl,
                  show (0 == 0xC0) = false from rfl,
                  beq_self_eq_true, hncGt]
              rw [hst_eq]
              exact ⟨rfl, by simp [UnivParserRegs.set, hr13_33],
                by simp [UnivParserRegs.set, hrbx_33, hstep_inc],
                by simp [UnivParserRegs.set, hr9_33],
                fun h0 => by simp at h0, fun h0 => by simp at h0, fun h0 => by simp at h0,
                fun h0 => by simp at h0, fun h0 => by simp at h0,
                by simpa [hslot33] using hinv.slot_ctx, by simpa [hslot33] using hinv.slot_io,
                by simpa [hslot33] using hinv.slot_qd, by simpa [hslot33] using hinv.slot_rrs,
                by simpa [hslot33] using hinv.slot_recs, by simpa [hslot33] using hinv.slot_ridx,
                by simpa [hslot33] using hinv.slot_off⟩
            · have h28c : evalCond .ugt (flagsOfSub (BitVec.ofNat 64 (st.cur + (tag + 1))) (BitVec.ofNat 64 input.length)) = false := by
                rw [evalCond_ugt_sub, bv64_ofNat_ult (by omega) (by omega)]
                exact decide_eq_false hncGt
              have h28 : ∃ fs28, UnivReach .dns op input fs27 fs28 ∧
                  fs28.pc = 0x2f9 ∧ fs28.regs.r13 = BitVec.ofNat 64 input.length ∧
                  fs28.regs.rbx = BitVec.ofNat 64 step ∧ fs28.regs.r9 = 0#64 ∧
                  fs28.regs.r8 = BitVec.ofNat 64 st.cur ∧ fs28.regs.r10 = BitVec.ofNat 64 st.nameLen ∧
                  fs28.regs.r11 = BitVec.ofNat 64 (st.cur + (tag + 1)) ∧
                  fs28.regs.r12 = BitVec.ofNat 64 (tag + 1) ∧
                  fs28.regs.r14 = (if st.jumped then 1#64 else 0#64) ∧ fs28.slots = fs.slots := by
                apply dnsStep_ex hLen4097 28 rfl hpc27
                simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                  UnivParserInst.byteLen, evalAluOp, hpc27, hreg27, hr11_17, hr8_17, hr13_17,
                  hstep_bv, hnc_bv, h28c, Bool.false_eq_true, ↓reduceIte, hr13_17, hrbx_17, hr9_17, hr8_17, hr10_17, hr14_17, hslot27.trans hslot17]
              obtain ⟨fs28, hr28, hpc28, hr13_28, hrbx_28, hr9_28, hr8_28, hr10_28, hr11_28, hr12_28, hr14_28, hslot28⟩ := h28
              have hnl2_bv : BitVec.ofNat 64 st.nameLen + BitVec.ofNat 64 (tag + 1) =
                  BitVec.ofNat 64 (st.nameLen + (tag + 1)) := bv64_ofNat_add st.nameLen (tag + 1)
              by_cases hnl2Gt : st.nameLen + (tag + 1) > 255
              · have h29c : evalCond .uge (flagsOfSub 0xff#64 (BitVec.ofNat 64 (st.nameLen + (tag + 1)))) = false := by
                  rw [evalCond_uge_sub, bv64_ofNat_ule (by omega) (by omega)]
                  exact decide_eq_false (by omega)
                have h29 : ∃ fs29, UnivReach .dns op input fs28 fs29 ∧
                    fs29.pc = 0x310 ∧ fs29.regs.r13 = BitVec.ofNat 64 input.length ∧
                    fs29.regs.rbx = BitVec.ofNat 64 step ∧ fs29.slots = fs.slots := by
                  apply dnsStep_ex hLen4097 29 rfl hpc28
                  simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                    UnivParserInst.byteLen, evalAluOp, hpc28, hr10_28, hr12_28, hnl2_bv, h29c,
                    Bool.false_eq_true, ↓reduceIte, hr13_28, hrbx_28, hslot28]
                obtain ⟨fs29, hr29, hpc29, hr13_29, hrbx_29, hslot29⟩ := h29
                have h30 : ∃ fs30, UnivReach .dns op input fs29 fs30 ∧
                    fs30.pc = 0x31f ∧ fs30.regs.r13 = BitVec.ofNat 64 input.length ∧
                    fs30.regs.rbx = BitVec.ofNat 64 step ∧ fs30.regs.r9 = BitVec.ofInt 64 (-5) ∧
                    fs30.slots = fs.slots := by
                  apply dnsStep_ex hLen4097 30 rfl hpc29
                  simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen, ↓reduceIte, hr13_29, hrbx_29, hslot29]
                obtain ⟨fs30, hr30, hpc30, hr13_30, hrbx_30, hr9_30, hslot30⟩ := h30
                have hr32 := dns_tail_32 (op := op) (input := input) hLen4097 hpc30
                refine ⟨_, ((((((((hr7.trans hr8).trans hr9).trans hr10).trans hr17).trans hr27).trans hr28).trans hr29).trans hr30).trans hr32, ?_⟩
                have hst_eq : dnsNameStep (input.map UInt8.toNat) st = { st with err := -5 } := by
                  unfold dnsNameStep
                  dsimp only [tag] at hncGt hnl2Gt
                  simp only [hstop, Bool.false_eq_true, ↓reduceIte, hpktLen, hcurGe,
                    show ((input.map UInt8.toNat).getD st.cur 0 == 0) = false from htagNe0,
                    show ((input.map UInt8.toNat).getD st.cur 0 &&& 0xC0) = 0 from hlbl,
                    show (0 == 0xC0) = false from rfl,
                    beq_self_eq_true, hncGt, hnl2Gt]
                rw [hst_eq]
                exact ⟨rfl, by simp [UnivParserRegs.set, hr13_30],
                  by simp [UnivParserRegs.set, hrbx_30, hstep_inc],
                  by simp [UnivParserRegs.set, hr9_30],
                  fun h0 => by simp at h0, fun h0 => by simp at h0, fun h0 => by simp at h0,
                  fun h0 => by simp at h0, fun h0 => by simp at h0,
                  by simpa [hslot30] using hinv.slot_ctx, by simpa [hslot30] using hinv.slot_io,
                  by simpa [hslot30] using hinv.slot_qd, by simpa [hslot30] using hinv.slot_rrs,
                  by simpa [hslot30] using hinv.slot_recs, by simpa [hslot30] using hinv.slot_ridx,
                  by simpa [hslot30] using hinv.slot_off⟩
              · have h29c : evalCond .uge (flagsOfSub 0xff#64 (BitVec.ofNat 64 (st.nameLen + (tag + 1)))) = true := by
                  rw [evalCond_uge_sub, bv64_ofNat_ule (by omega) (by omega)]
                  exact decide_eq_true (by omega)
                have h29 : ∃ fs29, UnivReach .dns op input fs28 fs29 ∧
                    fs29.pc = 0x31c ∧ fs29.regs.r13 = BitVec.ofNat 64 input.length ∧
                    fs29.regs.rbx = BitVec.ofNat 64 step ∧ fs29.regs.r9 = 0#64 ∧
                    fs29.regs.r10 = BitVec.ofNat 64 (st.nameLen + (tag + 1)) ∧
                    fs29.regs.r11 = BitVec.ofNat 64 (st.cur + (tag + 1)) ∧
                    fs29.regs.r14 = (if st.jumped then 1#64 else 0#64) ∧ fs29.slots = fs.slots := by
                  apply dnsStep_ex hLen4097 29 rfl hpc28
                  simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                    UnivParserInst.byteLen, evalAluOp, hr10_28, hr12_28, hnl2_bv, h29c, ↓reduceIte, hr13_28, hrbx_28, hr9_28, hr11_28, hr14_28, hslot28]
                obtain ⟨fs29, hr29, hpc29, hr13_29, hrbx_29, hr9_29, hr10_29, hr11_29, hr14_29, hslot29⟩ := h29
                have h31 : ∃ fs31, UnivReach .dns op input fs29 fs31 ∧
                    fs31.pc = 0x31f ∧ fs31.regs.r13 = BitVec.ofNat 64 input.length ∧
                    fs31.regs.rbx = BitVec.ofNat 64 step ∧ fs31.regs.r9 = 0#64 ∧
                    fs31.regs.r8 = BitVec.ofNat 64 (st.cur + (tag + 1)) ∧
                    fs31.regs.r10 = BitVec.ofNat 64 (st.nameLen + (tag + 1)) ∧
                    fs31.regs.r14 = (if st.jumped then 1#64 else 0#64) ∧ fs31.slots = fs.slots := by
                  apply dnsStep_ex hLen4097 31 rfl hpc29
                  simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                    UnivParserInst.byteLen, hpc29, ↓reduceIte, hr13_29, hrbx_29, hr9_29, hr11_29, hr10_29, hr14_29, hslot29]
                obtain ⟨fs31, hr31, hpc31, hr13_31, hrbx_31, hr9_31, hr8_31, hr10_31, hr14_31, hslot31⟩ := h31
                have hr32 := dns_tail_32 (op := op) (input := input) hLen4097 hpc31
                refine ⟨_, ((((((((hr7.trans hr8).trans hr9).trans hr10).trans hr17).trans hr27).trans hr28).trans hr29).trans hr31).trans hr32, ?_⟩
                have hst_eq : dnsNameStep (input.map UInt8.toNat) st =
                    { st with cur := st.cur + (tag + 1), nameLen := st.nameLen + (tag + 1) } := by
                  unfold dnsNameStep
                  dsimp only [tag] at hncGt hnl2Gt
                  simp only [hstop, Bool.false_eq_true, ↓reduceIte, hpktLen, hcurGe,
                    show ((input.map UInt8.toNat).getD st.cur 0 == 0) = false from htagNe0,
                    show ((input.map UInt8.toNat).getD st.cur 0 &&& 0xC0) = 0 from hlbl,
                    show (0 == 0xC0) = false from rfl,
                    beq_self_eq_true, hncGt, hnl2Gt]
                  rfl
                rw [hst_eq]
                exact ⟨rfl, by simp [UnivParserRegs.set, hr13_31],
                  by simp [UnivParserRegs.set, hrbx_31, hstep_inc],
                  by simp [UnivParserRegs.set, hr9_31, herr0],
                  fun _ => by simp [UnivParserRegs.set, hr8_31],
                  fun _ => by simp [UnivParserRegs.set, hr10_31],
                  fun _ => by simp [UnivParserRegs.set, hr14_31],
                  fun _ => by simpa [hslot31] using hinv.slot_wend herr0,
                  fun _ => by simpa [hslot31] using hinv.slot_done herr0,
                  by simpa [hslot31] using hinv.slot_ctx, by simpa [hslot31] using hinv.slot_io,
                  by simpa [hslot31] using hinv.slot_qd, by simpa [hslot31] using hinv.slot_rrs,
                  by simpa [hslot31] using hinv.slot_recs, by simpa [hslot31] using hinv.slot_ridx,
                  by simpa [hslot31] using hinv.slot_off⟩
          · have hlblF : ((tag &&& 0xc0) == 0) = false := beq_eq_false_iff_ne.mpr hlbl
            have h27c : evalCond .ne (flagsOfSub (BitVec.ofNat 64 (tag &&& 0xc0)) 0#64) = true := by
              rw [evalCond_ne_sub, bv64_ofNat_beq htopLt (by decide), hlblF]; rfl
            have h27 : ∃ fs27, UnivReach .dns op input fs17 fs27 ∧
                fs27.pc = 0x330 ∧ fs27.regs = fs17.regs ∧ fs27.slots = fs17.slots := by
              apply dnsStep_ex hLen4097 27 rfl hpc17
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
                hr15_17, h27c, ↓reduceIte]
            obtain ⟨fs27, hr27, hpc27, hreg27, hslot27⟩ := h27
            have h35 : ∃ fs35, UnivReach .dns op input fs27 fs35 ∧
                fs35.pc = 0x337 ∧ fs35.regs.r13 = BitVec.ofNat 64 input.length ∧
                fs35.regs.rbx = BitVec.ofNat 64 step ∧ fs35.regs.r9 = BitVec.ofInt 64 (-4) ∧
                fs35.slots = fs.slots := by
              apply dnsStep_ex hLen4097 35 rfl hpc27
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen, hpc27, ↓reduceIte, hreg27, hr13_17, hreg27, hrbx_17, hslot27.trans hslot17]
            obtain ⟨fs35, hr35, hpc35, hr13_35, hrbx_35, hr9_35, hslot35⟩ := h35
            have hr36 := dns_tail_36 (op := op) (input := input) hLen4097 hpc35
            refine ⟨_, ((((((hr7.trans hr8).trans hr9).trans hr10).trans hr17).trans hr27).trans hr35).trans hr36, ?_⟩
            have hst_eq : dnsNameStep (input.map UInt8.toNat) st = { st with err := -4 } := by
              unfold dnsNameStep
              simp only [hstop, Bool.false_eq_true, ↓reduceIte, hpktLen, hcurGe,
                show ((input.map UInt8.toNat).getD st.cur 0 == 0) = false from htagNe0,
                show ((input.map UInt8.toNat).getD st.cur 0 &&& 0xC0 == 0xC0) = false from hptrF,
                show ((input.map UInt8.toNat).getD st.cur 0 &&& 0xC0 == 0) = false from hlblF]
            rw [hst_eq]
            exact ⟨rfl, by simp [UnivParserRegs.set, hr13_35],
              by simp [UnivParserRegs.set, hrbx_35, hstep_inc],
              by simp [UnivParserRegs.set, hr9_35],
              fun h0 => by simp at h0, fun h0 => by simp at h0, fun h0 => by simp at h0,
              fun h0 => by simp at h0, fun h0 => by simp at h0,
              by simpa [hslot35] using hinv.slot_ctx, by simpa [hslot35] using hinv.slot_io,
              by simpa [hslot35] using hinv.slot_qd, by simpa [hslot35] using hinv.slot_rrs,
              by simpa [hslot35] using hinv.slot_recs, by simpa [hslot35] using hinv.slot_ridx,
              by simpa [hslot35] using hinv.slot_off⟩

/-- Induction over `k` steps of the DNS name-walk loop. -/
private theorem dns_name_walk_loop {op : BitVec 64} {input : List UInt8}
    (hLenLo : 12 ≤ input.length) (hLenHi : input.length ≤ 512)
    {qd totalRrs totalRecs recIdx off : Nat} :
    ∀ (k step : Nat) (st : DnsNameState) (fs : UnivParserFrame),
      step + k = 64 →
      UnivDnsNameWF input.length st →
      UnivDnsNameInv input.length qd totalRrs totalRecs recIdx off step st fs →
      ∃ fs', UnivReach .dns op input fs fs' ∧
        UnivDnsNameInv input.length qd totalRrs totalRecs recIdx off 64
          (dnsWalkNameFuel (input.map UInt8.toNat) k st) fs'
  | 0, step, st, fs, hsum, _, hinv => by
    have hs64 : step = 64 := by omega
    subst hs64
    exact ⟨fs, .refl, hinv⟩
  | k + 1, step, st, fs, hsum, hwf, hinv => by
    obtain ⟨fs1, hr1, hinv1⟩ :=
      dns_name_step_run hLenLo hLenHi (by omega : step < 64) hwf hinv
    have hwf1 : UnivDnsNameWF input.length (dnsNameStep (input.map UInt8.toNat) st) := by
      have hpkt : (input.map UInt8.toNat).length = input.length := List.length_map _
      rw [← hpkt] at hwf ⊢
      exact dnsNameStep_wf (input.map UInt8.toNat) st hwf
    obtain ⟨fs2, hr2, hinv2⟩ :=
      dns_name_walk_loop hLenLo hLenHi k (step + 1) _ fs1 (by omega) hwf1 hinv1
    exact ⟨fs2, hr1.trans hr2, hinv2⟩

/-- Outer DNS record loop back-edge `#54 @ 0x42a` (`inc [rbp-0x40]; jmp 0x124`). -/
private theorem dns_rec_tail_54 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {len qd totalRrs totalRecs recIdx off : Nat} {err : Int} {fs : UnivParserFrame}
    (hpc : fs.pc = 0x42a)
    (hr13 : fs.regs.r13 = BitVec.ofNat 64 len) (hr9 : fs.regs.r9 = BitVec.ofInt 64 err)
    (hctx : fs.slots 0x60 = 0x10000#64) (hio : fs.slots 0x08 = 0x20000#64)
    (hqd : fs.slots 0x48 = BitVec.ofNat 64 qd) (hrrs : fs.slots 0x68 = BitVec.ofNat 64 totalRrs)
    (hrecs : fs.slots 0x50 = BitVec.ofNat 64 totalRecs)
    (hridx : fs.slots 0x40 = BitVec.ofNat 64 recIdx)
    (hoff : fs.slots 0x38 = BitVec.ofNat 64 off) :
    ∃ fs', UnivReach .dns op input fs fs' ∧
      UnivDnsRecInv len qd totalRrs totalRecs (recIdx + 1) off err fs' := by
  apply dnsStep_ex hLen 54 rfl hpc
  simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
    UnivParserInst.byteLen, setUnivSlot, ↓reduceIte]
  exact ⟨rfl, hr13, hr9, by simp [setUnivSlot, hctx], by simp [setUnivSlot, hio],
    by simp [setUnivSlot, hqd], by simp [setUnivSlot, hrrs], by simp [setUnivSlot, hrecs],
    by simp [setUnivSlot, hridx, bv64_ofNat_add], by simp [setUnivSlot, hoff]⟩

private theorem dns_rec_tail_52 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {len qd totalRrs totalRecs recIdx off : Nat} {err : Int} {fs : UnivParserFrame}
    (hpc : fs.pc = 0x41e)
    (hr13 : fs.regs.r13 = BitVec.ofNat 64 len) (hr9 : fs.regs.r9 = BitVec.ofInt 64 err)
    (hctx : fs.slots 0x60 = 0x10000#64) (hio : fs.slots 0x08 = 0x20000#64)
    (hqd : fs.slots 0x48 = BitVec.ofNat 64 qd) (hrrs : fs.slots 0x68 = BitVec.ofNat 64 totalRrs)
    (hrecs : fs.slots 0x50 = BitVec.ofNat 64 totalRecs)
    (hridx : fs.slots 0x40 = BitVec.ofNat 64 recIdx)
    (hoff : fs.slots 0x38 = BitVec.ofNat 64 off) :
    ∃ fs', UnivReach .dns op input fs fs' ∧
      UnivDnsRecInv len qd totalRrs totalRecs (recIdx + 1) off err fs' := by
  have h1 : UnivReach .dns op input fs { fs with pc := 0x42a } :=
    dnsStepBlk hLen 52 rfl hpc (by simp [runUnivBlock, fastStep])
  obtain ⟨fs', h2, hinv⟩ := dns_rec_tail_54 hLen (fs := { fs with pc := 0x42a }) rfl
    hr13 hr9 hctx hio hqd hrrs hrecs hridx hoff
  exact ⟨fs', h1.trans h2, hinv⟩

private theorem dns_rec_tail_50 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {len qd totalRrs totalRecs recIdx off : Nat} {err : Int} {fs : UnivParserFrame}
    (hpc : fs.pc = 0x412)
    (hr13 : fs.regs.r13 = BitVec.ofNat 64 len) (hr9 : fs.regs.r9 = BitVec.ofInt 64 err)
    (hctx : fs.slots 0x60 = 0x10000#64) (hio : fs.slots 0x08 = 0x20000#64)
    (hqd : fs.slots 0x48 = BitVec.ofNat 64 qd) (hrrs : fs.slots 0x68 = BitVec.ofNat 64 totalRrs)
    (hrecs : fs.slots 0x50 = BitVec.ofNat 64 totalRecs)
    (hridx : fs.slots 0x40 = BitVec.ofNat 64 recIdx)
    (hoff : fs.slots 0x38 = BitVec.ofNat 64 off) :
    ∃ fs', UnivReach .dns op input fs fs' ∧
      UnivDnsRecInv len qd totalRrs totalRecs (recIdx + 1) off err fs' := by
  have h1 : UnivReach .dns op input fs { fs with pc := 0x41e } :=
    dnsStepBlk hLen 50 rfl hpc (by simp [runUnivBlock, fastStep])
  obtain ⟨fs', h2, hinv⟩ := dns_rec_tail_52 hLen (fs := { fs with pc := 0x41e }) rfl
    hr13 hr9 hctx hio hqd hrrs hrecs hridx hoff
  exact ⟨fs', h1.trans h2, hinv⟩

private theorem dns_rec_tail_45 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {len qd totalRrs totalRecs recIdx off : Nat} {err : Int} {fs : UnivParserFrame}
    (hpc : fs.pc = 0x39a)
    (hr13 : fs.regs.r13 = BitVec.ofNat 64 len) (hr9 : fs.regs.r9 = BitVec.ofInt 64 err)
    (hctx : fs.slots 0x60 = 0x10000#64) (hio : fs.slots 0x08 = 0x20000#64)
    (hqd : fs.slots 0x48 = BitVec.ofNat 64 qd) (hrrs : fs.slots 0x68 = BitVec.ofNat 64 totalRrs)
    (hrecs : fs.slots 0x50 = BitVec.ofNat 64 totalRecs)
    (hridx : fs.slots 0x40 = BitVec.ofNat 64 recIdx)
    (hoff : fs.slots 0x38 = BitVec.ofNat 64 off) :
    ∃ fs', UnivReach .dns op input fs fs' ∧
      UnivDnsRecInv len qd totalRrs totalRecs (recIdx + 1) off err fs' := by
  have h1 : UnivReach .dns op input fs { fs with pc := 0x41e } :=
    dnsStepBlk hLen 45 rfl hpc (by simp [runUnivBlock, fastStep])
  obtain ⟨fs', h2, hinv⟩ := dns_rec_tail_52 hLen (fs := { fs with pc := 0x41e }) rfl
    hr13 hr9 hctx hio hqd hrrs hrecs hridx hoff
  exact ⟨fs', h1.trans h2, hinv⟩

/-- Error-carry induction for the DNS outer record loop (`0x124 → 0x446`). -/
private theorem dns_rec_loop_err {op : BitVec 64} {input : List UInt8}
    (hLenLo : 12 ≤ input.length) (hLenHi : input.length ≤ 512)
    {qd totalRrs totalRecs : Nat} (hRecsLe : totalRecs ≤ 128)
    {err : Int} (herrLo : -5 ≤ err) (herrHi : err ≤ 0) (herrNe : err ≠ 0) :
    ∀ (rem recIdx off : Nat) (fs : UnivParserFrame),
      recIdx + rem = totalRecs →
      UnivDnsRecInv input.length qd totalRrs totalRecs recIdx off err fs →
      ∃ fs', UnivReach .dns op input fs fs' ∧
        fs'.pc = 0x446 ∧ fs'.regs.r9 = BitVec.ofInt 64 err ∧
        fs'.slots 0x60 = 0x10000#64 ∧ fs'.slots 0x48 = BitVec.ofNat 64 qd ∧
        fs'.slots 0x68 = BitVec.ofNat 64 totalRrs ∧ fs'.slots 0x38 = BitVec.ofNat 64 off
  | 0, recIdx, off, fs, hsum, hinv => by
    have hLen4097 : input.length ≤ 4097 := by omega
    have heq : recIdx = totalRecs := by omega
    subst heq
    have h4c : evalCond .uge (flagsOfSub (BitVec.ofNat 64 recIdx) (BitVec.ofNat 64 recIdx)) = true := by
      rw [evalCond_uge_sub]; simp
    have h4 : ∃ fs4, UnivReach .dns op input fs fs4 ∧ fs4.pc = 0x43a ∧
        fs4.regs.r9 = BitVec.ofInt 64 err ∧ fs4.slots = fs.slots := by
      apply dnsStep_ex hLen4097 4 rfl hinv.pc_eq
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
        UnivParserInst.byteLen, hinv.slot_ridx, hinv.slot_recs, h4c, ↓reduceIte, hinv.r9_err]
    obtain ⟨fs4, hr4, hpc4, hr9_4, hslot4⟩ := h4
    have h55 : UnivReach .dns op input fs4 { fs4 with pc := 0x446 } :=
      dnsStepBlk hLen4097 55 rfl hpc4 (by simp [runUnivBlock, fastStep])
    exact ⟨_, hr4.trans h55, rfl, hr9_4,
      by simpa [hslot4] using hinv.slot_ctx, by simpa [hslot4] using hinv.slot_qd,
      by simpa [hslot4] using hinv.slot_rrs, by simpa [hslot4] using hinv.slot_off⟩
  | rem + 1, recIdx, off, fs, hsum, hinv => by
    have hLen4097 : input.length ≤ 4097 := by omega
    have h4c : evalCond .uge (flagsOfSub (BitVec.ofNat 64 recIdx) (BitVec.ofNat 64 totalRecs)) = false := by
      rw [evalCond_uge_sub, bv64_ofNat_ule (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have h4 : ∃ fs4, UnivReach .dns op input fs fs4 ∧ fs4.pc = 0x135 ∧
        fs4.regs.r13 = BitVec.ofNat 64 input.length ∧ fs4.regs.r9 = BitVec.ofInt 64 err ∧
        fs4.slots = fs.slots := by
      apply dnsStep_ex hLen4097 4 rfl hinv.pc_eq
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
        UnivParserInst.byteLen, hinv.pc_eq, hinv.slot_ridx, hinv.slot_recs, h4c,
        Bool.false_eq_true, ↓reduceIte, hinv.r13_len, hinv.r9_err]
    obtain ⟨fs4, hr4, hpc4, hr13_4, hr9_4, hslot4⟩ := h4
    have h5c : evalCond .ne (flagsOfSub (BitVec.ofInt 64 err) 0#64) = true := by
      rw [evalCond_ne_sub, bv64_ofInt_ne_zero (by omega) (by omega) herrNe]; rfl
    have h5 : ∃ fs5, UnivReach .dns op input fs4 fs5 ∧ fs5.pc = 0x42a ∧
        fs5.regs = fs4.regs ∧ fs5.slots = fs4.slots := by
      apply dnsStep_ex hLen4097 5 rfl hpc4
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen, hr9_4, h5c, ↓reduceIte]
    obtain ⟨fs5, hr5, hpc5, hreg5, hslot5⟩ := h5
    obtain ⟨fsNext, hr54, hinvNext⟩ := dns_rec_tail_54 hLen4097 hpc5
      (by rw [hreg5]; exact hr13_4) (by rw [hreg5]; exact hr9_4)
      (by rw [hslot5, hslot4]; exact hinv.slot_ctx) (by rw [hslot5, hslot4]; exact hinv.slot_io)
      (by rw [hslot5, hslot4]; exact hinv.slot_qd) (by rw [hslot5, hslot4]; exact hinv.slot_rrs)
      (by rw [hslot5, hslot4]; exact hinv.slot_recs) (by rw [hslot5, hslot4]; exact hinv.slot_ridx)
      (by rw [hslot5, hslot4]; exact hinv.slot_off)
    obtain ⟨fsEnd, hrEnd, hres⟩ :=
      dns_rec_loop_err hLenLo hLenHi hRecsLe herrLo herrHi herrNe rem (recIdx + 1) off fsNext (by omega) hinvNext
    exact ⟨fsEnd, ((hr4.trans hr5).trans hr54).trans hrEnd, hres⟩

/-- Full DNS outer record loop (`0x124 → 0x446`), matching `dnsParseRecordsEnd` bit-for-bit. -/
private theorem dns_rec_loop_run {op : BitVec 64} {input : List UInt8}
    (hLenLo : 12 ≤ input.length) (hLenHi : input.length ≤ 512)
    {qd totalRrs totalRecs : Nat} (hRecsLe : totalRecs ≤ 128) (hqdLe : qd ≤ totalRecs) :
    ∀ (rem recIdx off : Nat) (fs : UnivParserFrame),
      recIdx + rem = totalRecs →
      off ≤ input.length →
      UnivDnsRecInv input.length qd totalRrs totalRecs recIdx off 0 fs →
      let res := dnsParseRecordsEnd (input.map UInt8.toNat) qd totalRrs rem recIdx off
      ∃ fs', UnivReach .dns op input fs fs' ∧
        fs'.pc = 0x446 ∧ fs'.regs.r9 = BitVec.ofInt 64 res.1 ∧
        fs'.slots 0x60 = 0x10000#64 ∧ fs'.slots 0x48 = BitVec.ofNat 64 qd ∧
        fs'.slots 0x68 = BitVec.ofNat 64 totalRrs ∧ fs'.slots 0x38 = BitVec.ofNat 64 res.2
  | 0, recIdx, off, fs, hsum, _, hinv => by
    have hLen4097 : input.length ≤ 4097 := by omega
    have heq : recIdx = totalRecs := by omega
    subst heq
    have h4c : evalCond .uge (flagsOfSub (BitVec.ofNat 64 recIdx) (BitVec.ofNat 64 recIdx)) = true := by
      rw [evalCond_uge_sub]; simp
    have h4 : ∃ fs4, UnivReach .dns op input fs fs4 ∧ fs4.pc = 0x43a ∧
        fs4.regs.r9 = 0#64 ∧ fs4.slots = fs.slots := by
      apply dnsStep_ex hLen4097 4 rfl hinv.pc_eq
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
        UnivParserInst.byteLen, hinv.slot_ridx, hinv.slot_recs, h4c, ↓reduceIte, hinv.r9_err]
    obtain ⟨fs4, hr4, hpc4, hr9_4, hslot4⟩ := h4
    have h55 : UnivReach .dns op input fs4 { fs4 with pc := 0x446 } :=
      dnsStepBlk hLen4097 55 rfl hpc4 (by simp [runUnivBlock, fastStep])
    dsimp only [dnsParseRecordsEnd]
    exact ⟨_, hr4.trans h55, rfl, hr9_4,
      by simpa [hslot4] using hinv.slot_ctx, by simpa [hslot4] using hinv.slot_qd,
      by simpa [hslot4] using hinv.slot_rrs, by simpa [hslot4] using hinv.slot_off⟩
  | rem + 1, recIdx, off, fs, hsum, hoffLe, hinv => by
    have hLen4097 : input.length ≤ 4097 := by omega
    have hpktLen : (input.map UInt8.toNat).length = input.length := List.length_map _
    have h4c : evalCond .uge (flagsOfSub (BitVec.ofNat 64 recIdx) (BitVec.ofNat 64 totalRecs)) = false := by
      rw [evalCond_uge_sub, bv64_ofNat_ule (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have h4 : ∃ fs4, UnivReach .dns op input fs fs4 ∧ fs4.pc = 0x135 ∧
        fs4.regs.r13 = BitVec.ofNat 64 input.length ∧ fs4.regs.r9 = 0#64 ∧
        fs4.slots = fs.slots := by
      apply dnsStep_ex hLen4097 4 rfl hinv.pc_eq
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
        UnivParserInst.byteLen, hinv.pc_eq, hinv.slot_ridx, hinv.slot_recs, h4c,
        Bool.false_eq_true, ↓reduceIte, hinv.r13_len, hinv.r9_err]
    obtain ⟨fs4, hr4, hpc4, hr13_4, hr9_4, hslot4⟩ := h4
    have h5 : ∃ fs5, UnivReach .dns op input fs4 fs5 ∧ fs5.pc = 0x13f ∧
        fs5.regs = fs4.regs ∧ fs5.slots = fs4.slots := by
      apply dnsStep_ex hLen4097 5 rfl hpc4
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
        hpc4, hr9_4, evalCond_ne_sub, ↓reduceIte]
    obtain ⟨fs5, hr5, hpc5, hreg5, hslot5⟩ := h5
    let st0 : DnsNameState := { err := 0, cur := off, nameLen := 0, jumped := false, wireEnd := off, done := false }
    have h6 : ∃ fs6, UnivReach .dns op input fs5 fs6 ∧
        UnivDnsNameInv input.length qd totalRrs totalRecs recIdx off 0 st0 fs6 := by
      apply dnsStep_ex hLen4097 6 rfl hpc5
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
        UnivParserInst.byteLen, setUnivSlot, hpc5, hreg5, hslot5, hslot4, ↓reduceIte]
      exact ⟨rfl, hr13_4, rfl, hr9_4, fun _ => hinv.slot_off, fun _ => rfl, fun _ => rfl,
        fun _ => hinv.slot_off, fun _ => rfl, hinv.slot_ctx, hinv.slot_io,
        hinv.slot_qd, hinv.slot_rrs, hinv.slot_recs, hinv.slot_ridx, hinv.slot_off⟩
    obtain ⟨fs6, hr6, hinv6⟩ := h6
    have hwf0 : UnivDnsNameWF input.length st0 := ⟨by dsimp only [st0]; decide, hoffLe, by dsimp only [st0]; decide, hoffLe⟩
    obtain ⟨fsW, hrW, hinvW⟩ :=
      dns_name_walk_loop hLenLo hLenHi 64 0 st0 fs6 rfl hwf0 hinv6
    let stEnd := dnsWalkNameFuel (input.map UInt8.toNat) 64 st0
    have hwfEnd : UnivDnsNameWF input.length stEnd := by
      have h' := dnsWalkNameFuel_wf (input.map UInt8.toNat) 64 st0 (by rwa [hpktLen])
      rwa [hpktLen] at h'
    have herrRg : -5 ≤ stEnd.err ∧ stEnd.err ≤ 0 := hwfEnd.err_range
    have h7exit : ∃ fs39, UnivReach .dns op input fsW fs39 ∧
        fs39.pc = 0x34b ∧ fs39.regs = fsW.regs ∧ fs39.slots = fsW.slots := by
      apply dnsStep_ex hLen4097 7 rfl hinvW.pc_eq
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
        hinvW.rbx_step, evalCond_uge_sub, ↓reduceIte]
    obtain ⟨fs39, hr39, hpc39, hreg39, hslot39⟩ := h7exit
    have hrPref : UnivReach .dns op input fs fs39 := (((hr4.trans hr5).trans hr6).trans hrW).trans hr39
    unfold dnsParseRecordsEnd
    dsimp only [dnsDecodeName]
    by_cases hne : stEnd.err ≠ 0
    · have h39c : evalCond .ne (flagsOfSub (BitVec.ofInt 64 stEnd.err) 0#64) = true := by
        rw [evalCond_ne_sub, bv64_ofInt_ne_zero (by omega) (by omega) hne]; rfl
      have h39 : ∃ fs54, UnivReach .dns op input fs39 fs54 ∧
          fs54.pc = 0x42a ∧ fs54.regs = fs39.regs ∧ fs54.slots = fs39.slots := by
        apply dnsStep_ex hLen4097 39 rfl hpc39
        have hr9W : fsW.regs.r9 = BitVec.ofInt 64 stEnd.err := hinvW.r9_err
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
          hreg39, hr9W, h39c, ↓reduceIte]
      obtain ⟨fs54, hr54a, hpc54, hreg54, hslot54⟩ := h39
      obtain ⟨fsNext, hr54b, hinvNext⟩ := dns_rec_tail_54 hLen4097 hpc54
        (by rw [hreg54, hreg39]; exact hinvW.r13_len) (by rw [hreg54, hreg39]; exact hinvW.r9_err)
        (by rw [hslot54, hslot39]; exact hinvW.slot_ctx) (by rw [hslot54, hslot39]; exact hinvW.slot_io)
        (by rw [hslot54, hslot39]; exact hinvW.slot_qd) (by rw [hslot54, hslot39]; exact hinvW.slot_rrs)
        (by rw [hslot54, hslot39]; exact hinvW.slot_recs) (by rw [hslot54, hslot39]; exact hinvW.slot_ridx)
        (by rw [hslot54, hslot39]; exact hinvW.slot_off)
      obtain ⟨fsEnd, hrEnd, hres⟩ :=
        dns_rec_loop_err hLenLo hLenHi hRecsLe herrRg.1 herrRg.2 hne rem (recIdx + 1) off fsNext (by omega) hinvNext
      have hneB : (stEnd.err != 0) = true := bne_iff_ne.mpr hne
      have hwalk_eq : dnsWalkNameFuel (input.map UInt8.toNat) 64
          { err := 0, cur := off, nameLen := 0, jumped := false, wireEnd := off, done := false } = stEnd := rfl
      rw [hwalk_eq]
      simp only [hneB, ↓reduceIte]
      exact ⟨fsEnd, ((hrPref.trans hr54a).trans hr54b).trans hrEnd, hres⟩
    · have herr0 : stEnd.err = 0 := Classical.not_not.mp hne
      have hr9W : fsW.regs.r9 = 0#64 := by
        have := hinvW.r9_err; change fsW.regs.r9 = BitVec.ofInt 64 stEnd.err at this
        rw [this, herr0]; rfl
      have h39 : ∃ fs40, UnivReach .dns op input fs39 fs40 ∧
          fs40.pc = 0x355 ∧ fs40.regs = fs39.regs ∧ fs40.slots = fs39.slots := by
        apply dnsStep_ex hLen4097 39 rfl hpc39
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
          hpc39, hreg39, hr9W, evalCond_ne_sub, ↓reduceIte]
      obtain ⟨fs40, hr40, hpc40, hreg40, hslot40⟩ := h39
      have hsdW : fsW.slots 0x18 = (if stEnd.done then 1#64 else 0#64) := hinvW.slot_done herr0
      by_cases hdoneF : stEnd.done = false
      · have h40 : ∃ fs53, UnivReach .dns op input fs40 fs53 ∧
            fs53.pc = 0x423 ∧ fs53.regs = fs40.regs ∧ fs53.slots = fs40.slots := by
          apply dnsStep_ex hLen4097 40 rfl hpc40
          simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
            hslot40, hslot39, hsdW, hdoneF, evalCond_ne_sub, ↓reduceIte]
        obtain ⟨fs53, hr53a, hpc53, hreg53, hslot53⟩ := h40
        have h53 : ∃ fs54, UnivReach .dns op input fs53 fs54 ∧
            fs54.pc = 0x42a ∧ fs54.regs.r13 = BitVec.ofNat 64 input.length ∧
            fs54.regs.r9 = BitVec.ofInt 64 (-3) ∧ fs54.slots = fs53.slots := by
          apply dnsStep_ex hLen4097 53 rfl hpc53
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen, hpc53, ↓reduceIte, hreg53, hreg40, hreg39, hinvW.r13_len]
        obtain ⟨fs54, hr53b, hpc54, hr13_54, hr9_54, hslot54⟩ := h53
        obtain ⟨fsNext, hr54, hinvNext⟩ := dns_rec_tail_54 hLen4097 hpc54 hr13_54 hr9_54
          (by rw [hslot54, hslot53, hslot40, hslot39]; exact hinvW.slot_ctx)
          (by rw [hslot54, hslot53, hslot40, hslot39]; exact hinvW.slot_io)
          (by rw [hslot54, hslot53, hslot40, hslot39]; exact hinvW.slot_qd)
          (by rw [hslot54, hslot53, hslot40, hslot39]; exact hinvW.slot_rrs)
          (by rw [hslot54, hslot53, hslot40, hslot39]; exact hinvW.slot_recs)
          (by rw [hslot54, hslot53, hslot40, hslot39]; exact hinvW.slot_ridx)
          (by rw [hslot54, hslot53, hslot40, hslot39]; exact hinvW.slot_off)
        obtain ⟨fsEnd, hrEnd, hres⟩ :=
          dns_rec_loop_err hLenLo hLenHi hRecsLe (by omega) (by omega) (by omega : (-3 : Int) ≠ 0)
            rem (recIdx + 1) off fsNext (by omega) hinvNext
        have hwalk_eq : dnsWalkNameFuel (input.map UInt8.toNat) 64
            { err := 0, cur := off, nameLen := 0, jumped := false, wireEnd := off, done := false } = stEnd := rfl
        rw [hwalk_eq]
        simp only [herr0, hdoneF, bne_self_eq_false, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
          show ((-3 : Int) != 0) = true by decide]
        exact ⟨fsEnd, ((((hrPref.trans hr40).trans hr53a).trans hr53b).trans hr54).trans hrEnd, hres⟩
      · have hdoneT : stEnd.done = true := by cases h : stEnd.done <;> simp_all
        let nextOff := stEnd.wireEnd
        have hnextLe : nextOff ≤ input.length := hwfEnd.wireEnd_le
        have h40 : ∃ fs41, UnivReach .dns op input fs40 fs41 ∧
            fs41.pc = 0x360 ∧ fs41.regs = fs40.regs ∧ fs41.slots = fs40.slots := by
          apply dnsStep_ex hLen4097 40 rfl hpc40
          simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
            hpc40, hslot40, hslot39, hsdW, hdoneT, evalCond_ne_sub, ↓reduceIte]
        obtain ⟨fs41, hr41a, hpc41, hreg41, hslot41⟩ := h40
        have hwendW : fsW.slots 0x10 = BitVec.ofNat 64 nextOff := hinvW.slot_wend herr0
        have h41_base : ∀ (tgt : Nat),
            (if evalCond .uge (flagsOfSub (BitVec.ofNat 64 recIdx) (BitVec.ofNat 64 qd)) then 0x39f else 0x379) = tgt →
            ∃ fs42, UnivReach .dns op input fs41 fs42 ∧
              fs42.pc = tgt ∧ fs42.regs.r13 = BitVec.ofNat 64 input.length ∧
              fs42.regs.r9 = 0#64 ∧
              fs42.slots 0x60 = 0x10000#64 ∧ fs42.slots 0x08 = 0x20000#64 ∧
              fs42.slots 0x48 = BitVec.ofNat 64 qd ∧ fs42.slots 0x68 = BitVec.ofNat 64 totalRrs ∧
              fs42.slots 0x50 = BitVec.ofNat 64 totalRecs ∧ fs42.slots 0x40 = BitVec.ofNat 64 recIdx ∧
              fs42.slots 0x38 = BitVec.ofNat 64 nextOff := by
          intro tgt htgt
          apply dnsStep_ex hLen4097 41 rfl hpc41
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, setUnivSlot, hpc41, hreg41, hreg40, hreg39,
            hslot41, hslot40, hslot39, hinvW.slot_ridx, hinvW.slot_qd, ↓reduceIte, htgt, hinvW.r13_len, hr9W, hinvW.slot_ctx, hinvW.slot_io, hinvW.slot_rrs, hinvW.slot_recs, hwendW]
        have hwalk_eq : dnsWalkNameFuel (input.map UInt8.toNat) 64
            { err := 0, cur := off, nameLen := 0, jumped := false, wireEnd := off, done := false } = stEnd := rfl
        rw [hwalk_eq]
        simp only [herr0, hdoneT, bne_self_eq_false, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
        by_cases hq : recIdx < qd
        · have h41c : evalCond .uge (flagsOfSub (BitVec.ofNat 64 recIdx) (BitVec.ofNat 64 qd)) = false := by
            rw [evalCond_uge_sub, bv64_ofNat_ule (by omega) (by omega)]
            exact decide_eq_false (by omega)
          obtain ⟨fs42, hr41b, hpc42, hr13_42, hr9_42, hsctx42, hsio42, hsqd42, hsrrs42, hsrecs42, hsridx42, hsoff42⟩ :=
            h41_base 0x379 (by simp [h41c])
          have h4_bv : BitVec.ofNat 64 nextOff + 4#64 = BitVec.ofNat 64 (nextOff + 4) := bv64_ofNat_add nextOff 4
          simp only [hq, ↓reduceIte, hpktLen]
          by_cases hq4 : nextOff + 4 > input.length
          · have h42c : evalCond .ugt (flagsOfSub (BitVec.ofNat 64 (nextOff + 4)) (BitVec.ofNat 64 input.length)) = true := by
              rw [evalCond_ugt_sub, bv64_ofNat_ult (by omega) (by omega)]
              exact decide_eq_true hq4
            have h42 : ∃ fs44, UnivReach .dns op input fs42 fs44 ∧
                fs44.pc = 0x393 ∧ fs44.regs.r13 = BitVec.ofNat 64 input.length ∧ fs44.slots = fs42.slots := by
              apply dnsStep_ex hLen4097 42 rfl hpc42
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                UnivParserInst.byteLen, evalAluOp, hsoff42, hr13_42, h4_bv, h42c, ↓reduceIte, hr13_42]
            obtain ⟨fs44, hr42, hpc44, hr13_44, hslot44⟩ := h42
            have h44 : ∃ fs45, UnivReach .dns op input fs44 fs45 ∧
                fs45.pc = 0x39a ∧ fs45.regs.r13 = BitVec.ofNat 64 input.length ∧
                fs45.regs.r9 = BitVec.ofInt 64 (-2) ∧ fs45.slots = fs42.slots := by
              apply dnsStep_ex hLen4097 44 rfl hpc44
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen, hpc44, ↓reduceIte, hr13_44, hslot44]
            obtain ⟨fs45, hr44, hpc45, hr13_45, hr9_45, hslot45⟩ := h44
            obtain ⟨fsNext, hr45, hinvNext⟩ := dns_rec_tail_45 hLen4097 hpc45 hr13_45 hr9_45
              (by rw [hslot45]; exact hsctx42) (by rw [hslot45]; exact hsio42)
              (by rw [hslot45]; exact hsqd42) (by rw [hslot45]; exact hsrrs42)
              (by rw [hslot45]; exact hsrecs42) (by rw [hslot45]; exact hsridx42)
              (by rw [hslot45]; exact hsoff42)
            obtain ⟨fsEnd, hrEnd, hres⟩ :=
              dns_rec_loop_err hLenLo hLenHi hRecsLe (by omega) (by omega) (by omega : (-2 : Int) ≠ 0)
                rem (recIdx + 1) nextOff fsNext (by omega) hinvNext
            dsimp only [nextOff] at hq4
            simp only [hq4, ↓reduceIte]
            exact ⟨fsEnd, ((((((hrPref.trans hr40).trans hr41a).trans hr41b).trans hr42).trans hr44).trans hr45).trans hrEnd, hres⟩
          · have h42c : evalCond .ugt (flagsOfSub (BitVec.ofNat 64 (nextOff + 4)) (BitVec.ofNat 64 input.length)) = false := by
              rw [evalCond_ugt_sub, bv64_ofNat_ult (by omega) (by omega)]
              exact decide_eq_false hq4
            have h42 : ∃ fs43, UnivReach .dns op input fs42 fs43 ∧
                fs43.pc = 0x38a ∧ fs43.regs.r13 = BitVec.ofNat 64 input.length ∧
                fs43.regs.r9 = 0#64 ∧ fs43.regs.r11 = BitVec.ofNat 64 (nextOff + 4) ∧
                fs43.slots = fs42.slots := by
              apply dnsStep_ex hLen4097 42 rfl hpc42
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                UnivParserInst.byteLen, evalAluOp, hpc42, hsoff42, hr13_42, h4_bv, h42c,
                Bool.false_eq_true, ↓reduceIte, hr13_42, hr9_42]
            obtain ⟨fs43, hr42, hpc43, hr13_43, hr9_43, hr11_43, hslot43⟩ := h42
            have h43 : ∃ fs45, UnivReach .dns op input fs43 fs45 ∧
                fs45.pc = 0x39a ∧ fs45.regs.r13 = BitVec.ofNat 64 input.length ∧
                fs45.regs.r9 = 0#64 ∧ fs45.slots 0x60 = 0x10000#64 ∧ fs45.slots 0x08 = 0x20000#64 ∧
                fs45.slots 0x48 = BitVec.ofNat 64 qd ∧ fs45.slots 0x68 = BitVec.ofNat 64 totalRrs ∧
                fs45.slots 0x50 = BitVec.ofNat 64 totalRecs ∧ fs45.slots 0x40 = BitVec.ofNat 64 recIdx ∧
                fs45.slots 0x38 = BitVec.ofNat 64 (nextOff + 4) := by
              apply dnsStep_ex hLen4097 43 rfl hpc43
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
                setUnivSlot, hslot43, ↓reduceIte, hr13_43, hr9_43, hsctx42, hsio42, hsqd42, hsrrs42, hsrecs42, hsridx42, hr11_43]
            obtain ⟨fs45, hr43, hpc45, hr13_45, hr9_45, hsctx45, hsio45, hsqd45, hsrrs45, hsrecs45, hsridx45, hsoff45⟩ := h43
            obtain ⟨fsNext, hr45, hinvNext⟩ := dns_rec_tail_45 (err := 0) hLen4097 hpc45 hr13_45 hr9_45
              hsctx45 hsio45 hsqd45 hsrrs45 hsrecs45 hsridx45 hsoff45
            obtain ⟨fsEnd, hrEnd, hres⟩ :=
              dns_rec_loop_run hLenLo hLenHi hRecsLe hqdLe rem (recIdx + 1) (nextOff + 4) fsNext
                (by omega) (by omega) hinvNext
            dsimp only [nextOff] at hq4
            simp only [hq4, ↓reduceIte]
            exact ⟨fsEnd, ((((((hrPref.trans hr40).trans hr41a).trans hr41b).trans hr42).trans hr43).trans hr45).trans hrEnd, hres⟩
        · have h41c : evalCond .uge (flagsOfSub (BitVec.ofNat 64 recIdx) (BitVec.ofNat 64 qd)) = true := by
            rw [evalCond_uge_sub, bv64_ofNat_ule (by omega) (by omega)]
            exact decide_eq_true (by omega)
          obtain ⟨fs46, hr41b, hpc46, hr13_46, hr9_46, hsctx46, hsio46, hsqd46, hsrrs46, hsrecs46, hsridx46, hsoff46⟩ :=
            h41_base 0x39f (by simp [h41c])
          have h10_bv : BitVec.ofNat 64 nextOff + 0xa#64 = BitVec.ofNat 64 (nextOff + 10) := bv64_ofNat_add nextOff 10
          simp only [hq, ↓reduceIte, hpktLen]
          by_cases hrr10 : nextOff + 10 > input.length
          · have h46c : evalCond .ugt (flagsOfSub (BitVec.ofNat 64 (nextOff + 10)) (BitVec.ofNat 64 input.length)) = true := by
              rw [evalCond_ugt_sub, bv64_ofNat_ult (by omega) (by omega)]
              exact decide_eq_true hrr10
            have h46 : ∃ fs51, UnivReach .dns op input fs46 fs51 ∧
                fs51.pc = 0x417 ∧ fs51.regs.r13 = BitVec.ofNat 64 input.length ∧ fs51.slots = fs46.slots := by
              apply dnsStep_ex hLen4097 46 rfl hpc46
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                UnivParserInst.byteLen, evalAluOp, hsoff46, hr13_46, h10_bv, h46c, ↓reduceIte, hr13_46]
            obtain ⟨fs51, hr46, hpc51, hr13_51, hslot51⟩ := h46
            have h51 : ∃ fs52, UnivReach .dns op input fs51 fs52 ∧
                fs52.pc = 0x41e ∧ fs52.regs.r13 = BitVec.ofNat 64 input.length ∧
                fs52.regs.r9 = BitVec.ofInt 64 (-2) ∧ fs52.slots = fs46.slots := by
              apply dnsStep_ex hLen4097 51 rfl hpc51
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen, hpc51, ↓reduceIte, hr13_51, hslot51]
            obtain ⟨fs52, hr51, hpc52, hr13_52, hr9_52, hslot52⟩ := h51
            obtain ⟨fsNext, hr52, hinvNext⟩ := dns_rec_tail_52 hLen4097 hpc52 hr13_52 hr9_52
              (by rw [hslot52]; exact hsctx46) (by rw [hslot52]; exact hsio46)
              (by rw [hslot52]; exact hsqd46) (by rw [hslot52]; exact hsrrs46)
              (by rw [hslot52]; exact hsrecs46) (by rw [hslot52]; exact hsridx46)
              (by rw [hslot52]; exact hsoff46)
            obtain ⟨fsEnd, hrEnd, hres⟩ :=
              dns_rec_loop_err hLenLo hLenHi hRecsLe (by omega) (by omega) (by omega : (-2 : Int) ≠ 0)
                rem (recIdx + 1) nextOff fsNext (by omega) hinvNext
            dsimp only [nextOff] at hrr10
            simp only [hrr10, ↓reduceIte]
            exact ⟨fsEnd, ((((((hrPref.trans hr40).trans hr41a).trans hr41b).trans hr46).trans hr51).trans hr52).trans hrEnd, hres⟩
          · have h46c : evalCond .ugt (flagsOfSub (BitVec.ofNat 64 (nextOff + 10)) (BitVec.ofNat 64 input.length)) = false := by
              rw [evalCond_ugt_sub, bv64_ofNat_ult (by omega) (by omega)]
              exact decide_eq_false hrr10
            have h46 : ∃ fs47, UnivReach .dns op input fs46 fs47 ∧
                fs47.pc = 0x3b0 ∧ fs47.regs.r13 = BitVec.ofNat 64 input.length ∧
                fs47.regs.r9 = 0#64 ∧ fs47.regs.r11 = BitVec.ofNat 64 (nextOff + 10) ∧
                fs47.slots = fs46.slots := by
              apply dnsStep_ex hLen4097 46 rfl hpc46
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                UnivParserInst.byteLen, evalAluOp, hpc46, hsoff46, hr13_46, h10_bv, h46c,
                Bool.false_eq_true, ↓reduceIte, hr13_46, hr9_46]
            obtain ⟨fs47, hr46, hpc47, hr13_47, hr9_47, hr11_47, hslot47⟩ := h46
            let rb8 := (input.map UInt8.toNat).getD (nextOff + 8) 0
            let rb9 := (input.map UInt8.toNat).getD (nextOff + 9) 0
            have hrb8Lt : rb8 < 256 := map_toNat_getD_lt input (nextOff + 8)
            have hrb9Lt : rb9 < 256 := map_toNat_getD_lt input (nextOff + 9)
            let rdLen := (rb8 <<< 8) ||| rb9
            have hsh8Lt : (rb8 <<< 8) < 2 ^ 16 := by rw [Nat.shiftLeft_eq]; omega
            have hrdLenLe : rdLen < 2 ^ 16 := Nat.or_lt_two_pow hsh8Lt (by omega)
            have h8_bv : BitVec.ofNat 64 nextOff + 8#64 = BitVec.ofNat 64 (nextOff + 8) := bv64_ofNat_add nextOff 8
            have h9_bv : BitVec.ofNat 64 nextOff + 9#64 = BitVec.ofNat 64 (nextOff + 9) := bv64_ofNat_add nextOff 9
            have hm8 : BitVec.ofNat 64 (nextOff + 8) &&& 0x1ff#64 = BitVec.ofNat 64 (nextOff + 8) :=
              bv64_ofNat_and_mask (Or.inl rfl) (by omega)
            have hm9 : BitVec.ofNat 64 (nextOff + 9) &&& 0x1ff#64 = BitVec.ofNat 64 (nextOff + 9) :=
              bv64_ofNat_and_mask (Or.inl rfl) (by omega)
            have h8tn : (BitVec.ofNat 64 (nextOff + 8)).toNat = nextOff + 8 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have h9tn : (BitVec.ofNat 64 (nextOff + 9)).toNat = nextOff + 9 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have h8lt : nextOff + 8 < input.length := by omega
            have h9lt : nextOff + 9 < input.length := by omega
            have hrd_bv : (BitVec.ofNat 64 rb8 <<< (8 : Nat)) ||| BitVec.ofNat 64 rb9 = BitVec.ofNat 64 rdLen := by
              rw [bv64_ofNat_shl8 hrb8Lt, bv64_ofNat_or (by omega) (by omega)]
            have htot_bv : BitVec.ofNat 64 (nextOff + 10) + BitVec.ofNat 64 rdLen =
                BitVec.ofNat 64 (nextOff + 10 + rdLen) := bv64_ofNat_add (nextOff + 10) rdLen
            have hio47 : fs47.slots 0x08 = 0x20000#64 := by rw [hslot47]; exact hsio46
            have hoff47 : fs47.slots 0x38 = BitVec.ofNat 64 nextOff := by rw [hslot47]; exact hsoff46
            have hrr10' : ¬(stEnd.wireEnd + 10 > input.length) := hrr10
            simp only [hrr10', ↓reduceIte]
            by_cases hrrEnd : nextOff + 10 + rdLen > input.length
            · have h47c : evalCond .ugt (flagsOfSub (BitVec.ofNat 64 (nextOff + 10 + rdLen)) (BitVec.ofNat 64 input.length)) = true := by
                rw [evalCond_ugt_sub, bv64_ofNat_ult (by omega) (by omega)]
                exact decide_eq_true hrrEnd
              have h47 : ∃ fs49, UnivReach .dns op input fs47 fs49 ∧
                  fs49.pc = 0x40b ∧ fs49.regs.r13 = BitVec.ofNat 64 input.length ∧ fs49.slots = fs46.slots := by
                apply dnsStep_ex hLen4097 47 rfl hpc47
                simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                  UnivParserInst.byteLen, evalAluOp, evalShiftOp, hsoff46, hsio46, h8_bv, h9_bv,
                  hm8, hm9, h8tn, h9tn, h8lt, h9lt, input_u8_to_bv64, rb8, rb9, hrd_bv,
                  hr11_47, hr13_47, htot_bv, h47c, ↓reduceIte, beq_self_eq_true, Bool.and_self, decide_true, hslot47]
              obtain ⟨fs49, hr47, hpc49, hr13_49, hslot49⟩ := h47
              have h49 : ∃ fs50, UnivReach .dns op input fs49 fs50 ∧
                  fs50.pc = 0x412 ∧ fs50.regs.r13 = BitVec.ofNat 64 input.length ∧
                  fs50.regs.r9 = BitVec.ofInt 64 (-2) ∧ fs50.slots = fs46.slots := by
                apply dnsStep_ex hLen4097 49 rfl hpc49
                simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen, hpc49, ↓reduceIte, hr13_49, hslot49]
              obtain ⟨fs50, hr49, hpc50, hr13_50, hr9_50, hslot50⟩ := h49
              obtain ⟨fsNext, hr50, hinvNext⟩ := dns_rec_tail_50 hLen4097 hpc50 hr13_50 hr9_50
                (by rw [hslot50]; exact hsctx46) (by rw [hslot50]; exact hsio46)
                (by rw [hslot50]; exact hsqd46) (by rw [hslot50]; exact hsrrs46)
                (by rw [hslot50]; exact hsrecs46) (by rw [hslot50]; exact hsridx46)
                (by rw [hslot50]; exact hsoff46)
              obtain ⟨fsEnd, hrEnd, hres⟩ :=
                dns_rec_loop_err hLenLo hLenHi hRecsLe (by omega) (by omega) (by omega : (-2 : Int) ≠ 0)
                  rem (recIdx + 1) nextOff fsNext (by omega) hinvNext
              have hrrEnd' : stEnd.wireEnd + 10 + ((input.map UInt8.toNat).getD (stEnd.wireEnd + 8) 0 <<< 8 |||
                (input.map UInt8.toNat).getD (stEnd.wireEnd + 9) 0) > input.length := hrrEnd
              simp only [hrrEnd', ↓reduceIte]
              exact ⟨fsEnd, (((((((hrPref.trans hr40).trans hr41a).trans hr41b).trans hr46).trans hr47).trans hr49).trans hr50).trans hrEnd, hres⟩
            · have h47c : evalCond .ugt (flagsOfSub (BitVec.ofNat 64 (nextOff + 10 + rdLen)) (BitVec.ofNat 64 input.length)) = false := by
                rw [evalCond_ugt_sub, bv64_ofNat_ult (by omega) (by omega)]
                exact decide_eq_false hrrEnd
              have h47 : ∃ fs48, UnivReach .dns op input fs47 fs48 ∧
                  fs48.pc = 0x402 ∧ fs48.regs.r13 = BitVec.ofNat 64 input.length ∧
                  fs48.regs.r9 = 0#64 ∧ fs48.regs.rbx = BitVec.ofNat 64 (nextOff + 10 + rdLen) ∧
                  fs48.slots = fs46.slots := by
                apply dnsStep_ex hLen4097 47 rfl hpc47
                simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                  UnivParserInst.byteLen, evalAluOp, evalShiftOp, hpc47, hsoff46, hsio46, h8_bv, h9_bv,
                  hm8, hm9, h8tn, h9tn, h8lt, h9lt, input_u8_to_bv64, rb8, rb9, hrd_bv,
                  hr11_47, hr13_47, htot_bv, h47c, Bool.false_eq_true, ↓reduceIte,
                  beq_self_eq_true, Bool.and_self, decide_true, hr9_47, hslot47]
              obtain ⟨fs48, hr47, hpc48, hr13_48, hr9_48, hrbx_48, hslot48⟩ := h47
              have h48 : ∃ fs50, UnivReach .dns op input fs48 fs50 ∧
                  fs50.pc = 0x412 ∧ fs50.regs.r13 = BitVec.ofNat 64 input.length ∧
                  fs50.regs.r9 = 0#64 ∧ fs50.slots 0x60 = 0x10000#64 ∧ fs50.slots 0x08 = 0x20000#64 ∧
                  fs50.slots 0x48 = BitVec.ofNat 64 qd ∧ fs50.slots 0x68 = BitVec.ofNat 64 totalRrs ∧
                  fs50.slots 0x50 = BitVec.ofNat 64 totalRecs ∧ fs50.slots 0x40 = BitVec.ofNat 64 recIdx ∧
                  fs50.slots 0x38 = BitVec.ofNat 64 (nextOff + 10 + rdLen) := by
                apply dnsStep_ex hLen4097 48 rfl hpc48
                simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
                  setUnivSlot, hslot48, ↓reduceIte, hr13_48, hr9_48, hsctx46, hsio46, hsqd46, hsrrs46, hsrecs46, hsridx46, hrbx_48]
              obtain ⟨fs50, hr48, hpc50, hr13_50, hr9_50, hsctx50, hsio50, hsqd50, hsrrs50, hsrecs50, hsridx50, hsoff50⟩ := h48
              obtain ⟨fsNext, hr50, hinvNext⟩ := dns_rec_tail_50 (err := 0) hLen4097 hpc50 hr13_50 hr9_50
                hsctx50 hsio50 hsqd50 hsrrs50 hsrecs50 hsridx50 hsoff50
              obtain ⟨fsEnd, hrEnd, hres⟩ :=
                dns_rec_loop_run hLenLo hLenHi hRecsLe hqdLe rem (recIdx + 1) (nextOff + 10 + rdLen) fsNext
                  (by omega) (by omega) hinvNext
              have hrrEnd' : ¬(stEnd.wireEnd + 10 + ((input.map UInt8.toNat).getD (stEnd.wireEnd + 8) 0 <<< 8 |||
                (input.map UInt8.toNat).getD (stEnd.wireEnd + 9) 0) > input.length) := hrrEnd
              simp only [hrrEnd', ↓reduceIte]
              exact ⟨fsEnd, (((((((hrPref.trans hr40).trans hr41a).trans hr41b).trans hr46).trans hr47).trans hr48).trans hr50).trans hrEnd, hres⟩

/-- DNS exit output-store sequence (`#57 @ 0x446 → #59 @ 0x489 → 0x48d`). -/
private theorem dns_finish_outputs {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {rc : Int} {w1 w2 w3 : Nat} {fs : UnivParserFrame}
    (hpc : fs.pc = 0x446)
    (hr9 : fs.regs.r9 = BitVec.ofInt 64 rc)
    (hctx : fs.slots 0x60 = 0x10000#64)
    (hw1 : fs.slots 0x48 = BitVec.ofNat 64 w1)
    (hw2 : fs.slots 0x68 = BitVec.ofNat 64 w2)
    (hw3 : fs.slots 0x38 = BitVec.ofNat 64 w3) :
    ∃ fsEnd, UnivReach .dns op input fs fsEnd ∧
      fsEnd.pc = 0x48d ∧
      fsEnd.regs.rax = BitVec.ofInt 64 rc ∧
      [fsEnd.ctx0, fsEnd.ctx1, fsEnd.ctx2, fsEnd.ctx3] =
        [BitVec.ofInt 64 rc, BitVec.ofNat 64 w1, BitVec.ofNat 64 w2, BitVec.ofNat 64 w3] := by
  have h57 : ∃ fs59, UnivReach .dns op input fs fs59 ∧
      fs59.pc = 0x489 ∧ fs59.slots 0x58 = BitVec.ofInt 64 rc ∧
      fs59.ctx0 = BitVec.ofInt 64 rc ∧ fs59.ctx1 = BitVec.ofNat 64 w1 ∧
      fs59.ctx2 = BitVec.ofNat 64 w2 ∧ fs59.ctx3 = BitVec.ofNat 64 w3 := by
    apply dnsStep_ex hLen 57 rfl hpc
    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
      UnivParserInst.byteLen, setUnivSlot, hctx, ↓reduceIte, beq_self_eq_true, hr9, hr9, hw1, hw2, hw3]
  obtain ⟨fs59, hr57, hpc59, hrc59, hc0, hc1, hc2, hc3⟩ := h57
  have h59 : ∃ fsEnd, UnivReach .dns op input fs59 fsEnd ∧
      fsEnd.pc = 0x48d ∧ fsEnd.regs.rax = BitVec.ofInt 64 rc ∧
      [fsEnd.ctx0, fsEnd.ctx1, fsEnd.ctx2, fsEnd.ctx3] =
        [BitVec.ofInt 64 rc, BitVec.ofNat 64 w1, BitVec.ofNat 64 w2, BitVec.ofNat 64 w3] := by
    apply dnsStep_ex hLen 59 rfl hpc59
    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen, hpc59, ↓reduceIte, hrc59, hc0, hc1, hc2, hc3]
  obtain ⟨fsEnd, hr59, rest⟩ := h59
  exact ⟨fsEnd, hr57.trans hr59, rest⟩

/-- **Universal All-Input Refinement Theorem for the Shipped `1,180 B` DNS Wire Parser.**
Discharges `NobleFullParserExecution.Universal .dns` for ALL `op : BitVec 64`,
ALL `input : List UInt8` with `input.length ≤ 4097`, and ALL arbitrary `stack : Mem`. -/
theorem dns_universal : NobleFullParserExecution.Universal .dns := by
  intro op input stack hLen
  let fs0 := initUnivFrame .dns op input stack
  let pkt := input.map UInt8.toNat
  have hpktLen : pkt.length = input.length := List.length_map _
  by_cases hop : op = 1#64
  · have hopInt : op.toInt = 1 := (bv64_toInt_eq_one_iff op).mpr hop
    have h0 : ∃ fs1, UnivReach .dns op input fs0 fs1 ∧
        fs1.pc = 0x34 ∧ fs1.regs.r13 = BitVec.ofNat 64 input.length ∧
        fs1.slots 0x60 = 0x10000#64 ∧ fs1.slots 0x08 = 0x20000#64 ∧
        fs1.ctx0 = 0xaaaaaaaaaaaaaaaa#64 ∧ fs1.ctx1 = 0xaaaaaaaaaaaaaaaa#64 ∧
        fs1.ctx2 = 0xaaaaaaaaaaaaaaaa#64 ∧ fs1.ctx3 = 0xaaaaaaaaaaaaaaaa#64 := by
      apply dnsStep_ex hLen 0 rfl (rfl : fs0.pc = 0x11)
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
        UnivParserInst.byteLen, setUnivSlot, fs0, initUnivFrame, hop, evalCond_ne_sub, ↓reduceIte]
    obtain ⟨fs1, hr0, hpc1, hr13_1, hsctx1, hsio1, hc0_1, hc1_1, hc2_1, hc3_1⟩ := h0
    have hlo_c : evalCond .ule (flagsOfSub 0xc#64 (BitVec.ofNat 64 input.length)) = decide (12 ≤ input.length) := by
      rw [evalCond_ule_sub, bv64_ofNat_ule (by decide) (by omega)]
    have hhi_c : evalCond .ule (flagsOfSub (BitVec.ofNat 64 input.length) 0x200#64) = decide (input.length ≤ 512) := by
      rw [evalCond_ule_sub, bv64_ofNat_ule (by omega) (by decide)]
    by_cases hrange : 12 ≤ input.length ∧ input.length ≤ 512
    · obtain ⟨hLenLo, hLenHi⟩ := hrange
      have hok : decide (12 ≤ input.length) = true ∧ decide (input.length ≤ 512) = true :=
        ⟨decide_eq_true hLenLo, decide_eq_true hLenHi⟩
      have h1 : ∃ fs2, UnivReach .dns op input fs1 fs2 ∧
          fs2.pc = 0x60 ∧ fs2.regs.r13 = BitVec.ofNat 64 input.length ∧
          fs2.slots 0x60 = 0x10000#64 ∧ fs2.slots 0x08 = 0x20000#64 := by
        apply dnsStep_ex hLen 1 rfl hpc1
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
          UnivParserInst.byteLen, evalAluOp, hpc1, hr13_1, hlo_c, hhi_c, hok.1, hok.2,
          setcc_clear_or, evalCond_eq_test, ↓reduceIte, hr13_1, hsctx1, hsio1]
      obtain ⟨fs2, hr1, hpc2, hr13_2, hsctx2, hsio2⟩ := h1
      let b4 := pkt.getD 4 0; let b5 := pkt.getD 5 0
      let b6 := pkt.getD 6 0; let b7 := pkt.getD 7 0
      let b8 := pkt.getD 8 0; let b9 := pkt.getD 9 0
      let b10 := pkt.getD 10 0; let b11 := pkt.getD 11 0
      have hb4 : b4 < 256 := map_toNat_getD_lt input 4
      have hb5 : b5 < 256 := map_toNat_getD_lt input 5
      have hb6 : b6 < 256 := map_toNat_getD_lt input 6
      have hb7 : b7 < 256 := map_toNat_getD_lt input 7
      have hb8 : b8 < 256 := map_toNat_getD_lt input 8
      have hb9 : b9 < 256 := map_toNat_getD_lt input 9
      have hb10 : b10 < 256 := map_toNat_getD_lt input 10
      have hb11 : b11 < 256 := map_toNat_getD_lt input 11
      let qd := (b4 <<< 8) ||| b5
      let an := (b6 <<< 8) ||| b7
      let ns := (b8 <<< 8) ||| b9
      let ar := (b10 <<< 8) ||| b11
      let totalRrs := an + ns + ar
      let totalRecs := qd + totalRrs
      have hqdLt : qd < 2 ^ 16 := Nat.or_lt_two_pow (by rw [Nat.shiftLeft_eq]; omega) (by omega)
      have hanLt : an < 2 ^ 16 := Nat.or_lt_two_pow (by rw [Nat.shiftLeft_eq]; omega) (by omega)
      have hnsLt : ns < 2 ^ 16 := Nat.or_lt_two_pow (by rw [Nat.shiftLeft_eq]; omega) (by omega)
      have harLt : ar < 2 ^ 16 := Nat.or_lt_two_pow (by rw [Nat.shiftLeft_eq]; omega) (by omega)
      have hqd_bv : (BitVec.ofNat 64 b4 <<< (8 : Nat)) ||| BitVec.ofNat 64 b5 = BitVec.ofNat 64 qd := by
        rw [bv64_ofNat_shl8 hb4, bv64_ofNat_or (by rw [Nat.shiftLeft_eq]; omega) (by omega)]
      have han_bv : (BitVec.ofNat 64 b6 <<< (8 : Nat)) ||| BitVec.ofNat 64 b7 = BitVec.ofNat 64 an := by
        rw [bv64_ofNat_shl8 hb6, bv64_ofNat_or (by rw [Nat.shiftLeft_eq]; omega) (by omega)]
      have hns_bv : (BitVec.ofNat 64 b8 <<< (8 : Nat)) ||| BitVec.ofNat 64 b9 = BitVec.ofNat 64 ns := by
        rw [bv64_ofNat_shl8 hb8, bv64_ofNat_or (by rw [Nat.shiftLeft_eq]; omega) (by omega)]
      have har_bv : (BitVec.ofNat 64 b10 <<< (8 : Nat)) ||| BitVec.ofNat 64 b11 = BitVec.ofNat 64 ar := by
        rw [bv64_ofNat_shl8 hb10, bv64_ofNat_or (by rw [Nat.shiftLeft_eq]; omega) (by omega)]
      have hrrs_bv : BitVec.ofNat 64 an + BitVec.ofNat 64 ns + BitVec.ofNat 64 ar = BitVec.ofNat 64 totalRrs := by
        rw [bv64_ofNat_add, bv64_ofNat_add]
      have hrecs_bv : BitVec.ofNat 64 qd + BitVec.ofNat 64 totalRrs = BitVec.ofNat 64 totalRecs :=
        bv64_ofNat_add qd totalRrs
      have hd4 : 4 < input.length := by omega
      have hd5 : 5 < input.length := by omega
      have hd6 : 6 < input.length := by omega
      have hd7 : 7 < input.length := by omega
      have hd8 : 8 < input.length := by omega
      have hd9 : 9 < input.length := by omega
      have hd10 : 10 < input.length := by omega
      have hd11 : 11 < input.length := by omega
      have hgt_c : evalCond .ugt (flagsOfSub (BitVec.ofNat 64 totalRecs) 0x80#64) = decide (totalRecs > 128) := by
        rw [evalCond_ugt_sub, bv64_ofNat_ult (by decide) (by omega)]
      have h2_run : ∃ fs3, UnivReach .dns op input fs2 fs3 ∧
          fs3.pc = (if totalRecs > 128 then 0x43f else 0x11e) ∧
          fs3.regs.r13 = BitVec.ofNat 64 input.length ∧ fs3.regs.r9 = 0#64 ∧
          fs3.slots 0x60 = 0x10000#64 ∧ fs3.slots 0x08 = 0x20000#64 ∧
          fs3.slots 0x48 = BitVec.ofNat 64 qd ∧ fs3.slots 0x68 = BitVec.ofNat 64 totalRrs ∧
          fs3.slots 0x50 = BitVec.ofNat 64 totalRecs ∧ fs3.slots 0x38 = BitVec.ofNat 64 12 := by
        apply dnsStep_ex hLen 2 rfl hpc2
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
          UnivParserInst.byteLen, evalAluOp, evalShiftOp, setUnivSlot, hpc2, hr13_2, hsctx2, hsio2,
          hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, input_u8_to_bv64,
          b4, b5, b6, b7, b8, b9, b10, b11, pkt, hqd_bv, han_bv, hns_bv, har_bv, hrrs_bv, hrecs_bv,
          hgt_c, ↓reduceIte, beq_self_eq_true, Bool.and_self, decide_true]
        by_cases h : totalRecs > 128 <;> simp [h]
      obtain ⟨fs3, hr2, hpc3, hr13_3, hr9_3, hsctx3, hsio3, hsqd3, hsrrs3, hsrecs3, hsoff3⟩ := h2_run
      have hlen_ok_b : (decide ((input.map UInt8.toNat).length < 12) ||
                        decide ((input.map UInt8.toNat).length > 512)) = false := by
        rw [List.length_map]
        simp [show ¬(input.length < 12) by omega, show ¬(input.length > 512) by omega]
      by_cases hgt128 : totalRecs > 128
      · simp only [hgt128, ↓reduceIte] at hpc3
        have h56 : ∃ fs57, UnivReach .dns op input fs3 fs57 ∧
            fs57.pc = 0x446 ∧ fs57.regs.r9 = BitVec.ofInt 64 (-2) ∧ fs57.slots = fs3.slots := by
          apply dnsStep_ex hLen 56 rfl hpc3
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen, hpc3, ↓reduceIte]
        obtain ⟨fs57, hr56, hpc57, hr9_57, hslot57⟩ := h56
        obtain ⟨fsEnd, hrFin, hpcEnd, hraxEnd, hwordsEnd⟩ := dns_finish_outputs hLen hpc57 hr9_57
          (by rw [hslot57]; exact hsctx3) (by rw [hslot57]; exact hsqd3)
          (by rw [hslot57]; exact hsrrs3) (by rw [hslot57]; exact hsoff3)
        have hgt_exp : (((input.map UInt8.toNat).getD 4 0 <<< 8 ||| (input.map UInt8.toNat).getD 5 0) +
            (((input.map UInt8.toNat).getD 6 0 <<< 8 ||| (input.map UInt8.toNat).getD 7 0) +
             ((input.map UInt8.toNat).getD 8 0 <<< 8 ||| (input.map UInt8.toNat).getD 9 0) +
             ((input.map UInt8.toNat).getD 10 0 <<< 8 ||| (input.map UInt8.toNat).getD 11 0))) > 128 := hgt128
        have hgt_exp_l : (((input.map UInt8.toNat).getD 4 0 <<< 8 ||| (input.map UInt8.toNat).getD 5 0) +
            ((input.map UInt8.toNat).getD 6 0 <<< 8 ||| (input.map UInt8.toNat).getD 7 0) +
            ((input.map UInt8.toNat).getD 8 0 <<< 8 ||| (input.map UInt8.toNat).getD 9 0) +
            ((input.map UInt8.toNat).getD 10 0 <<< 8 ||| (input.map UInt8.toNat).getD 11 0)) > 128 := by omega
        apply univReach_to_refines .dns op input stack hLen (((hr0.trans hr1).trans hr2).trans (hr56.trans hrFin)) hpcEnd
        · rw [hraxEnd]
          unfold Parser.spec dnsWireParseSpec
          dsimp only
          simp only [hopInt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlen_ok_b, hgt_exp_l]
        · rw [hwordsEnd]
          unfold Parser.outputs dnsWireParseOutputs
          dsimp only
          simp only [hopInt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlen_ok_b, hgt_exp, expectedWords]
          rfl
      · simp only [hgt128, ↓reduceIte] at hpc3
        have h3 : ∃ fs4, UnivReach .dns op input fs3 fs4 ∧
            UnivDnsRecInv input.length qd totalRrs totalRecs 0 12 0 fs4 := by
          apply dnsStep_ex hLen 3 rfl hpc3
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, setUnivSlot, hpc3, ↓reduceIte]
          exact ⟨rfl, hr13_3, hr9_3, by simp [setUnivSlot, hsctx3], by simp [setUnivSlot, hsio3],
            by simp [setUnivSlot, hsqd3], by simp [setUnivSlot, hsrrs3], by simp [setUnivSlot, hsrecs3],
            by simp [setUnivSlot], by simp [setUnivSlot, hsoff3]⟩
        obtain ⟨fs4, hr3, hinv4⟩ := h3
        obtain ⟨fs57, hrLoop, hpc57, hr9_57, hsctx57, hsqd57, hsrrs57, hsoff57⟩ :=
          dns_rec_loop_run hLenLo hLenHi (by omega) (by omega) totalRecs 0 12 fs4 (by omega) hLenLo hinv4
        obtain ⟨fsEnd, hrFin, hpcEnd, hraxEnd, hwordsEnd⟩ :=
          dns_finish_outputs hLen hpc57 hr9_57 hsctx57 hsqd57 hsrrs57 hsoff57
        have hgt_exp : ¬((((input.map UInt8.toNat).getD 4 0 <<< 8 ||| (input.map UInt8.toNat).getD 5 0) +
            (((input.map UInt8.toNat).getD 6 0 <<< 8 ||| (input.map UInt8.toNat).getD 7 0) +
             ((input.map UInt8.toNat).getD 8 0 <<< 8 ||| (input.map UInt8.toNat).getD 9 0) +
             ((input.map UInt8.toNat).getD 10 0 <<< 8 ||| (input.map UInt8.toNat).getD 11 0))) > 128) := hgt128
        have hgt_exp_l : ¬((((input.map UInt8.toNat).getD 4 0 <<< 8 ||| (input.map UInt8.toNat).getD 5 0) +
            ((input.map UInt8.toNat).getD 6 0 <<< 8 ||| (input.map UInt8.toNat).getD 7 0) +
            ((input.map UInt8.toNat).getD 8 0 <<< 8 ||| (input.map UInt8.toNat).getD 9 0) +
            ((input.map UInt8.toNat).getD 10 0 <<< 8 ||| (input.map UInt8.toNat).getD 11 0)) > 128) := by omega
        apply univReach_to_refines .dns op input stack hLen ((((hr0.trans hr1).trans hr2).trans hr3).trans (hrLoop.trans hrFin)) hpcEnd
        · rw [hraxEnd]
          unfold Parser.spec dnsWireParseSpec
          dsimp only
          simp only [hopInt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlen_ok_b, hgt_exp_l]
          congr 1
          have hsum_eq : qd + an + ns + ar = totalRecs := by omega
          rw [show ((input.map UInt8.toNat).getD 4 0 <<< 8 ||| (input.map UInt8.toNat).getD 5 0) +
              ((input.map UInt8.toNat).getD 6 0 <<< 8 ||| (input.map UInt8.toNat).getD 7 0) +
              ((input.map UInt8.toNat).getD 8 0 <<< 8 ||| (input.map UInt8.toNat).getD 9 0) +
              ((input.map UInt8.toNat).getD 10 0 <<< 8 ||| (input.map UInt8.toNat).getD 11 0) = totalRecs from hsum_eq]
          exact dnsParseRecordsEnd_fst pkt qd totalRrs totalRecs 0 12
        · rw [hwordsEnd]
          unfold Parser.outputs dnsWireParseOutputs
          dsimp only
          simp only [hopInt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlen_ok_b, hgt_exp, expectedWords]
          rfl
    · have hbad : input.length < 12 ∨ input.length > 512 := by omega
      have hbadBool : (decide (12 ≤ input.length) && decide (input.length ≤ 512)) = false := by
        rcases hbad with hlt | hgt
        · simp [show ¬(12 ≤ input.length) by omega]
        · simp [show ¬(input.length ≤ 512) by omega]
      have h1 : ∃ fs58, UnivReach .dns op input fs1 fs58 ∧
          fs58.pc = 0x47e ∧ fs58.ctx0 = 0xaaaaaaaaaaaaaaaa#64 ∧ fs58.ctx1 = 0xaaaaaaaaaaaaaaaa#64 ∧
          fs58.ctx2 = 0xaaaaaaaaaaaaaaaa#64 ∧ fs58.ctx3 = 0xaaaaaaaaaaaaaaaa#64 := by
        apply dnsStep_ex hLen 1 rfl hpc1
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
          UnivParserInst.byteLen, evalAluOp, hr13_1, hlo_c, hhi_c, setcc_clear_or, bv64_ite_and,
          hbadBool, evalCond_eq_test, ↓reduceIte, hc0_1, hc1_1, hc2_1, hc3_1]
      obtain ⟨fs58, hr1, hpc58, hc0_58, hc1_58, hc2_58, hc3_58⟩ := h1
      have h58 : ∃ fs59, UnivReach .dns op input fs58 fs59 ∧
          fs59.pc = 0x489 ∧ fs59.slots 0x58 = BitVec.ofInt 64 (-1) ∧
          fs59.ctx0 = 0xaaaaaaaaaaaaaaaa#64 ∧ fs59.ctx1 = 0xaaaaaaaaaaaaaaaa#64 ∧
          fs59.ctx2 = 0xaaaaaaaaaaaaaaaa#64 ∧ fs59.ctx3 = 0xaaaaaaaaaaaaaaaa#64 := by
        apply dnsStep_ex hLen 58 rfl hpc58
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
          UnivParserInst.byteLen, setUnivSlot, hpc58, ↓reduceIte, hc0_58, hc1_58, hc2_58, hc3_58]
      obtain ⟨fs59, hr58, hpc59, hrc59, hc0_59, hc1_59, hc2_59, hc3_59⟩ := h58
      have h59 : ∃ fsEnd, UnivReach .dns op input fs59 fsEnd ∧
          fsEnd.pc = 0x48d ∧ fsEnd.regs.rax = BitVec.ofInt 64 (-1) ∧
          [fsEnd.ctx0, fsEnd.ctx1, fsEnd.ctx2, fsEnd.ctx3] = List.replicate 4 0xaaaaaaaaaaaaaaaa#64 := by
        apply dnsStep_ex hLen 59 rfl hpc59
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen, hpc59, ↓reduceIte, hrc59, hc0_59, hc1_59, hc2_59, hc3_59]
      obtain ⟨fsEnd, hr59, hpcEnd, hraxEnd, hwordsEnd⟩ := h59
      have horTrue : (decide ((input.map UInt8.toNat).length < 12) ||
                      decide ((input.map UInt8.toNat).length > 512)) = true := by
        rw [List.length_map]
        rcases hbad with hlt | hgt
        · simp [hlt]
        · simp [hgt]
      apply univReach_to_refines .dns op input stack hLen (((hr0.trans hr1).trans hr58).trans hr59) hpcEnd
      · rw [hraxEnd]
        simp only [Parser.spec, dnsWireParseSpec, hopInt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, horTrue]
      · rw [hwordsEnd]
        simp only [Parser.outputs, dnsWireParseOutputs, hopInt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, horTrue, expectedWords]
  · have hopIntNe : op.toInt ≠ 1 := fun h => hop ((bv64_toInt_eq_one_iff op).mp h)
    have hopNeB : (op.toInt != 1) = true := bne_iff_ne.mpr hopIntNe
    have h0c : evalCond .ne (flagsOfSub op 1#64) = true := by
      rw [evalCond_ne_sub, beq_eq_false_iff_ne.mpr hop]; rfl
    have h0 : ∃ fs59, UnivReach .dns op input fs0 fs59 ∧
        fs59.pc = 0x489 ∧ fs59.slots 0x58 = BitVec.ofInt 64 (-44) ∧
        fs59.ctx0 = 0xaaaaaaaaaaaaaaaa#64 ∧ fs59.ctx1 = 0xaaaaaaaaaaaaaaaa#64 ∧
        fs59.ctx2 = 0xaaaaaaaaaaaaaaaa#64 ∧ fs59.ctx3 = 0xaaaaaaaaaaaaaaaa#64 := by
      apply dnsStep_ex hLen 0 rfl (rfl : fs0.pc = 0x11)
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
        UnivParserInst.byteLen, setUnivSlot, fs0, initUnivFrame, h0c, ↓reduceIte]
    obtain ⟨fs59, hr0, hpc59, hrc59, hc0_59, hc1_59, hc2_59, hc3_59⟩ := h0
    have h59 : ∃ fsEnd, UnivReach .dns op input fs59 fsEnd ∧
        fsEnd.pc = 0x48d ∧ fsEnd.regs.rax = BitVec.ofInt 64 (-44) ∧
        [fsEnd.ctx0, fsEnd.ctx1, fsEnd.ctx2, fsEnd.ctx3] = List.replicate 4 0xaaaaaaaaaaaaaaaa#64 := by
      apply dnsStep_ex hLen 59 rfl hpc59
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen, hpc59, ↓reduceIte, hrc59, hc0_59, hc1_59, hc2_59, hc3_59]
    obtain ⟨fsEnd, hr59, hpcEnd, hraxEnd, hwordsEnd⟩ := h59
    apply univReach_to_refines .dns op input stack hLen (hr0.trans hr59) hpcEnd
    · rw [hraxEnd]
      simp only [Parser.spec, dnsWireParseSpec, hopNeB, ↓reduceIte]
    · rw [hwordsEnd]
      simp only [Parser.outputs, dnsWireParseOutputs, hopNeB, ↓reduceIte, expectedWords]

/-! ============================================================================
    SECTION 5: Universal All-Input HTTP/1.1 Parser Refinement (`http_universal`)
    ============================================================================ -/

private def httpBodyChunk0 : List (Nat × List UnivParserInst) := [
  -- idx 0 (#0) @ 0x14 (8 insns)
  (0x14, [.storeSpill 0x128 .rdi 7, .storeSpill 0x18 .rsi 4, .movRR .r8 .rdx 3, .storeSpill 0x110 .rcx 7, .movImm .rax 0xffffffffffffffd4#64 7, .storeSpill 0x118 .rax 7, .cmpRI .r8 0x1#64 4, .jcc .ne 0xe49 6]),
  -- idx 1 (#1) @ 0x41 (12 insns)
  (0x41, [.movImm .rax 0x1#64 5, .loadSpill .rcx 0x110 7, .cmpRR .rax .rcx 3, .setccAl .ule 3, .movzxAl .r8 4, .cmpStack 0x110 0x1000#64 11, .setccAl .ule 3, .movzxAl .r9 4, .movRR .r10 .r8 3, .aluRR .band .r10 .r9 3, .testSelf .r10 3, .jcc .eq 0xe3b 6]),
  -- idx 2 (#2) @ 0x78 (28 insns)
  (0x78, [.xorZero .rax 2, .storeSpill 0x30 .rax 4, .xorZero .rax 2, .storeSpill 0xd0 .rax 7, .xorZero .rax 2, .storeSpill 0x60 .rax 4, .xorZero .rax 2, .storeSpill 0x20 .rax 4, .xorZero .rax 2, .storeSpill 0xc0 .rax 7, .xorZero .rax 2, .storeSpill 0xc8 .rax 7, .xorZero .rax 2, .storeSpill 0x120 .rax 7, .xorZero .rax 2, .storeSpill 0x88 .rax 7, .xorZero .rax 2, .storeSpill 0x58 .rax 4, .xorZero .rax 2, .storeSpill 0x90 .rax 7, .xorZero .rax 2, .storeSpill 0x98 .rax 7, .xorZero .rax 2, .storeSpill 0x68 .rax 4, .xorZero .rax 2, .storeSpill 0x70 .rax 4, .xorZero .rax 2, .storeSpill 0x28 .rax 4]),
  -- idx 3 (#3) @ 0xe1 (4 insns)
  (0xe1, [.loadSpill .rax 0x28 4, .loadSpill .rcx 0x110 7, .cmpRR .rax .rcx 3, .jcc .uge 0xd13 6]),
  -- idx 4 (#4) @ 0xf5 (15 insns)
  (0xf5, [.cmpStack 0x30 0x0#64 5, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0x38 .rax 4, .cmpStack 0xd0 0x0#64 8, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0x50 .rax 4, .loadSpill .rax 0x38 4, .loadSpill .rcx 0x50 4, .aluRR .band .rax .rcx 3, .storeSpill 0x78 .rax 4, .loadSpill .rax 0x78 4, .testSelf .rax 3, .jcc .eq 0xd03 6]),
  -- idx 5 (#5) @ 0x132 (50 insns)
  (0x132, [.loadSpill .rax 0x28 4, .aluRI .band .rax 0xfff#64 7, .storeSpill 0x38 .rax 4, .loadSpill .rdi 0x18 4, .loadSpill .rcx 0x38 4, .loadU8Idx .rax .rdi .rcx 4, .storeSpill 0x50 .rax 4, .cmpStack 0x50 0x20#64 5, .setccAl .ult 3, .movzxAl .rax 3, .storeSpill 0x38 .rax 4, .cmpStack 0x50 0x9#64 5, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0xa0 .rax 7, .cmpStack 0x50 0xa#64 5, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0x78 .rax 4, .cmpStack 0x50 0xd#64 5, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0xa8 .rax 7, .cmpStack 0x50 0x7f#64 5, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0xb0 .rax 7, .loadSpill .rax 0xa0 7, .loadSpill .rcx 0x78 4, .aluRR .bor .rax .rcx 3, .storeSpill 0xb8 .rax 7, .loadSpill .rax 0xb8 7, .loadSpill .rcx 0xa8 7, .aluRR .bor .rax .rcx 3, .storeSpill 0xd8 .rax 7, .cmpStack 0xd8 0x0#64 8, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0xb8 .rax 7, .loadSpill .rax 0x38 4, .loadSpill .rcx 0xb8 7, .aluRR .band .rax .rcx 3, .storeSpill 0xd8 .rax 7, .loadSpill .rax 0xd8 7, .loadSpill .rcx 0xb0 7, .aluRR .bor .rax .rcx 3, .storeSpill 0x38 .rax 4, .loadSpill .rax 0x38 4, .testSelf .rax 3, .jcc .eq 0x22e 6]),
  -- idx 6 (#6) @ 0x21e (3 insns)
  (0x21e, [.movImm .rax 0xfffffffffffffffd#64 7, .storeSpill 0x30 .rax 4, .jmp 0xd03 5]),
  -- idx 7 (#7) @ 0x22e (2 insns)
  (0x22e, [.cmpStack 0x88 0x1#64 8, .jcc .ne 0xbbf 6]),
  -- idx 8 (#8) @ 0x23c (3 insns)
  (0x23c, [.loadSpill .rax 0x78 4, .testSelf .rax 3, .jcc .eq 0xbaf 6]),
  -- idx 9 (#9) @ 0x249 (11 insns)
  (0x249, [.xorZero .rax 2, .storeSpill 0x88 .rax 7, .loadSpill .rax 0x28 4, .aluRI .sub .rax 0x1#64 4, .storeSpill 0xb0 .rax 7, .loadSpill .rax 0xb0 7, .loadSpill .rcx 0x20 4, .aluRR .sub .rax .rcx 3, .storeSpill 0xd8 .rax 7, .cmpStack 0x60 0x0#64 5, .jcc .ne 0x6d6 6]),
  -- idx 10 (#10) @ 0x281 (2 insns)
  (0x281, [.cmpStack 0x58 0x2#64 5, .jcc .ne 0x6c6 6]),
  -- idx 11 (#11) @ 0x28c (53 insns)
  (0x28c, [.loadSpill .rax 0x90 7, .loadSpill .rcx 0x20 4, .aluRR .sub .rax .rcx 3, .storeSpill 0xe0 .rax 7, .loadSpill .rax 0x90 7, .aluRI .add .rax 0x1#64 4, .storeSpill 0x38 .rax 4, .loadSpill .rax 0x98 7, .loadSpill .rcx 0x38 4, .aluRR .sub .rax .rcx 3, .storeSpill 0xb8 .rax 7, .loadSpill .rax 0x98 7, .aluRI .add .rax 0x1#64 4, .storeSpill 0x38 .rax 4, .loadSpill .rax 0xb0 7, .loadSpill .rcx 0x38 4, .aluRR .sub .rax .rcx 3, .storeSpill 0xe8 .rax 7, .movImm .rax 0x1#64 5, .loadSpill .rcx 0xe0 7, .cmpRR .rax .rcx 3, .setccAl .ule 3, .movzxAl .rax 3, .storeSpill 0xb0 .rax 7, .movImm .rax 0x1#64 5, .loadSpill .rcx 0xb8 7, .cmpRR .rax .rcx 3, .setccAl .ule 3, .movzxAl .rax 3, .storeSpill 0xe0 .rax 7, .cmpStack 0xb8 0x400#64 11, .setccAl .ule 3, .movzxAl .rax 3, .storeSpill 0xf0 .rax 7, .cmpStack 0xe8 0x8#64 8, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0xb8 .rax 7, .loadSpill .rax 0xb0 7, .loadSpill .rcx 0xe0 7, .aluRR .band .rax .rcx 3, .storeSpill 0xe8 .rax 7, .loadSpill .rax 0xe8 7, .loadSpill .rcx 0xf0 7, .aluRR .band .rax .rcx 3, .storeSpill 0xb0 .rax 7, .loadSpill .rax 0xb0 7, .loadSpill .rcx 0xb8 7, .aluRR .band .rax .rcx 3, .storeSpill 0xe0 .rax 7, .loadSpill .rax 0xe0 7, .testSelf .rax 3, .jcc .eq 0x6b6 6]),
  -- idx 12 (#12.0) @ 0x3a6 (45 insns)
  (0x3a6, [.loadSpill .rax 0x38 4, .aluRI .band .rax 0xfff#64 7, .storeSpill 0xb0 .rax 7, .loadSpill .rax 0x38 4, .aluRI .add .rax 0x1#64 4, .storeSpill 0xb8 .rax 7, .loadSpill .rax 0xb8 7, .aluRI .band .rax 0xfff#64 7, .storeSpill 0xe0 .rax 7, .loadSpill .rax 0x38 4, .aluRI .add .rax 0x2#64 4, .storeSpill 0xb8 .rax 7, .loadSpill .rax 0xb8 7, .aluRI .band .rax 0xfff#64 7, .storeSpill 0xe8 .rax 7, .loadSpill .rax 0x38 4, .aluRI .add .rax 0x3#64 4, .storeSpill 0xb8 .rax 7, .loadSpill .rax 0xb8 7, .aluRI .band .rax 0xfff#64 7, .storeSpill 0xf0 .rax 7, .loadSpill .rax 0x38 4, .aluRI .add .rax 0x4#64 4, .storeSpill 0xb8 .rax 7, .loadSpill .rax 0xb8 7, .aluRI .band .rax 0xfff#64 7, .storeSpill 0xf8 .rax 7, .loadSpill .rax 0x38 4, .aluRI .add .rax 0x5#64 4, .storeSpill 0xb8 .rax 7, .loadSpill .rax 0xb8 7, .aluRI .band .rax 0xfff#64 7, .storeSpill 0x100 .rax 7, .loadSpill .rax 0x38 4, .aluRI .add .rax 0x6#64 4, .storeSpill 0xb8 .rax 7, .loadSpill .rax 0xb8 7, .aluRI .band .rax 0xfff#64 7, .storeSpill 0x108 .rax 7, .loadSpill .rax 0x38 4, .aluRI .add .rax 0x7#64 4, .storeSpill 0xb8 .rax 7, .loadSpill .rax 0xb8 7, .aluRI .band .rax 0xfff#64 7, .storeSpill 0x38 .rax 4]),
  -- idx 13 (#12.1) @ 0x4b1 (32 insns)
  (0x4b1, [.loadSpill .rdi 0x18 4, .loadSpill .rcx 0xb0 7, .loadU8Idx .rax .rdi .rcx 4, .storeSpill 0xb8 .rax 7, .loadSpill .rdi 0x18 4, .loadSpill .rcx 0xe0 7, .loadU8Idx .rax .rdi .rcx 4, .storeSpill 0xb0 .rax 7, .loadSpill .rdi 0x18 4, .loadSpill .rcx 0xe8 7, .loadU8Idx .rax .rdi .rcx 4, .storeSpill 0xe0 .rax 7, .loadSpill .rdi 0x18 4, .loadSpill .rcx 0xf0 7, .loadU8Idx .rax .rdi .rcx 4, .storeSpill 0xe8 .rax 7, .loadSpill .rdi 0x18 4, .loadSpill .rcx 0xf8 7, .loadU8Idx .rax .rdi .rcx 4, .storeSpill 0xf0 .rax 7, .loadSpill .rdi 0x18 4, .loadSpill .rcx 0x100 7, .loadU8Idx .rax .rdi .rcx 4, .storeSpill 0xf8 .rax 7, .loadSpill .rdi 0x18 4, .loadSpill .rcx 0x108 7, .loadU8Idx .rax .rdi .rcx 4, .storeSpill 0x100 .rax 7, .loadSpill .rdi 0x18 4, .loadSpill .rcx 0x38 4, .loadU8Idx .rax .rdi .rcx 4, .storeSpill 0x108 .rax 7]),
  -- idx 14 (#12.2) @ 0x55e (32 insns)
  (0x55e, [.cmpStack 0xb8 0x48#64 8, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0x38 .rax 4, .cmpStack 0xb0 0x54#64 8, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0xb8 .rax 7, .cmpStack 0xe0 0x54#64 8, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0xb0 .rax 7, .cmpStack 0xe8 0x50#64 8, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0xe0 .rax 7, .cmpStack 0xf0 0x2f#64 8, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0xe8 .rax 7, .cmpStack 0xf8 0x31#64 8, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0xf0 .rax 7, .cmpStack 0x100 0x2e#64 8, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0xf8 .rax 7, .cmpStack 0x108 0x31#64 8, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0x100 .rax 7]),
  -- idx 15 (#12.3) @ 0x603 (31 insns)
  (0x603, [.loadSpill .rax 0x38 4, .loadSpill .rcx 0xb8 7, .aluRR .band .rax .rcx 3, .storeSpill 0x108 .rax 7, .loadSpill .rax 0x108 7, .loadSpill .rcx 0xb0 7, .aluRR .band .rax .rcx 3, .storeSpill 0x38 .rax 4, .loadSpill .rax 0x38 4, .loadSpill .rcx 0xe0 7, .aluRR .band .rax .rcx 3, .storeSpill 0xb0 .rax 7, .loadSpill .rax 0xb0 7, .loadSpill .rcx 0xe8 7, .aluRR .band .rax .rcx 3, .storeSpill 0x38 .rax 4, .loadSpill .rax 0x38 4, .loadSpill .rcx 0xf0 7, .aluRR .band .rax .rcx 3, .storeSpill 0xb0 .rax 7, .loadSpill .rax 0xb0 7, .loadSpill .rcx 0xf8 7, .aluRR .band .rax .rcx 3, .storeSpill 0x38 .rax 4, .loadSpill .rax 0x38 4, .loadSpill .rcx 0x100 7, .aluRR .band .rax .rcx 3, .storeSpill 0xb0 .rax 7, .loadSpill .rax 0xb0 7, .testSelf .rax 3, .jcc .ne 0x6b1 6]),
  -- idx 16 (#13) @ 0x6a6 (2 insns)
  (0x6a6, [.movImm .rax 0xfffffffffffffffb#64 7, .storeSpill 0x30 .rax 4]),
  -- idx 17 (#14) @ 0x6b1 (1 insns)
  (0x6b1, [.jmp 0x6c1 5]),
  -- idx 18 (#15) @ 0x6b6 (2 insns)
  (0x6b6, [.movImm .rax 0xfffffffffffffffb#64 7, .storeSpill 0x30 .rax 4]),
  -- idx 19 (#16) @ 0x6c1 (1 insns)
  (0x6c1, [.jmp 0x6d1 5]),
  -- idx 20 (#17) @ 0x6c6 (2 insns)
  (0x6c6, [.movImm .rax 0xfffffffffffffffb#64 7, .storeSpill 0x30 .rax 4]),
  -- idx 21 (#18) @ 0x6d1 (1 insns)
  (0x6d1, [.jmp 0xb76 5]),
  -- idx 22 (#19) @ 0x6d6 (2 insns)
  (0x6d6, [.cmpStack 0xd8 0x0#64 8, .jcc .ne 0x70c 6]),
  -- idx 23 (#20) @ 0x6e4 (8 insns)
  (0x6e4, [.movImm .rax 0x1#64 5, .storeSpill 0xd0 .rax 7, .loadSpill .rax 0x28 4, .aluRI .add .rax 0x1#64 4, .storeSpill 0x38 .rax 4, .loadSpill .rax 0x38 4, .storeSpill 0x120 .rax 7, .jmp 0xb76 5]),
  -- idx 24 (#21) @ 0x70c (2 insns)
  (0x70c, [.cmpStack 0x68 0x1#64 5, .jcc .ne 0xb6b 6])
]

private def httpBodyChunk1 : List (Nat × List UnivParserInst) := [
  -- idx 25 (#22) @ 0x717 (8 insns)
  (0x717, [.loadSpill .rax 0x70 4, .loadSpill .rcx 0x20 4, .aluRR .sub .rax .rcx 3, .storeSpill 0x38 .rax 4, .movImm .rax 0x1#64 5, .loadSpill .rcx 0x38 4, .cmpRR .rax .rcx 3, .jcc .ugt 0xb5b 6]),
  -- idx 26 (#23) @ 0x738 (25 insns)
  (0x738, [.loadSpill .rax 0x70 4, .aluRI .sub .rax 0x1#64 4, .storeSpill 0xb0 .rax 7, .loadSpill .rax 0xb0 7, .aluRI .band .rax 0xfff#64 7, .storeSpill 0xb8 .rax 7, .loadSpill .rdi 0x18 4, .loadSpill .rcx 0xb8 7, .loadU8Idx .rax .rdi .rcx 4, .storeSpill 0xb0 .rax 7, .cmpStack 0xb0 0x20#64 8, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0xb8 .rax 7, .cmpStack 0xb0 0x9#64 8, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0xd8 .rax 7, .loadSpill .rax 0xb8 7, .loadSpill .rcx 0xd8 7, .aluRR .bor .rax .rcx 3, .storeSpill 0xb0 .rax 7, .loadSpill .rax 0xb0 7, .testSelf .rax 3, .jcc .eq 0x7d4 6]),
  -- idx 27 (#24) @ 0x7c4 (3 insns)
  (0x7c4, [.movImm .rax 0xfffffffffffffffc#64 7, .storeSpill 0x30 .rax 4, .jmp 0xb56 5]),
  -- idx 28 (#25) @ 0x7d4 (2 insns)
  (0x7d4, [.cmpStack 0x38 0xe#64 5, .jcc .ne 0x980 6]),
  -- idx 29 (#26) @ 0x7df (3 insns)
  (0x7df, [.movImm .rax 0x1#64 5, .storeSpill 0x40 .rax 4, .xorZero .r8 3]),
  -- idx 30 (#27) @ 0x7eb (2 insns)
  (0x7eb, [.cmpRI .r8 0xe#64 4, .jcc .uge 0x955 6]),
  -- idx 31 (#28) @ 0x7f5 (18 insns)
  (0x7f5, [.loadSpill .rbx 0x20 4, .aluRR .add .rbx .r8 3, .movRR .r12 .rbx 3, .aluRI .band .r12 0xfff#64 7, .loadSpill .rdi 0x18 4, .loadU8Idx .r10 .rdi .r12 5, .movImm .rax 0x41#64 5, .cmpRR .rax .r10 3, .setccAl .ule 3, .movzxAl .r13 4, .cmpRI .r10 0x5a#64 4, .setccAl .ule 3, .movzxAl .r14 4, .movRR .r15 .r13 3, .aluRR .band .r15 .r14 3, .movRR .r11 .r10 3, .testSelf .r15 3, .jcc .eq 0x84a 6]),
  -- idx 32 (#29) @ 0x83b (4 insns)
  (0x83b, [.movRR .rax .r10 3, .aluRI .add .rax 0x20#64 4, .storeSpill 0x8 .rax 4, .loadSpill .r11 0x8 4]),
  -- idx 33 (#30) @ 0x84a (3 insns)
  (0x84a, [.xorZero .r9 3, .cmpRI .r8 0x0#64 4, .jcc .ne 0x85d 6]),
  -- idx 34 (#31) @ 0x857 (1 insns)
  (0x857, [.movImm .r9 0x63#64 6]),
  -- idx 35 (#32) @ 0x85d (2 insns)
  (0x85d, [.cmpRI .r8 0x1#64 4, .jcc .ne 0x86d 6]),
  -- idx 36 (#33) @ 0x867 (1 insns)
  (0x867, [.movImm .r9 0x6f#64 6]),
  -- idx 37 (#34) @ 0x86d (2 insns)
  (0x86d, [.cmpRI .r8 0x2#64 4, .jcc .ne 0x87d 6]),
  -- idx 38 (#35) @ 0x877 (1 insns)
  (0x877, [.movImm .r9 0x6e#64 6]),
  -- idx 39 (#36) @ 0x87d (2 insns)
  (0x87d, [.cmpRI .r8 0x3#64 4, .jcc .ne 0x88d 6]),
  -- idx 40 (#37) @ 0x887 (1 insns)
  (0x887, [.movImm .r9 0x74#64 6]),
  -- idx 41 (#38) @ 0x88d (2 insns)
  (0x88d, [.cmpRI .r8 0x4#64 4, .jcc .ne 0x89d 6]),
  -- idx 42 (#39) @ 0x897 (1 insns)
  (0x897, [.movImm .r9 0x65#64 6]),
  -- idx 43 (#40) @ 0x89d (2 insns)
  (0x89d, [.cmpRI .r8 0x5#64 4, .jcc .ne 0x8ad 6]),
  -- idx 44 (#41) @ 0x8a7 (1 insns)
  (0x8a7, [.movImm .r9 0x6e#64 6]),
  -- idx 45 (#42) @ 0x8ad (2 insns)
  (0x8ad, [.cmpRI .r8 0x6#64 4, .jcc .ne 0x8bd 6]),
  -- idx 46 (#43) @ 0x8b7 (1 insns)
  (0x8b7, [.movImm .r9 0x74#64 6]),
  -- idx 47 (#44) @ 0x8bd (2 insns)
  (0x8bd, [.cmpRI .r8 0x7#64 4, .jcc .ne 0x8cd 6]),
  -- idx 48 (#45) @ 0x8c7 (1 insns)
  (0x8c7, [.movImm .r9 0x2d#64 6]),
  -- idx 49 (#46) @ 0x8cd (2 insns)
  (0x8cd, [.cmpRI .r8 0x8#64 4, .jcc .ne 0x8dd 6])
]

private def httpBodyChunk2 : List (Nat × List UnivParserInst) := [
  -- idx 50 (#47) @ 0x8d7 (1 insns)
  (0x8d7, [.movImm .r9 0x6c#64 6]),
  -- idx 51 (#48) @ 0x8dd (2 insns)
  (0x8dd, [.cmpRI .r8 0x9#64 4, .jcc .ne 0x8ed 6]),
  -- idx 52 (#49) @ 0x8e7 (1 insns)
  (0x8e7, [.movImm .r9 0x65#64 6]),
  -- idx 53 (#50) @ 0x8ed (2 insns)
  (0x8ed, [.cmpRI .r8 0xa#64 4, .jcc .ne 0x8fd 6]),
  -- idx 54 (#51) @ 0x8f7 (1 insns)
  (0x8f7, [.movImm .r9 0x6e#64 6]),
  -- idx 55 (#52) @ 0x8fd (2 insns)
  (0x8fd, [.cmpRI .r8 0xb#64 4, .jcc .ne 0x90d 6]),
  -- idx 56 (#53) @ 0x907 (1 insns)
  (0x907, [.movImm .r9 0x67#64 6]),
  -- idx 57 (#54) @ 0x90d (2 insns)
  (0x90d, [.cmpRI .r8 0xc#64 4, .jcc .ne 0x91d 6]),
  -- idx 58 (#55) @ 0x917 (1 insns)
  (0x917, [.movImm .r9 0x74#64 6]),
  -- idx 59 (#56) @ 0x91d (2 insns)
  (0x91d, [.cmpRI .r8 0xd#64 4, .jcc .ne 0x92d 6]),
  -- idx 60 (#57) @ 0x927 (1 insns)
  (0x927, [.movImm .r9 0x68#64 6]),
  -- idx 61 (#58) @ 0x92d (7 insns)
  (0x92d, [.cmpRR .r11 .r9 3, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0x10 .rax 4, .loadSpill .rax 0x10 4, .testSelf .rax 3, .jcc .ne 0x94d 6]),
  -- idx 62 (#59) @ 0x947 (2 insns)
  (0x947, [.xorZero .rax 2, .storeSpill 0x40 .rax 4]),
  -- idx 63 (#60) @ 0x94d (2 insns)
  (0x94d, [.incReg .r8 3, .jmp 0x7eb 5]),
  -- idx 64 (#61) @ 0x955 (2 insns)
  (0x955, [.cmpStack 0x40 0x1#64 5, .jcc .ne 0x980 6]),
  -- idx 65 (#62) @ 0x960 (5 insns)
  (0x960, [.loadSpill .rax 0xc0 7, .aluRI .add .rax 0x1#64 4, .storeSpill 0xb0 .rax 7, .loadSpill .rax 0xb0 7, .storeSpill 0xc0 .rax 7]),
  -- idx 66 (#63) @ 0x980 (2 insns)
  (0x980, [.cmpStack 0x38 0x11#64 5, .jcc .ne 0xb56 6]),
  -- idx 67 (#64) @ 0x98b (3 insns)
  (0x98b, [.movImm .rax 0x1#64 5, .storeSpill 0x48 .rax 4, .xorZero .r8 3]),
  -- idx 68 (#65) @ 0x997 (2 insns)
  (0x997, [.cmpRI .r8 0x11#64 4, .jcc .uge 0xb31 6]),
  -- idx 69 (#66) @ 0x9a1 (18 insns)
  (0x9a1, [.loadSpill .rbx 0x20 4, .aluRR .add .rbx .r8 3, .movRR .r12 .rbx 3, .aluRI .band .r12 0xfff#64 7, .loadSpill .rdi 0x18 4, .loadU8Idx .r10 .rdi .r12 5, .movImm .rax 0x41#64 5, .cmpRR .rax .r10 3, .setccAl .ule 3, .movzxAl .r13 4, .cmpRI .r10 0x5a#64 4, .setccAl .ule 3, .movzxAl .r14 4, .movRR .r15 .r13 3, .aluRR .band .r15 .r14 3, .movRR .r11 .r10 3, .testSelf .r15 3, .jcc .eq 0x9f6 6]),
  -- idx 70 (#67) @ 0x9e7 (4 insns)
  (0x9e7, [.movRR .rax .r10 3, .aluRI .add .rax 0x20#64 4, .storeSpill 0x8 .rax 4, .loadSpill .r11 0x8 4]),
  -- idx 71 (#68) @ 0x9f6 (3 insns)
  (0x9f6, [.xorZero .r9 3, .cmpRI .r8 0x0#64 4, .jcc .ne 0xa09 6]),
  -- idx 72 (#69) @ 0xa03 (1 insns)
  (0xa03, [.movImm .r9 0x74#64 6]),
  -- idx 73 (#70) @ 0xa09 (2 insns)
  (0xa09, [.cmpRI .r8 0x1#64 4, .jcc .ne 0xa19 6]),
  -- idx 74 (#71) @ 0xa13 (1 insns)
  (0xa13, [.movImm .r9 0x72#64 6])
]

private def httpBodyChunk3 : List (Nat × List UnivParserInst) := [
  -- idx 75 (#72) @ 0xa19 (2 insns)
  (0xa19, [.cmpRI .r8 0x2#64 4, .jcc .ne 0xa29 6]),
  -- idx 76 (#73) @ 0xa23 (1 insns)
  (0xa23, [.movImm .r9 0x61#64 6]),
  -- idx 77 (#74) @ 0xa29 (2 insns)
  (0xa29, [.cmpRI .r8 0x3#64 4, .jcc .ne 0xa39 6]),
  -- idx 78 (#75) @ 0xa33 (1 insns)
  (0xa33, [.movImm .r9 0x6e#64 6]),
  -- idx 79 (#76) @ 0xa39 (2 insns)
  (0xa39, [.cmpRI .r8 0x4#64 4, .jcc .ne 0xa49 6]),
  -- idx 80 (#77) @ 0xa43 (1 insns)
  (0xa43, [.movImm .r9 0x73#64 6]),
  -- idx 81 (#78) @ 0xa49 (2 insns)
  (0xa49, [.cmpRI .r8 0x5#64 4, .jcc .ne 0xa59 6]),
  -- idx 82 (#79) @ 0xa53 (1 insns)
  (0xa53, [.movImm .r9 0x66#64 6]),
  -- idx 83 (#80) @ 0xa59 (2 insns)
  (0xa59, [.cmpRI .r8 0x6#64 4, .jcc .ne 0xa69 6]),
  -- idx 84 (#81) @ 0xa63 (1 insns)
  (0xa63, [.movImm .r9 0x65#64 6]),
  -- idx 85 (#82) @ 0xa69 (2 insns)
  (0xa69, [.cmpRI .r8 0x7#64 4, .jcc .ne 0xa79 6]),
  -- idx 86 (#83) @ 0xa73 (1 insns)
  (0xa73, [.movImm .r9 0x72#64 6]),
  -- idx 87 (#84) @ 0xa79 (2 insns)
  (0xa79, [.cmpRI .r8 0x8#64 4, .jcc .ne 0xa89 6]),
  -- idx 88 (#85) @ 0xa83 (1 insns)
  (0xa83, [.movImm .r9 0x2d#64 6]),
  -- idx 89 (#86) @ 0xa89 (2 insns)
  (0xa89, [.cmpRI .r8 0x9#64 4, .jcc .ne 0xa99 6]),
  -- idx 90 (#87) @ 0xa93 (1 insns)
  (0xa93, [.movImm .r9 0x65#64 6]),
  -- idx 91 (#88) @ 0xa99 (2 insns)
  (0xa99, [.cmpRI .r8 0xa#64 4, .jcc .ne 0xaa9 6]),
  -- idx 92 (#89) @ 0xaa3 (1 insns)
  (0xaa3, [.movImm .r9 0x6e#64 6]),
  -- idx 93 (#90) @ 0xaa9 (2 insns)
  (0xaa9, [.cmpRI .r8 0xb#64 4, .jcc .ne 0xab9 6]),
  -- idx 94 (#91) @ 0xab3 (1 insns)
  (0xab3, [.movImm .r9 0x63#64 6]),
  -- idx 95 (#92) @ 0xab9 (2 insns)
  (0xab9, [.cmpRI .r8 0xc#64 4, .jcc .ne 0xac9 6]),
  -- idx 96 (#93) @ 0xac3 (1 insns)
  (0xac3, [.movImm .r9 0x6f#64 6]),
  -- idx 97 (#94) @ 0xac9 (2 insns)
  (0xac9, [.cmpRI .r8 0xd#64 4, .jcc .ne 0xad9 6]),
  -- idx 98 (#95) @ 0xad3 (1 insns)
  (0xad3, [.movImm .r9 0x64#64 6]),
  -- idx 99 (#96) @ 0xad9 (2 insns)
  (0xad9, [.cmpRI .r8 0xe#64 4, .jcc .ne 0xae9 6])
]

private def httpBodyChunk4 : List (Nat × List UnivParserInst) := [
  -- idx 100 (#97) @ 0xae3 (1 insns)
  (0xae3, [.movImm .r9 0x69#64 6]),
  -- idx 101 (#98) @ 0xae9 (2 insns)
  (0xae9, [.cmpRI .r8 0xf#64 4, .jcc .ne 0xaf9 6]),
  -- idx 102 (#99) @ 0xaf3 (1 insns)
  (0xaf3, [.movImm .r9 0x6e#64 6]),
  -- idx 103 (#100) @ 0xaf9 (2 insns)
  (0xaf9, [.cmpRI .r8 0x10#64 4, .jcc .ne 0xb09 6]),
  -- idx 104 (#101) @ 0xb03 (1 insns)
  (0xb03, [.movImm .r9 0x67#64 6]),
  -- idx 105 (#102) @ 0xb09 (7 insns)
  (0xb09, [.cmpRR .r11 .r9 3, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0x10 .rax 4, .loadSpill .rax 0x10 4, .testSelf .rax 3, .jcc .ne 0xb29 6]),
  -- idx 106 (#103) @ 0xb23 (2 insns)
  (0xb23, [.xorZero .rax 2, .storeSpill 0x48 .rax 4]),
  -- idx 107 (#104) @ 0xb29 (2 insns)
  (0xb29, [.incReg .r8 3, .jmp 0x997 5]),
  -- idx 108 (#105) @ 0xb31 (2 insns)
  (0xb31, [.cmpStack 0x48 0x1#64 5, .jcc .ne 0xb56 6]),
  -- idx 109 (#106) @ 0xb3c (5 insns)
  (0xb3c, [.loadSpill .rax 0xc8 7, .aluRI .add .rax 0x1#64 4, .storeSpill 0x38 .rax 4, .loadSpill .rax 0x38 4, .storeSpill 0xc8 .rax 7]),
  -- idx 110 (#107) @ 0xb56 (1 insns)
  (0xb56, [.jmp 0xb66 5]),
  -- idx 111 (#108) @ 0xb5b (2 insns)
  (0xb5b, [.movImm .rax 0xfffffffffffffffb#64 7, .storeSpill 0x30 .rax 4]),
  -- idx 112 (#109) @ 0xb66 (1 insns)
  (0xb66, [.jmp 0xb76 5]),
  -- idx 113 (#110) @ 0xb6b (2 insns)
  (0xb6b, [.movImm .rax 0xfffffffffffffffb#64 7, .storeSpill 0x30 .rax 4]),
  -- idx 114 (#111) @ 0xb76 (15 insns)
  (0xb76, [.loadSpill .rax 0x60 4, .aluRI .add .rax 0x1#64 4, .storeSpill 0x38 .rax 4, .loadSpill .rax 0x38 4, .storeSpill 0x60 .rax 4, .loadSpill .rax 0x28 4, .aluRI .add .rax 0x1#64 4, .storeSpill 0x38 .rax 4, .loadSpill .rax 0x38 4, .storeSpill 0x20 .rax 4, .xorZero .rax 2, .storeSpill 0x68 .rax 4, .xorZero .rax 2, .storeSpill 0x70 .rax 4, .jmp 0xbba 5]),
  -- idx 115 (#112) @ 0xbaf (2 insns)
  (0xbaf, [.movImm .rax 0xfffffffffffffffe#64 7, .storeSpill 0x30 .rax 4]),
  -- idx 116 (#113) @ 0xbba (1 insns)
  (0xbba, [.jmp 0xd03 5]),
  -- idx 117 (#114) @ 0xbbf (3 insns)
  (0xbbf, [.loadSpill .rax 0xa8 7, .testSelf .rax 3, .jcc .eq 0xbe0 6]),
  -- idx 118 (#115) @ 0xbcf (3 insns)
  (0xbcf, [.movImm .rax 0x1#64 5, .storeSpill 0x88 .rax 7, .jmp 0xd03 5]),
  -- idx 119 (#116) @ 0xbe0 (3 insns)
  (0xbe0, [.loadSpill .rax 0x78 4, .testSelf .rax 3, .jcc .eq 0xbfd 6]),
  -- idx 120 (#117) @ 0xbed (3 insns)
  (0xbed, [.movImm .rax 0xfffffffffffffffe#64 7, .storeSpill 0x30 .rax 4, .jmp 0xd03 5]),
  -- idx 121 (#118) @ 0xbfd (2 insns)
  (0xbfd, [.cmpStack 0x60 0x0#64 5, .jcc .ne 0xc6e 6]),
  -- idx 122 (#119) @ 0xc08 (7 insns)
  (0xc08, [.cmpStack 0x50 0x20#64 5, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0x80 .rax 4, .loadSpill .rax 0x80 4, .testSelf .rax 3, .jcc .eq 0xc69 6]),
  -- idx 123 (#120) @ 0xc24 (7 insns)
  (0xc24, [.loadSpill .rax 0x58 4, .aluRI .add .rax 0x1#64 4, .storeSpill 0x38 .rax 4, .loadSpill .rax 0x38 4, .storeSpill 0x58 .rax 4, .cmpStack 0x58 0x1#64 5, .jcc .ne 0xc53 6]),
  -- idx 124 (#121) @ 0xc43 (3 insns)
  (0xc43, [.loadSpill .rax 0x28 4, .storeSpill 0x90 .rax 7, .jmp 0xc69 5])
]

private def httpBodyChunk5 : List (Nat × List UnivParserInst) := [
  -- idx 125 (#122) @ 0xc53 (2 insns)
  (0xc53, [.cmpStack 0x58 0x2#64 5, .jcc .ne 0xc69 6]),
  -- idx 126 (#123) @ 0xc5e (2 insns)
  (0xc5e, [.loadSpill .rax 0x28 4, .storeSpill 0x98 .rax 7]),
  -- idx 127 (#124) @ 0xc69 (1 insns)
  (0xc69, [.jmp 0xd03 5]),
  -- idx 128 (#125) @ 0xc6e (4 insns)
  (0xc6e, [.loadSpill .rax 0x28 4, .loadSpill .rcx 0x20 4, .cmpRR .rax .rcx 3, .jcc .ne 0xcb8 6]),
  -- idx 129 (#126) @ 0xc7f (11 insns)
  (0xc7f, [.cmpStack 0x50 0x20#64 5, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0x80 .rax 4, .loadSpill .rax 0x80 4, .loadSpill .rcx 0xa0 7, .aluRR .bor .rax .rcx 3, .storeSpill 0x38 .rax 4, .loadSpill .rax 0x38 4, .testSelf .rax 3, .jcc .eq 0xcb8 6]),
  -- idx 130 (#127) @ 0xcad (2 insns)
  (0xcad, [.movImm .rax 0xfffffffffffffffc#64 7, .storeSpill 0x30 .rax 4]),
  -- idx 131 (#128) @ 0xcb8 (15 insns)
  (0xcb8, [.cmpStack 0x68 0x0#64 5, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0x38 .rax 4, .cmpStack 0x50 0x3a#64 5, .setccAl .eq 3, .movzxAl .rax 3, .storeSpill 0x78 .rax 4, .loadSpill .rax 0x38 4, .loadSpill .rcx 0x78 4, .aluRR .band .rax .rcx 3, .storeSpill 0x50 .rax 4, .loadSpill .rax 0x50 4, .testSelf .rax 3, .jcc .eq 0xd03 6]),
  -- idx 132 (#129) @ 0xcf2 (4 insns)
  (0xcf2, [.movImm .rax 0x1#64 5, .storeSpill 0x68 .rax 4, .loadSpill .rax 0x28 4, .storeSpill 0x70 .rax 4]),
  -- idx 133 (#130) @ 0xd03 (4 insns)
  (0xd03, [.loadSpill .rax 0x28 4, .incReg .rax 3, .storeSpill 0x28 .rax 4, .jmp 0xe1 5]),
  -- idx 134 (#131) @ 0xd13 (2 insns)
  (0xd13, [.cmpStack 0x30 0x0#64 5, .jcc .ne 0xde4 6]),
  -- idx 135 (#132) @ 0xd1e (2 insns)
  (0xd1e, [.cmpStack 0xd0 0x1#64 8, .jcc .ne 0xdb0 6]),
  -- idx 136 (#133) @ 0xd2c (4 insns)
  (0xd2c, [.movImm .rax 0x1#64 5, .loadSpill .rcx 0xc0 7, .cmpRR .rax .rcx 3, .jcc .uge 0xd54 6]),
  -- idx 137 (#134) @ 0xd41 (3 insns)
  (0xd41, [.movImm .rax 0xfffffffffffffffa#64 7, .storeSpill 0x118 .rax 7, .jmp 0xdab 5]),
  -- idx 138 (#135) @ 0xd54 (14 insns)
  (0xd54, [.movImm .rax 0x1#64 5, .loadSpill .rcx 0xc0 7, .cmpRR .rax .rcx 3, .setccAl .ule 3, .movzxAl .r8 4, .movImm .rax 0x1#64 5, .loadSpill .rcx 0xc8 7, .cmpRR .rax .rcx 3, .setccAl .ule 3, .movzxAl .r9 4, .movRR .r10 .r8 3, .aluRR .band .r10 .r9 3, .testSelf .r10 3, .jcc .eq 0xda2 6]),
  -- idx 139 (#136) @ 0xd8f (3 insns)
  (0xd8f, [.movImm .rax 0xfffffffffffffff9#64 7, .storeSpill 0x118 .rax 7, .jmp 0xdab 5]),
  -- idx 140 (#137) @ 0xda2 (2 insns)
  (0xda2, [.xorZero .rax 2, .storeSpill 0x118 .rax 7]),
  -- idx 141 (#138) @ 0xdab (1 insns)
  (0xdab, [.jmp 0xddf 5]),
  -- idx 142 (#139) @ 0xdb0 (2 insns)
  (0xdb0, [.cmpStack 0x88 0x1#64 8, .jcc .ne 0xdd1 6]),
  -- idx 143 (#140) @ 0xdbe (3 insns)
  (0xdbe, [.movImm .rax 0xfffffffffffffffe#64 7, .storeSpill 0x118 .rax 7, .jmp 0xddf 5]),
  -- idx 144 (#141) @ 0xdd1 (2 insns)
  (0xdd1, [.movImm .rax 0xfffffffffffffff8#64 7, .storeSpill 0x118 .rax 7]),
  -- idx 145 (#142) @ 0xddf (1 insns)
  (0xddf, [.jmp 0xdef 5]),
  -- idx 146 (#143) @ 0xde4 (2 insns)
  (0xde4, [.loadSpill .rax 0x30 4, .storeSpill 0x118 .rax 7]),
  -- idx 147 (#144) @ 0xdef (13 insns)
  (0xdef, [.loadSpill .rdi 0x128 7, .loadSpill .rax 0x118 7, .storeCtx 0 3, .loadSpill .rdi 0x128 7, .loadSpill .rax 0xc0 7, .storeCtx 8 4, .loadSpill .rdi 0x128 7, .loadSpill .rax 0xc8 7, .storeCtx 16 4, .loadSpill .rdi 0x128 7, .loadSpill .rax 0x120 7, .storeCtx 24 4, .jmp 0xe49 5]),
  -- idx 148 (#145) @ 0xe3b (2 insns)
  (0xe3b, [.movImm .rax 0xffffffffffffffff#64 7, .storeSpill 0x118 .rax 7]),
  -- idx 149 (#146) @ 0xe49 (1 insns)
  (0xe49, [.loadSpill .rax 0x118 7])
]

private def httpBodyBlocks : List (Nat × List UnivParserInst) :=
  httpBodyChunk0 ++ httpBodyChunk1 ++ httpBodyChunk2 ++ httpBodyChunk3 ++ httpBodyChunk4 ++ httpBodyChunk5


private theorem checkBlockListPc_sound (p : Parser) (blks : List (Nat × List UnivParserInst))
    (pc endPc : Nat) (cs : List UInt8) (hcs : cs = p.code.drop pc)
    (h : (checkBlockListEnd (parserLocalsSize p) pc cs blks).map Prod.fst = some endPc) :
    ∀ bpc blk, (bpc, blk) ∈ blks → UnivBlockValid p bpc blk := by
  cases hres : checkBlockListEnd (parserLocalsSize p) pc cs blks with
  | none => rw [hres] at h; cases h
  | some res => exact (checkBlockListEnd_sound p blks pc cs res hcs hres).1

private theorem httpChunk0_chk :
    (checkBlockListEnd 304 0x14 ((dropN64 0 http1ShippedBytes).drop 20) httpBodyChunk0).map Prod.fst = some 0x717 := rfl
private theorem httpChunk1_chk :
    (checkBlockListEnd 304 0x717 ((dropN64 28 http1ShippedBytes).drop 23) httpBodyChunk1).map Prod.fst = some 0x8d7 := rfl
private theorem httpChunk2_chk :
    (checkBlockListEnd 304 0x8d7 ((dropN64 35 http1ShippedBytes).drop 23) httpBodyChunk2).map Prod.fst = some 0xa19 := rfl
private theorem httpChunk3_chk :
    (checkBlockListEnd 304 0xa19 ((dropN64 40 http1ShippedBytes).drop 25) httpBodyChunk3).map Prod.fst = some 0xae3 := rfl
private theorem httpChunk4_chk :
    (checkBlockListEnd 304 0xae3 ((dropN64 43 http1ShippedBytes).drop 35) httpBodyChunk4).map Prod.fst = some 0xc53 := rfl
private theorem httpChunk5_chk :
    (checkBlockListEnd 304 0xc53 ((dropN64 49 http1ShippedBytes).drop 19) httpBodyChunk5).map Prod.fst = some 0xe50 := rfl

private theorem httpChunk0_nb : httpBodyChunk0.all (fun b => b.2.dropLast.all isNonBranching) = true := rfl
private theorem httpChunk1_nb : httpBodyChunk1.all (fun b => b.2.dropLast.all isNonBranching) = true := rfl
private theorem httpChunk2_nb : httpBodyChunk2.all (fun b => b.2.dropLast.all isNonBranching) = true := rfl
private theorem httpChunk3_nb : httpBodyChunk3.all (fun b => b.2.dropLast.all isNonBranching) = true := rfl
private theorem httpChunk4_nb : httpBodyChunk4.all (fun b => b.2.dropLast.all isNonBranching) = true := rfl
private theorem httpChunk5_nb : httpBodyChunk5.all (fun b => b.2.dropLast.all isNonBranching) = true := rfl

private theorem httpBodyBlocks_valid :
    ∀ bpc blk, (bpc, blk) ∈ httpBodyBlocks → UnivBlockValid .http bpc blk := by
  have h0 := checkBlockListPc_sound .http httpBodyChunk0 0x14 0x717 _ (drop_via_dropN64 0 20 http1ShippedBytes _ rfl).symm httpChunk0_chk
  have h1 := checkBlockListPc_sound .http httpBodyChunk1 0x717 0x8d7 _ (drop_via_dropN64 28 23 http1ShippedBytes _ rfl).symm httpChunk1_chk
  have h2 := checkBlockListPc_sound .http httpBodyChunk2 0x8d7 0xa19 _ (drop_via_dropN64 35 23 http1ShippedBytes _ rfl).symm httpChunk2_chk
  have h3 := checkBlockListPc_sound .http httpBodyChunk3 0xa19 0xae3 _ (drop_via_dropN64 40 25 http1ShippedBytes _ rfl).symm httpChunk3_chk
  have h4 := checkBlockListPc_sound .http httpBodyChunk4 0xae3 0xc53 _ (drop_via_dropN64 43 35 http1ShippedBytes _ rfl).symm httpChunk4_chk
  have h5 := checkBlockListPc_sound .http httpBodyChunk5 0xc53 0xe50 _ (drop_via_dropN64 49 19 http1ShippedBytes _ rfl).symm httpChunk5_chk
  intro bpc blk hmem
  unfold httpBodyBlocks at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with (((((hm | hm) | hm) | hm) | hm) | hm)
  · exact h0 bpc blk hm
  · exact h1 bpc blk hm
  · exact h2 bpc blk hm
  · exact h3 bpc blk hm
  · exact h4 bpc blk hm
  · exact h5 bpc blk hm

private theorem httpBodyBlocks_nb :
    httpBodyBlocks.all (fun b => b.2.dropLast.all isNonBranching) = true := by
  unfold httpBodyBlocks
  simp only [List.all_append, httpChunk0_nb, httpChunk1_nb, httpChunk2_nb, httpChunk3_nb, httpChunk4_nb, httpChunk5_nb, Bool.and_self]

private theorem httpStepBlk {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    (idx : Nat) {bpc : Nat} {blk : List UnivParserInst}
    (hget : httpBodyBlocks[idx]? = some (bpc, blk))
    {fs0 fs1 : UnivParserFrame}
    (hpc : fs0.pc = bpc)
    (hrun : runUnivBlock 304 (fun i => input.getD i 0) input.length blk fs0 = some fs1) :
    UnivReach .http op input fs0 fs1 :=
  univReach_of_block hLen httpBodyBlocks_valid httpBodyBlocks_nb idx hget hpc hrun

private theorem httpStep_ex {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    (idx : Nat) {bpc : Nat} {blk : List UnivParserInst}
    (hget : httpBodyBlocks[idx]? = some (bpc, blk))
    {fs0 : UnivParserFrame} (hpc : fs0.pc = bpc) {P : UnivParserFrame → Prop}
    (hP : match runUnivBlock 304 (fun i => input.getD i 0) input.length blk fs0 with | some fs1 => P fs1 | none => False) :
    ∃ fs1, UnivReach .http op input fs0 fs1 ∧ P fs1 :=
  univStep_ex hLen httpBodyBlocks_valid httpBodyBlocks_nb idx hget hpc hP

/-- Loop invariant at the HTTP/1.1 outer byte loop header (`pc = 0xe1`).
All 17 live state variables reside in stack slots disjoint from scratch slots. -/
private structure UnivHttpInv (len i : Nat) (st : Http1State) (fs : UnivParserFrame) : Prop where
  pc_eq     : fs.pc = 0xe1
  slot_ctx  : fs.slots 0x128 = 0x10000#64
  slot_io   : fs.slots 0x18  = 0x20000#64
  slot_len  : fs.slots 0x110 = BitVec.ofNat 64 len
  slot_err  : fs.slots 0x30  = BitVec.ofInt 64 st.err
  slot_done : fs.slots 0xd0  = (if st.done then 1#64 else 0#64)
  slot_lidx : fs.slots 0x60  = BitVec.ofNat 64 st.lineIdx
  slot_ls   : fs.slots 0x20  = BitVec.ofNat 64 st.lineStart
  slot_cl   : fs.slots 0xc0  = BitVec.ofNat 64 st.clCount
  slot_te   : fs.slots 0xc8  = BitVec.ofNat 64 st.teCount
  slot_bo   : fs.slots 0x120 = BitVec.ofNat 64 st.bodyOff
  slot_elf  : fs.slots 0x88  = (if st.expectLf then 1#64 else 0#64)
  slot_rsp  : fs.slots 0x58  = BitVec.ofNat 64 st.reqSpCount
  slot_sp1  : fs.slots 0x90  = BitVec.ofNat 64 st.sp1Off
  slot_sp2  : fs.slots 0x98  = BitVec.ofNat 64 st.sp2Off
  slot_scol : fs.slots 0x68  = (if st.seenColon then 1#64 else 0#64)
  slot_coff : fs.slots 0x70  = BitVec.ofNat 64 st.colonOff
  slot_i    : fs.slots 0x28  = BitVec.ofNat 64 i

/-- Convenience predicate: all 17 live HTTP slots match `(len, i, st)` regardless of `pc`. -/
private structure UnivHttpSlots (len i : Nat) (st : Http1State) (slots : Nat → BitVec 64) : Prop where
  slot_ctx  : slots 0x128 = 0x10000#64
  slot_io   : slots 0x18  = 0x20000#64
  slot_len  : slots 0x110 = BitVec.ofNat 64 len
  slot_err  : slots 0x30  = BitVec.ofInt 64 st.err
  slot_done : slots 0xd0  = (if st.done then 1#64 else 0#64)
  slot_lidx : slots 0x60  = BitVec.ofNat 64 st.lineIdx
  slot_ls   : slots 0x20  = BitVec.ofNat 64 st.lineStart
  slot_cl   : slots 0xc0  = BitVec.ofNat 64 st.clCount
  slot_te   : slots 0xc8  = BitVec.ofNat 64 st.teCount
  slot_bo   : slots 0x120 = BitVec.ofNat 64 st.bodyOff
  slot_elf  : slots 0x88  = (if st.expectLf then 1#64 else 0#64)
  slot_rsp  : slots 0x58  = BitVec.ofNat 64 st.reqSpCount
  slot_sp1  : slots 0x90  = BitVec.ofNat 64 st.sp1Off
  slot_sp2  : slots 0x98  = BitVec.ofNat 64 st.sp2Off
  slot_scol : slots 0x68  = (if st.seenColon then 1#64 else 0#64)
  slot_coff : slots 0x70  = BitVec.ofNat 64 st.colonOff
  slot_i    : slots 0x28  = BitVec.ofNat 64 i

private theorem UnivHttpInv.toSlots {len i : Nat} {st : Http1State} {fs : UnivParserFrame}
    (h : UnivHttpInv len i st fs) : UnivHttpSlots len i st fs.slots :=
  ⟨h.slot_ctx, h.slot_io, h.slot_len, h.slot_err, h.slot_done, h.slot_lidx, h.slot_ls,
   h.slot_cl, h.slot_te, h.slot_bo, h.slot_elf, h.slot_rsp, h.slot_sp1, h.slot_sp2,
   h.slot_scol, h.slot_coff, h.slot_i⟩

private theorem UnivHttpSlots.toInv {len i : Nat} {st : Http1State} {fs : UnivParserFrame}
    (hpc : fs.pc = 0xe1) (h : UnivHttpSlots len i st fs.slots) : UnivHttpInv len i st fs :=
  ⟨hpc, h.slot_ctx, h.slot_io, h.slot_len, h.slot_err, h.slot_done, h.slot_lidx, h.slot_ls,
   h.slot_cl, h.slot_te, h.slot_bo, h.slot_elf, h.slot_rsp, h.slot_sp1, h.slot_sp2,
   h.slot_scol, h.slot_coff, h.slot_i⟩

private theorem UnivHttpSlots.set_scratch {len i : Nat} {st : Http1State} {s : Nat → BitVec 64}
    (h : UnivHttpSlots len i st s) (d : Nat) (v : BitVec 64)
    (hd : d ≠ 0x128 ∧ d ≠ 0x18 ∧ d ≠ 0x110 ∧ d ≠ 0x30 ∧ d ≠ 0xd0 ∧ d ≠ 0x60 ∧ d ≠ 0x20 ∧
          d ≠ 0xc0 ∧ d ≠ 0xc8 ∧ d ≠ 0x120 ∧ d ≠ 0x88 ∧ d ≠ 0x58 ∧ d ≠ 0x90 ∧ d ≠ 0x98 ∧
          d ≠ 0x68 ∧ d ≠ 0x70 ∧ d ≠ 0x28) :
    UnivHttpSlots len i st (setUnivSlot s d v) := by
  have neq : ∀ x, d ≠ x → setUnivSlot s d v x = s x := fun x hne => by
    simp [setUnivSlot, beq_eq_false_iff_ne.mpr (Ne.symm hne)]
  exact ⟨by rw [neq _ hd.1]; exact h.slot_ctx,
    by rw [neq _ hd.2.1]; exact h.slot_io,
    by rw [neq _ hd.2.2.1]; exact h.slot_len,
    by rw [neq _ hd.2.2.2.1]; exact h.slot_err,
    by rw [neq _ hd.2.2.2.2.1]; exact h.slot_done,
    by rw [neq _ hd.2.2.2.2.2.1]; exact h.slot_lidx,
    by rw [neq _ hd.2.2.2.2.2.2.1]; exact h.slot_ls,
    by rw [neq _ hd.2.2.2.2.2.2.2.1]; exact h.slot_cl,
    by rw [neq _ hd.2.2.2.2.2.2.2.2.1]; exact h.slot_te,
    by rw [neq _ hd.2.2.2.2.2.2.2.2.2.1]; exact h.slot_bo,
    by rw [neq _ hd.2.2.2.2.2.2.2.2.2.2.1]; exact h.slot_elf,
    by rw [neq _ hd.2.2.2.2.2.2.2.2.2.2.2.1]; exact h.slot_rsp,
    by rw [neq _ hd.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h.slot_sp1,
    by rw [neq _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h.slot_sp2,
    by rw [neq _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h.slot_scol,
    by rw [neq _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h.slot_coff,
    by rw [neq _ hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact h.slot_i⟩

/-- Reusable tail: idx 133 @ `0xd03` increments `i` and jumps back to `0xe1`. -/
private theorem http_tail_d03 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {len i : Nat} {st : Http1State} {fs : UnivParserFrame}
    (hpc : fs.pc = 0xd03) (hs : UnivHttpSlots len i st fs.slots) :
    ∃ fs', UnivReach .http op input fs fs' ∧ UnivHttpInv len (i + 1) st fs' := by
  apply httpStep_ex hLen 133 rfl hpc
  simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
    UnivParserInst.byteLen, setUnivSlot, ↓reduceIte, true_and, and_true]
  exact ⟨rfl, by simp [setUnivSlot, hs.slot_ctx], by simp [setUnivSlot, hs.slot_io],
    by simp [setUnivSlot, hs.slot_len], by simp [setUnivSlot, hs.slot_err],
    by simp [setUnivSlot, hs.slot_done], by simp [setUnivSlot, hs.slot_lidx],
    by simp [setUnivSlot, hs.slot_ls], by simp [setUnivSlot, hs.slot_cl],
    by simp [setUnivSlot, hs.slot_te], by simp [setUnivSlot, hs.slot_bo],
    by simp [setUnivSlot, hs.slot_elf], by simp [setUnivSlot, hs.slot_rsp],
    by simp [setUnivSlot, hs.slot_sp1], by simp [setUnivSlot, hs.slot_sp2],
    by simp [setUnivSlot, hs.slot_scol], by simp [setUnivSlot, hs.slot_coff],
    by simp [setUnivSlot, hs.slot_i, bv64_ofNat_add]⟩

private theorem http_tail_bba {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {len i : Nat} {st : Http1State} {fs : UnivParserFrame}
    (hpc : fs.pc = 0xbba) (hs : UnivHttpSlots len i st fs.slots) :
    ∃ fs', UnivReach .http op input fs fs' ∧ UnivHttpInv len (i + 1) st fs' := by
  have h1 : UnivReach .http op input fs { fs with pc := 0xd03 } :=
    httpStepBlk hLen 116 rfl hpc (by simp [runUnivBlock, fastStep])
  obtain ⟨fs', h2, hinv⟩ := http_tail_d03 hLen (fs := { fs with pc := 0xd03 }) rfl hs
  exact ⟨fs', h1.trans h2, hinv⟩

private theorem http_tail_c69 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {len i : Nat} {st : Http1State} {fs : UnivParserFrame}
    (hpc : fs.pc = 0xc69) (hs : UnivHttpSlots len i st fs.slots) :
    ∃ fs', UnivReach .http op input fs fs' ∧ UnivHttpInv len (i + 1) st fs' := by
  have h1 : UnivReach .http op input fs { fs with pc := 0xd03 } :=
    httpStepBlk hLen 127 rfl hpc (by simp [runUnivBlock, fastStep])
  obtain ⟨fs', h2, hinv⟩ := http_tail_d03 hLen (fs := { fs with pc := 0xd03 }) rfl hs
  exact ⟨fs', h1.trans h2, hinv⟩

/-- End-of-line commit block idx 114 @ `0xb76`: advances `lineIdx`, `lineStart := i + 1`,
clears `seenColon := false`, `colonOff := 0`, then jumps to `0xbba → 0xd03 → 0xe1`. -/
private theorem http_tail_b76 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {len i : Nat} {st : Http1State} {fs : UnivParserFrame}
    (hpc : fs.pc = 0xb76) (hs : UnivHttpSlots len i st fs.slots) :
    ∃ fs', UnivReach .http op input fs fs' ∧
      UnivHttpInv len (i + 1)
        { st with lineIdx := st.lineIdx + 1, lineStart := i + 1, seenColon := false, colonOff := 0 } fs' := by
  have h1 : ∃ fs1, UnivReach .http op input fs fs1 ∧ fs1.pc = 0xbba ∧
      UnivHttpSlots len i
        { st with lineIdx := st.lineIdx + 1, lineStart := i + 1, seenColon := false, colonOff := 0 } fs1.slots := by
    apply httpStep_ex hLen 114 rfl hpc
    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
      UnivParserInst.byteLen, evalAluOp, setUnivSlot, ↓reduceIte, true_and, and_true]
    refine ⟨by simp [setUnivSlot, hs.slot_ctx], by simp [setUnivSlot, hs.slot_io],
      by simp [setUnivSlot, hs.slot_len], by simp [setUnivSlot, hs.slot_err],
      by simp [setUnivSlot, hs.slot_done],
      by simp [setUnivSlot, hs.slot_lidx, bv64_ofNat_add],
      by simp [setUnivSlot, hs.slot_i, bv64_ofNat_add],
      by simp [setUnivSlot, hs.slot_cl], by simp [setUnivSlot, hs.slot_te],
      by simp [setUnivSlot, hs.slot_bo], by simp [setUnivSlot, hs.slot_elf],
      by simp [setUnivSlot, hs.slot_rsp], by simp [setUnivSlot, hs.slot_sp1],
      by simp [setUnivSlot, hs.slot_sp2], by simp [setUnivSlot],
      by simp [setUnivSlot], by simp [setUnivSlot, hs.slot_i]⟩
  obtain ⟨fs1, hr1, hpc1, hs1⟩ := h1
  obtain ⟨fs', hr2, hinv⟩ := http_tail_bba hLen hpc1 hs1
  exact ⟨fs', hr1.trans hr2, hinv⟩

private theorem http_tail_b66 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {len i : Nat} {st : Http1State} {fs : UnivParserFrame}
    (hpc : fs.pc = 0xb66) (hs : UnivHttpSlots len i st fs.slots) :
    ∃ fs', UnivReach .http op input fs fs' ∧
      UnivHttpInv len (i + 1)
        { st with lineIdx := st.lineIdx + 1, lineStart := i + 1, seenColon := false, colonOff := 0 } fs' := by
  have h1 : UnivReach .http op input fs { fs with pc := 0xb76 } :=
    httpStepBlk hLen 112 rfl hpc (by simp [runUnivBlock, fastStep])
  obtain ⟨fs', hr2, hinv⟩ := http_tail_b76 hLen (fs := { fs with pc := 0xb76 }) rfl hs
  exact ⟨fs', h1.trans hr2, hinv⟩

private theorem http_tail_b56 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {len i : Nat} {st : Http1State} {fs : UnivParserFrame}
    (hpc : fs.pc = 0xb56) (hs : UnivHttpSlots len i st fs.slots) :
    ∃ fs', UnivReach .http op input fs fs' ∧
      UnivHttpInv len (i + 1)
        { st with lineIdx := st.lineIdx + 1, lineStart := i + 1, seenColon := false, colonOff := 0 } fs' := by
  have h1 : UnivReach .http op input fs { fs with pc := 0xb66 } :=
    httpStepBlk hLen 110 rfl hpc (by simp [runUnivBlock, fastStep])
  obtain ⟨fs', hr2, hinv⟩ := http_tail_b66 hLen (fs := { fs with pc := 0xb66 }) rfl hs
  exact ⟨fs', h1.trans hr2, hinv⟩

private theorem http_tail_6d1 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {len i : Nat} {st : Http1State} {fs : UnivParserFrame}
    (hpc : fs.pc = 0x6d1) (hs : UnivHttpSlots len i st fs.slots) :
    ∃ fs', UnivReach .http op input fs fs' ∧
      UnivHttpInv len (i + 1)
        { st with lineIdx := st.lineIdx + 1, lineStart := i + 1, seenColon := false, colonOff := 0 } fs' := by
  have h1 : UnivReach .http op input fs { fs with pc := 0xb76 } :=
    httpStepBlk hLen 21 rfl hpc (by simp [runUnivBlock, fastStep])
  obtain ⟨fs', hr2, hinv⟩ := http_tail_b76 hLen (fs := { fs with pc := 0xb76 }) rfl hs
  exact ⟨fs', h1.trans hr2, hinv⟩

private theorem http_tail_6c1 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {len i : Nat} {st : Http1State} {fs : UnivParserFrame}
    (hpc : fs.pc = 0x6c1) (hs : UnivHttpSlots len i st fs.slots) :
    ∃ fs', UnivReach .http op input fs fs' ∧
      UnivHttpInv len (i + 1)
        { st with lineIdx := st.lineIdx + 1, lineStart := i + 1, seenColon := false, colonOff := 0 } fs' := by
  have h1 : UnivReach .http op input fs { fs with pc := 0x6d1 } :=
    httpStepBlk hLen 19 rfl hpc (by simp [runUnivBlock, fastStep])
  obtain ⟨fs', hr2, hinv⟩ := http_tail_6d1 hLen (fs := { fs with pc := 0x6d1 }) rfl hs
  exact ⟨fs', h1.trans hr2, hinv⟩

private theorem http_tail_6b1 {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {len i : Nat} {st : Http1State} {fs : UnivParserFrame}
    (hpc : fs.pc = 0x6b1) (hs : UnivHttpSlots len i st fs.slots) :
    ∃ fs', UnivReach .http op input fs fs' ∧
      UnivHttpInv len (i + 1)
        { st with lineIdx := st.lineIdx + 1, lineStart := i + 1, seenColon := false, colonOff := 0 } fs' := by
  have h1 : UnivReach .http op input fs { fs with pc := 0x6c1 } :=
    httpStepBlk hLen 17 rfl hpc (by simp [runUnivBlock, fastStep])
  obtain ⟨fs', hr2, hinv⟩ := http_tail_6c1 hLen (fs := { fs with pc := 0x6c1 }) rfl hs
  exact ⟨fs', h1.trans hr2, hinv⟩

/-- Accumulator-style version of `matchBytesCI` matching the non-short-circuiting x86 loop. -/
private def matchBytesCIAcc (bs : List Nat) (start : Nat) (acc : Bool) : Nat → List Nat → Bool
  | _, [] => acc
  | k, t :: ts => matchBytesCIAcc bs start (acc && (asciiLowerByte (bs.getD (start + k) 0) == t)) (k + 1) ts

private theorem matchBytesCIAcc_false (bs : List Nat) (start : Nat) :
    ∀ (k : Nat) (ts : List Nat), matchBytesCIAcc bs start false k ts = false
  | _, [] => rfl
  | k, _ :: ts => by simp [matchBytesCIAcc, matchBytesCIAcc_false bs start (k + 1) ts]

private theorem matchBytesCIAcc_eq_go (bs : List Nat) (start : Nat) :
    ∀ (k : Nat) (ts : List Nat), matchBytesCIAcc bs start true k ts = matchBytesCI.go bs start k ts
  | _, [] => rfl
  | k, t :: ts => by
    unfold matchBytesCIAcc matchBytesCI.go
    cases h : (asciiLowerByte (bs.getD (start + k) 0) == t)
    · simp [matchBytesCIAcc_false]
    · simp [matchBytesCIAcc_eq_go bs start (k + 1) ts]

/-- Generic 1-entry dispatch helper for `cmp r8, j; jne nextPc` + `mov r9d, c`. -/
private theorem http_char_dispatch_step {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    (idxCmp idxMov pcCmp pcMov pcNext : Nat) (j c : Nat)
    (hgetCmp : httpBodyBlocks[idxCmp]? = some (pcCmp, [.cmpRI .r8 (BitVec.ofNat 64 j) 4, .jcc .ne pcNext 6]))
    (hgetMov : httpBodyBlocks[idxMov]? = some (pcMov, [.movImm .r9 (BitVec.ofNat 64 c) 6]))
    (hfall : pcCmp + 10 = pcMov) (hmovEnd : pcMov + 6 = pcNext)
    {k : Nat} (hk : k < 64) (hj : j < 64) {r9v : BitVec 64} {fs : UnivParserFrame}
    (hpc : fs.pc = pcCmp) (hr8 : fs.regs.r8 = BitVec.ofNat 64 k) (hr9 : fs.regs.r9 = r9v) :
    ∃ fs', UnivReach .http op input fs fs' ∧
      fs'.pc = pcNext ∧
      fs'.regs.r8 = BitVec.ofNat 64 k ∧
      fs'.regs.r11 = fs.regs.r11 ∧
      fs'.regs.r9 = (if k = j then BitVec.ofNat 64 c else r9v) ∧
      fs'.slots = fs.slots := by
  by_cases hkj : k = j
  · subst hkj
    have h1 : ∃ fs1, UnivReach .http op input fs fs1 ∧ fs1.pc = pcMov ∧ fs1.regs = fs.regs ∧ fs1.slots = fs.slots := by
      apply httpStep_ex hLen idxCmp hgetCmp hpc
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
        hr8, evalCond_ne_sub, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpc, true_and, and_true]
      omega
    obtain ⟨fs1, hr1, hpc1, hreg1, hslot1⟩ := h1
    have h2 : ∃ fs2, UnivReach .http op input fs1 fs2 ∧
        fs2.pc = pcNext ∧ fs2.regs.r8 = BitVec.ofNat 64 k ∧ fs2.regs.r11 = fs.regs.r11 ∧
        fs2.regs.r9 = BitVec.ofNat 64 c ∧ fs2.slots = fs.slots := by
      apply httpStep_ex hLen idxMov hgetMov hpc1
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen,
        hpc1, hreg1, hslot1, hr8, hmovEnd, ↓reduceIte, true_and, and_true]
    obtain ⟨fs2, hr2, hres⟩ := h2
    exact ⟨fs2, hr1.trans hr2, by simpa using hres⟩
  · have hne : evalCond .ne (flagsOfSub (BitVec.ofNat 64 k) (BitVec.ofNat 64 j)) = true := by
      rw [evalCond_ne_sub, bv64_ofNat_beq (by omega) (by omega), beq_eq_false_iff_ne.mpr hkj]; rfl
    apply httpStep_ex hLen idxCmp hgetCmp hpc
    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
      hr8, hr9, hne, hkj, ↓reduceIte, true_and, and_true]

/-- 14-character dispatch table for `"content-length"` (`0x84a → 0x92d`). -/
private theorem http_cl_char_dispatch {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {k : Nat} (hk : k < 14) {fs : UnivParserFrame}
    (hpc : fs.pc = 0x84a) (hr8 : fs.regs.r8 = BitVec.ofNat 64 k) :
    ∃ fs', UnivReach .http op input fs fs' ∧
      fs'.pc = 0x92d ∧ fs'.regs.r8 = BitVec.ofNat 64 k ∧ fs'.regs.r11 = fs.regs.r11 ∧
      fs'.regs.r9 = BitVec.ofNat 64 (http1ClBytes.getD k 0) ∧ fs'.slots = fs.slots := by
  -- Step 0: idx 33 @ 0x84a (xorZero r9; cmpRI r8 0; jne 0x85d) + idx 34 @ 0x857 (movImm r9 0x63)
  have h0 : ∃ fs1, UnivReach .http op input fs fs1 ∧ fs1.pc = 0x85d ∧
      fs1.regs.r8 = BitVec.ofNat 64 k ∧ fs1.regs.r11 = fs.regs.r11 ∧
      fs1.regs.r9 = (if k = 0 then 0x63#64 else 0#64) ∧ fs1.slots = fs.slots := by
    by_cases hk0 : k = 0
    · subst hk0
      have ha : ∃ fsa, UnivReach .http op input fs fsa ∧ fsa.pc = 0x857 ∧
          fsa.regs.r8 = 0#64 ∧ fsa.regs.r11 = fs.regs.r11 ∧ fsa.slots = fs.slots := by
        apply httpStep_ex hLen 33 rfl hpc
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
          UnivParserInst.byteLen, hpc, hr8, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
      obtain ⟨fsa, hra, hpca, hr8a, hr11a, hslota⟩ := ha
      have hb : ∃ fsb, UnivReach .http op input fsa fsb ∧ fsb.pc = 0x85d ∧
          fsb.regs.r8 = 0#64 ∧ fsb.regs.r11 = fs.regs.r11 ∧ fsb.regs.r9 = 0x63#64 ∧ fsb.slots = fs.slots := by
        apply httpStep_ex hLen 34 rfl hpca
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen,
          hpca, hr8a, hr11a, hslota, ↓reduceIte, true_and, and_true]
      obtain ⟨fsb, hrb, hres⟩ := hb
      exact ⟨fsb, hra.trans hrb, hres⟩
    · have hne : evalCond .ne (flagsOfSub (BitVec.ofNat 64 k) 0#64) = true := by
        rw [evalCond_ne_sub, bv64_ofNat_beq (by omega) (by decide), beq_eq_false_iff_ne.mpr hk0]; rfl
      apply httpStep_ex hLen 33 rfl hpc
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
        UnivParserInst.byteLen, hr8, hne, hk0, ↓reduceIte, true_and, and_true]
  obtain ⟨f1, r0, pc1, r8_1, r11_1, r9_1, s1⟩ := h0
  obtain ⟨f2, r1, pc2, r8_2, r11_2, r9_2, s2⟩ := http_char_dispatch_step hLen 35 36 0x85d 0x867 0x86d 1 0x6f rfl rfl rfl rfl (by omega) (by decide) pc1 r8_1 r9_1
  obtain ⟨f3, r2, pc3, r8_3, r11_3, r9_3, s3⟩ := http_char_dispatch_step hLen 37 38 0x86d 0x877 0x87d 2 0x6e rfl rfl rfl rfl (by omega) (by decide) pc2 r8_2 r9_2
  obtain ⟨f4, r3, pc4, r8_4, r11_4, r9_4, s4⟩ := http_char_dispatch_step hLen 39 40 0x87d 0x887 0x88d 3 0x74 rfl rfl rfl rfl (by omega) (by decide) pc3 r8_3 r9_3
  obtain ⟨f5, r4, pc5, r8_5, r11_5, r9_5, s5⟩ := http_char_dispatch_step hLen 41 42 0x88d 0x897 0x89d 4 0x65 rfl rfl rfl rfl (by omega) (by decide) pc4 r8_4 r9_4
  obtain ⟨f6, r5, pc6, r8_6, r11_6, r9_6, s6⟩ := http_char_dispatch_step hLen 43 44 0x89d 0x8a7 0x8ad 5 0x6e rfl rfl rfl rfl (by omega) (by decide) pc5 r8_5 r9_5
  obtain ⟨f7, r6, pc7, r8_7, r11_7, r9_7, s7⟩ := http_char_dispatch_step hLen 45 46 0x8ad 0x8b7 0x8bd 6 0x74 rfl rfl rfl rfl (by omega) (by decide) pc6 r8_6 r9_6
  obtain ⟨f8, r7, pc8, r8_8, r11_8, r9_8, s8⟩ := http_char_dispatch_step hLen 47 48 0x8bd 0x8c7 0x8cd 7 0x2d rfl rfl rfl rfl (by omega) (by decide) pc7 r8_7 r9_7
  obtain ⟨f9, r8, pc9, r8_9, r11_9, r9_9, s9⟩ := http_char_dispatch_step hLen 49 50 0x8cd 0x8d7 0x8dd 8 0x6c rfl rfl rfl rfl (by omega) (by decide) pc8 r8_8 r9_8
  obtain ⟨f10, r9, pc10, r8_10, r11_10, r9_10, s10⟩ := http_char_dispatch_step hLen 51 52 0x8dd 0x8e7 0x8ed 9 0x65 rfl rfl rfl rfl (by omega) (by decide) pc9 r8_9 r9_9
  obtain ⟨f11, r10, pc11, r8_11, r11_11, r9_11, s11⟩ := http_char_dispatch_step hLen 53 54 0x8ed 0x8f7 0x8fd 10 0x6e rfl rfl rfl rfl (by omega) (by decide) pc10 r8_10 r9_10
  obtain ⟨f12, r11, pc12, r8_12, r11_12, r9_12, s12⟩ := http_char_dispatch_step hLen 55 56 0x8fd 0x907 0x90d 11 0x67 rfl rfl rfl rfl (by omega) (by decide) pc11 r8_11 r9_11
  obtain ⟨f13, r12, pc13, r8_13, r11_13, r9_13, s13⟩ := http_char_dispatch_step hLen 57 58 0x90d 0x917 0x91d 12 0x74 rfl rfl rfl rfl (by omega) (by decide) pc12 r8_12 r9_12
  obtain ⟨f14, r13, pc14, r8_14, r11_14, r9_14, s14⟩ := http_char_dispatch_step hLen 59 60 0x91d 0x927 0x92d 13 0x68 rfl rfl rfl rfl (by omega) (by decide) pc13 r8_13 r9_13
  refine ⟨f14, (((((((((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans r9).trans r10).trans r11).trans r12).trans r13),
    pc14, r8_14, by rw [r11_14, r11_13, r11_12, r11_11, r11_10, r11_9, r11_8, r11_7, r11_6, r11_5, r11_4, r11_3, r11_2, r11_1], ?_,
    by rw [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]⟩
  rw [r9_14]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _
  | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ => rfl

/-- 17-character dispatch table for `"transfer-encoding"` (`0x9f6 → 0xb09`). -/
private theorem http_te_char_dispatch {op : BitVec 64} {input : List UInt8} (hLen : input.length ≤ 4097)
    {k : Nat} (hk : k < 17) {fs : UnivParserFrame}
    (hpc : fs.pc = 0x9f6) (hr8 : fs.regs.r8 = BitVec.ofNat 64 k) :
    ∃ fs', UnivReach .http op input fs fs' ∧
      fs'.pc = 0xb09 ∧ fs'.regs.r8 = BitVec.ofNat 64 k ∧ fs'.regs.r11 = fs.regs.r11 ∧
      fs'.regs.r9 = BitVec.ofNat 64 (http1TeBytes.getD k 0) ∧ fs'.slots = fs.slots := by
  have h0 : ∃ fs1, UnivReach .http op input fs fs1 ∧ fs1.pc = 0xa09 ∧
      fs1.regs.r8 = BitVec.ofNat 64 k ∧ fs1.regs.r11 = fs.regs.r11 ∧
      fs1.regs.r9 = (if k = 0 then 0x74#64 else 0#64) ∧ fs1.slots = fs.slots := by
    by_cases hk0 : k = 0
    · subst hk0
      have ha : ∃ fsa, UnivReach .http op input fs fsa ∧ fsa.pc = 0xa03 ∧
          fsa.regs.r8 = 0#64 ∧ fsa.regs.r11 = fs.regs.r11 ∧ fsa.slots = fs.slots := by
        apply httpStep_ex hLen 71 rfl hpc
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
          UnivParserInst.byteLen, hpc, hr8, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
      obtain ⟨fsa, hra, hpca, hr8a, hr11a, hslota⟩ := ha
      have hb : ∃ fsb, UnivReach .http op input fsa fsb ∧ fsb.pc = 0xa09 ∧
          fsb.regs.r8 = 0#64 ∧ fsb.regs.r11 = fs.regs.r11 ∧ fsb.regs.r9 = 0x74#64 ∧ fsb.slots = fs.slots := by
        apply httpStep_ex hLen 72 rfl hpca
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen,
          hpca, hr8a, hr11a, hslota, ↓reduceIte, true_and, and_true]
      obtain ⟨fsb, hrb, hres⟩ := hb
      exact ⟨fsb, hra.trans hrb, hres⟩
    · have hne : evalCond .ne (flagsOfSub (BitVec.ofNat 64 k) 0#64) = true := by
        rw [evalCond_ne_sub, bv64_ofNat_beq (by omega) (by decide), beq_eq_false_iff_ne.mpr hk0]; rfl
      apply httpStep_ex hLen 71 rfl hpc
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
        UnivParserInst.byteLen, hr8, hne, hk0, ↓reduceIte, true_and, and_true]
  obtain ⟨f1, r0, pc1, r8_1, r11_1, r9_1, s1⟩ := h0
  obtain ⟨f2, r1, pc2, r8_2, r11_2, r9_2, s2⟩ := http_char_dispatch_step hLen 73 74 0xa09 0xa13 0xa19 1 0x72 rfl rfl rfl rfl (by omega) (by decide) pc1 r8_1 r9_1
  obtain ⟨f3, r2, pc3, r8_3, r11_3, r9_3, s3⟩ := http_char_dispatch_step hLen 75 76 0xa19 0xa23 0xa29 2 0x61 rfl rfl rfl rfl (by omega) (by decide) pc2 r8_2 r9_2
  obtain ⟨f4, r3, pc4, r8_4, r11_4, r9_4, s4⟩ := http_char_dispatch_step hLen 77 78 0xa29 0xa33 0xa39 3 0x6e rfl rfl rfl rfl (by omega) (by decide) pc3 r8_3 r9_3
  obtain ⟨f5, r4, pc5, r8_5, r11_5, r9_5, s5⟩ := http_char_dispatch_step hLen 79 80 0xa39 0xa43 0xa49 4 0x73 rfl rfl rfl rfl (by omega) (by decide) pc4 r8_4 r9_4
  obtain ⟨f6, r5, pc6, r8_6, r11_6, r9_6, s6⟩ := http_char_dispatch_step hLen 81 82 0xa49 0xa53 0xa59 5 0x66 rfl rfl rfl rfl (by omega) (by decide) pc5 r8_5 r9_5
  obtain ⟨f7, r6, pc7, r8_7, r11_7, r9_7, s7⟩ := http_char_dispatch_step hLen 83 84 0xa59 0xa63 0xa69 6 0x65 rfl rfl rfl rfl (by omega) (by decide) pc6 r8_6 r9_6
  obtain ⟨f8, r7, pc8, r8_8, r11_8, r9_8, s8⟩ := http_char_dispatch_step hLen 85 86 0xa69 0xa73 0xa79 7 0x72 rfl rfl rfl rfl (by omega) (by decide) pc7 r8_7 r9_7
  obtain ⟨f9, r8, pc9, r8_9, r11_9, r9_9, s9⟩ := http_char_dispatch_step hLen 87 88 0xa79 0xa83 0xa89 8 0x2d rfl rfl rfl rfl (by omega) (by decide) pc8 r8_8 r9_8
  obtain ⟨f10, r9, pc10, r8_10, r11_10, r9_10, s10⟩ := http_char_dispatch_step hLen 89 90 0xa89 0xa93 0xa99 9 0x65 rfl rfl rfl rfl (by omega) (by decide) pc9 r8_9 r9_9
  obtain ⟨f11, r10, pc11, r8_11, r11_11, r9_11, s11⟩ := http_char_dispatch_step hLen 91 92 0xa99 0xaa3 0xaa9 10 0x6e rfl rfl rfl rfl (by omega) (by decide) pc10 r8_10 r9_10
  obtain ⟨f12, r11, pc12, r8_12, r11_12, r9_12, s12⟩ := http_char_dispatch_step hLen 93 94 0xaa9 0xab3 0xab9 11 0x63 rfl rfl rfl rfl (by omega) (by decide) pc11 r8_11 r9_11
  obtain ⟨f13, r12, pc13, r8_13, r11_13, r9_13, s13⟩ := http_char_dispatch_step hLen 95 96 0xab9 0xac3 0xac9 12 0x6f rfl rfl rfl rfl (by omega) (by decide) pc12 r8_12 r9_12
  obtain ⟨f14, r13, pc14, r8_14, r11_14, r9_14, s14⟩ := http_char_dispatch_step hLen 97 98 0xac9 0xad3 0xad9 13 0x64 rfl rfl rfl rfl (by omega) (by decide) pc13 r8_13 r9_13
  obtain ⟨f15, r14, pc15, r8_15, r11_15, r9_15, s15⟩ := http_char_dispatch_step hLen 99 100 0xad9 0xae3 0xae9 14 0x69 rfl rfl rfl rfl (by omega) (by decide) pc14 r8_14 r9_14
  obtain ⟨f16, r15, pc16, r8_16, r11_16, r9_16, s16⟩ := http_char_dispatch_step hLen 101 102 0xae9 0xaf3 0xaf9 15 0x6e rfl rfl rfl rfl (by omega) (by decide) pc15 r8_15 r9_15
  obtain ⟨f17, r16, pc17, r8_17, r11_17, r9_17, s17⟩ := http_char_dispatch_step hLen 103 104 0xaf9 0xb03 0xb09 16 0x67 rfl rfl rfl rfl (by omega) (by decide) pc16 r8_16 r9_16
  refine ⟨f17, ((((((((((((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans r9).trans r10).trans r11).trans r12).trans r13).trans r14).trans r15).trans r16),
    pc17, r8_17, by rw [r11_17, r11_16, r11_15, r11_14, r11_13, r11_12, r11_11, r11_10, r11_9, r11_8, r11_7, r11_6, r11_5, r11_4, r11_3, r11_2, r11_1], ?_,
    by rw [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]⟩
  rw [r9_17]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
  | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ => rfl
  | _ + 17, h => exact absurd h (by omega)

/-- `"content-length"` 14-byte case-insensitive match loop (`0x7eb → 0x955`). -/
private theorem http_cl_loop_run {op : BitVec 64} {input : List UInt8}
    (hLenHi : input.length ≤ 4096)
    {len i : Nat} (hLenEq : len = input.length) {st : Http1State}
    (hRange : st.lineStart + 14 ≤ input.length) :
    ∀ (rem k : Nat) (acc : Bool) (fs : UnivParserFrame),
      k + rem = 14 →
      fs.pc = 0x7eb →
      fs.regs.r8 = BitVec.ofNat 64 k →
      fs.slots 0x40 = (if acc then 1#64 else 0#64) →
      fs.slots 0x38 = 0xe#64 →
      UnivHttpSlots len i st fs.slots →
      ∃ fs', UnivReach .http op input fs fs' ∧
        fs'.pc = 0x955 ∧
        fs'.slots 0x40 = (if matchBytesCIAcc (input.map UInt8.toNat) st.lineStart acc k (http1ClBytes.drop k) then 1#64 else 0#64) ∧
        fs'.slots 0x38 = 0xe#64 ∧
        UnivHttpSlots len i st fs'.slots
  | 0, k, acc, fs, hsum, hpc, hr8, hacc, h38, hslots => by
    have hk : k = 14 := by omega
    subst hk
    have hLen4097 : input.length ≤ 4097 := by omega
    apply httpStep_ex hLen4097 30 rfl hpc
    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
      hr8, evalCond_uge_sub, ↓reduceIte, true_and, and_true]
    exact ⟨hacc, h38, hslots⟩
  | rem + 1, k, acc, fs, hsum, hpc, hr8, hacc, h38, hslots => by
    have hLen4097 : input.length ≤ 4097 := by omega
    have hkLt : k < 14 := by omega
    have h27c : evalCond .uge (flagsOfSub (BitVec.ofNat 64 k) 0xe#64) = false := by
      rw [evalCond_uge_sub, bv64_ofNat_ule (by decide) (by omega)]
      exact decide_eq_false (by omega)
    have h27 : ∃ fs1, UnivReach .http op input fs fs1 ∧ fs1.pc = 0x7f5 ∧ fs1.regs = fs.regs ∧ fs1.slots = fs.slots := by
      apply httpStep_ex hLen4097 30 rfl hpc
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
        hpc, hr8, h27c, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
    obtain ⟨fs1, hr1, hpc1, hreg1, hslot1⟩ := h27
    let b := (input.map UInt8.toNat).getD (st.lineStart + k) 0
    have hbLt : b < 256 := map_toNat_getD_lt input (st.lineStart + k)
    have hadd_bv : BitVec.ofNat 64 st.lineStart + BitVec.ofNat 64 k = BitVec.ofNat 64 (st.lineStart + k) :=
      bv64_ofNat_add st.lineStart k
    have hmask : BitVec.ofNat 64 (st.lineStart + k) &&& 0xfff#64 = BitVec.ofNat 64 (st.lineStart + k) :=
      bv64_ofNat_and_mask (Or.inr rfl) (by omega)
    have htn : (BitVec.ofNat 64 (st.lineStart + k)).toNat = st.lineStart + k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hltIn : st.lineStart + k < input.length := by omega
    have hgeA : evalCond .ule (flagsOfSub 0x41#64 (BitVec.ofNat 64 b)) = decide (65 ≤ b) := by
      rw [evalCond_ule_sub, bv64_ofNat_ule (by decide) (by omega)]
    have hleZ : evalCond .ule (flagsOfSub (BitVec.ofNat 64 b) 0x5a#64) = decide (b ≤ 90) := by
      rw [evalCond_ule_sub, bv64_ofNat_ule (by omega) (by decide)]
    have h28_to_30 : ∃ fs2, UnivReach .http op input fs1 fs2 ∧ fs2.pc = 0x84a ∧
        fs2.regs.r8 = BitVec.ofNat 64 k ∧ fs2.regs.r11 = BitVec.ofNat 64 (asciiLowerByte b) ∧
        fs2.slots 0x40 = (if acc then 1#64 else 0#64) ∧ fs2.slots 0x38 = 0xe#64 ∧
        UnivHttpSlots len i st fs2.slots := by
      by_cases hup : (decide (65 ≤ b) && decide (b ≤ 90)) = true
      · have hup_a : decide (65 ≤ b) = true := (Bool.and_eq_true _ _ ▸ hup).1
        have hup_z : decide (b ≤ 90) = true := (Bool.and_eq_true _ _ ▸ hup).2
        have h28 : ∃ fsa, UnivReach .http op input fs1 fsa ∧ fsa.pc = 0x83b ∧
            fsa.regs.r8 = BitVec.ofNat 64 k ∧ fsa.regs.r10 = BitVec.ofNat 64 b ∧ fsa.slots = fs.slots := by
          apply httpStep_ex hLen4097 31 rfl hpc1
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, hpc1, hreg1, hslot1, hr8, hslots.slot_ls, hslots.slot_io,
            hadd_bv, hmask, htn, hltIn, input_u8_to_bv64, b, hgeA, hleZ, hup_a, hup_z,
            setcc_clear_or_1, ↓reduceIte, beq_self_eq_true, Bool.and_self, decide_true, true_and, and_true]
        obtain ⟨fsa, hra, hpca, hr8a, hr10a, hslota⟩ := h28
        have h29 : ∃ fsb, UnivReach .http op input fsa fsb ∧ fsb.pc = 0x84a ∧
            fsb.regs.r8 = BitVec.ofNat 64 k ∧ fsb.regs.r11 = BitVec.ofNat 64 (asciiLowerByte b) ∧
            fsb.slots 0x40 = (if acc then 1#64 else 0#64) ∧ fsb.slots 0x38 = 0xe#64 ∧
            UnivHttpSlots len i st fsb.slots := by
          apply httpStep_ex hLen4097 32 rfl hpca
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, setUnivSlot, hpca, hr8a, hr10a, hslota,
            bv64_ofNat_add, asciiLowerByte, hup, ↓reduceIte, true_and, and_true]
          exact ⟨hacc, h38, hslots.set_scratch 0x8 _ (by decide)⟩
        obtain ⟨fsb, hrb, hres⟩ := h29
        exact ⟨fsb, hra.trans hrb, hres⟩
      · have hupF : (decide (65 ≤ b) && decide (b ≤ 90)) = false := Bool.eq_false_iff.mpr hup
        apply httpStep_ex hLen4097 31 rfl hpc1
        cases ha : decide (65 ≤ b) <;> cases hz : decide (b ≤ 90)
        · simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, hpc1, hreg1, hslot1, hr8, hslots.slot_ls, hslots.slot_io,
            hadd_bv, hmask, htn, hltIn, input_u8_to_bv64, b, hgeA, hleZ, ha, hz,
            setcc_clear_or_0, asciiLowerByte, hupF, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, Bool.and_self, decide_true, true_and, and_true]
          exact ⟨hacc, h38, hslots⟩
        · simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, hpc1, hreg1, hslot1, hr8, hslots.slot_ls, hslots.slot_io,
            hadd_bv, hmask, htn, hltIn, input_u8_to_bv64, b, hgeA, hleZ, ha, hz,
            setcc_clear_or_0, setcc_clear_or_1, asciiLowerByte, hupF, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, Bool.and_self, decide_true, true_and, and_true]
          exact ⟨hacc, h38, hslots⟩
        · simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, hpc1, hreg1, hslot1, hr8, hslots.slot_ls, hslots.slot_io,
            hadd_bv, hmask, htn, hltIn, input_u8_to_bv64, b, hgeA, hleZ, ha, hz,
            setcc_clear_or_0, setcc_clear_or_1, asciiLowerByte, hupF, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, Bool.and_self, decide_true, true_and, and_true]
          exact ⟨hacc, h38, hslots⟩
        · simp [ha, hz] at hupF
    obtain ⟨fs2, hr2, hpc2, hr8_2, hr11_2, hacc2, h38_2, hslots2⟩ := h28_to_30
    obtain ⟨fs3, hr3, hpc3, hr8_3, hr11_3, hr9_3, hslot3⟩ := http_cl_char_dispatch hLen4097 hkLt hpc2 hr8_2
    have hlowLt : asciiLowerByte b < 256 := by
      unfold asciiLowerByte
      by_cases hup : (decide (65 ≤ b) && decide (b ≤ 90)) = true
      · simp only [hup, ↓reduceIte]
        have := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hup).2
        omega
      · simp only [hup, Bool.false_eq_true, ↓reduceIte]
        exact hbLt
    let t := http1ClBytes.getD k 0
    have htLt : t < 256 := by
      dsimp only [t]; match k, hkLt with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _
      | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ => decide
    have hdrop : http1ClBytes.drop k = t :: http1ClBytes.drop (k + 1) := by
      dsimp only [t]; match k, hkLt with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _
      | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ => rfl
    have heq_bv : (BitVec.ofNat 64 (asciiLowerByte b) == BitVec.ofNat 64 t) = (asciiLowerByte b == t) :=
      bv64_ofNat_beq (by omega) (by omega)
    have h58_to_60 : ∃ fs4, UnivReach .http op input fs3 fs4 ∧ fs4.pc = 0x7eb ∧
        fs4.regs.r8 = BitVec.ofNat 64 (k + 1) ∧
        fs4.slots 0x40 = (if (acc && (asciiLowerByte b == t)) then 1#64 else 0#64) ∧
        fs4.slots 0x38 = 0xe#64 ∧ UnivHttpSlots len i st fs4.slots := by
      by_cases hm : (asciiLowerByte b == t) = true
      · have h58 : ∃ fsa, UnivReach .http op input fs3 fsa ∧ fsa.pc = 0x94d ∧
            fsa.regs.r8 = BitVec.ofNat 64 k ∧
            fsa.slots 0x40 = (if acc then 1#64 else 0#64) ∧ fsa.slots 0x38 = 0xe#64 ∧
            UnivHttpSlots len i st fsa.slots := by
          apply httpStep_ex hLen4097 61 rfl hpc3
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, setUnivSlot, hpc3, hr8_3, hr11_3, hr11_2, hr9_3, hslot3,
            evalCond_eq_sub, t, heq_bv, hm, setcc_clear_or_1, evalCond_ne_test, ↓reduceIte, true_and, and_true]
          exact ⟨hacc2, h38_2, hslots2.set_scratch 0x10 _ (by decide)⟩
        obtain ⟨fsa, hra, hpca, hr8a, hacca, h38a, hslotsa⟩ := h58
        have h60 : ∃ fsb, UnivReach .http op input fsa fsb ∧ fsb.pc = 0x7eb ∧
            fsb.regs.r8 = BitVec.ofNat 64 (k + 1) ∧
            fsb.slots 0x40 = (if acc then 1#64 else 0#64) ∧ fsb.slots 0x38 = 0xe#64 ∧
            UnivHttpSlots len i st fsb.slots := by
          apply httpStep_ex hLen4097 63 rfl hpca
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, hr8a, bv64_ofNat_add, ↓reduceIte, true_and, and_true]
          exact ⟨hacca, h38a, hslotsa⟩
        obtain ⟨fsb, hrb, hres⟩ := h60
        exact ⟨fsb, hra.trans hrb, by simpa [hm] using hres⟩
      · have hmF : (asciiLowerByte b == t) = false := Bool.eq_false_iff.mpr hm
        have h58 : ∃ fsa, UnivReach .http op input fs3 fsa ∧ fsa.pc = 0x947 ∧
            fsa.regs.r8 = BitVec.ofNat 64 k ∧
            fsa.slots 0x38 = 0xe#64 ∧ UnivHttpSlots len i st fsa.slots := by
          apply httpStep_ex hLen4097 61 rfl hpc3
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, setUnivSlot, hpc3, hr8_3, hr11_3, hr11_2, hr9_3, hslot3,
            evalCond_eq_sub, t, heq_bv, hmF, Bool.false_eq_true, setcc_clear_or_0, evalCond_ne_test, ↓reduceIte, true_and, and_true]
          exact ⟨h38_2, hslots2.set_scratch 0x10 _ (by decide)⟩
        obtain ⟨fsa, hra, hpca, hr8a, h38a, hslotsa⟩ := h58
        have h59 : ∃ fsb, UnivReach .http op input fsa fsb ∧ fsb.pc = 0x94d ∧
            fsb.regs.r8 = BitVec.ofNat 64 k ∧ fsb.slots 0x40 = 0#64 ∧
            fsb.slots 0x38 = 0xe#64 ∧ UnivHttpSlots len i st fsb.slots := by
          apply httpStep_ex hLen4097 62 rfl hpca
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set, UnivParserInst.byteLen,
            setUnivSlot, hpca, hr8a, ↓reduceIte, true_and, and_true]
          exact ⟨h38a, hslotsa.set_scratch 0x40 _ (by decide)⟩
        obtain ⟨fsb, hrb, hpcb, hr8b, haccb, h38b, hslotsb⟩ := h59
        have h60 : ∃ fsc, UnivReach .http op input fsb fsc ∧ fsc.pc = 0x7eb ∧
            fsc.regs.r8 = BitVec.ofNat 64 (k + 1) ∧ fsc.slots 0x40 = 0#64 ∧
            fsc.slots 0x38 = 0xe#64 ∧ UnivHttpSlots len i st fsc.slots := by
          apply httpStep_ex hLen4097 63 rfl hpcb
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, hr8b, bv64_ofNat_add, ↓reduceIte, true_and, and_true]
          exact ⟨haccb, h38b, hslotsb⟩
        obtain ⟨fsc, hrc, hres⟩ := h60
        exact ⟨fsc, (hra.trans hrb).trans hrc, by simpa [hmF] using hres⟩
    obtain ⟨fs4, hr4, hpc4, hr8_4, hacc4, h38_4, hslots4⟩ := h58_to_60
    obtain ⟨fsEnd, hrEnd, hres⟩ :=
      http_cl_loop_run hLenHi hLenEq hRange rem (k + 1) (acc && (asciiLowerByte b == t)) fs4
        (by omega) hpc4 hr8_4 hacc4 h38_4 hslots4
    rw [hdrop]; dsimp only [matchBytesCIAcc]
    exact ⟨fsEnd, (((hr1.trans hr2).trans hr3).trans hr4).trans hrEnd, hres⟩

/-- `"transfer-encoding"` 17-byte case-insensitive match loop (`0x997 → 0xb31`). -/
private theorem http_te_loop_run {op : BitVec 64} {input : List UInt8}
    (hLenHi : input.length ≤ 4096)
    {len i : Nat} (hLenEq : len = input.length) {st : Http1State}
    (hRange : st.lineStart + 17 ≤ input.length) :
    ∀ (rem k : Nat) (acc : Bool) (fs : UnivParserFrame),
      k + rem = 17 →
      fs.pc = 0x997 →
      fs.regs.r8 = BitVec.ofNat 64 k →
      fs.slots 0x48 = (if acc then 1#64 else 0#64) →
      UnivHttpSlots len i st fs.slots →
      ∃ fs', UnivReach .http op input fs fs' ∧
        fs'.pc = 0xb31 ∧
        fs'.slots 0x48 = (if matchBytesCIAcc (input.map UInt8.toNat) st.lineStart acc k (http1TeBytes.drop k) then 1#64 else 0#64) ∧
        UnivHttpSlots len i st fs'.slots
  | 0, k, acc, fs, hsum, hpc, hr8, hacc, hslots => by
    have hk : k = 17 := by omega
    subst hk
    have hLen4097 : input.length ≤ 4097 := by omega
    apply httpStep_ex hLen4097 68 rfl hpc
    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
      hr8, evalCond_uge_sub, ↓reduceIte, true_and, and_true]
    exact ⟨hacc, hslots⟩
  | rem + 1, k, acc, fs, hsum, hpc, hr8, hacc, hslots => by
    have hLen4097 : input.length ≤ 4097 := by omega
    have hkLt : k < 17 := by omega
    have h65c : evalCond .uge (flagsOfSub (BitVec.ofNat 64 k) 0x11#64) = false := by
      rw [evalCond_uge_sub, bv64_ofNat_ule (by decide) (by omega)]
      exact decide_eq_false (by omega)
    have h65 : ∃ fs1, UnivReach .http op input fs fs1 ∧ fs1.pc = 0x9a1 ∧ fs1.regs = fs.regs ∧ fs1.slots = fs.slots := by
      apply httpStep_ex hLen4097 68 rfl hpc
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserInst.byteLen,
        hpc, hr8, h65c, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
    obtain ⟨fs1, hr1, hpc1, hreg1, hslot1⟩ := h65
    let b := (input.map UInt8.toNat).getD (st.lineStart + k) 0
    have hbLt : b < 256 := map_toNat_getD_lt input (st.lineStart + k)
    have hadd_bv : BitVec.ofNat 64 st.lineStart + BitVec.ofNat 64 k = BitVec.ofNat 64 (st.lineStart + k) :=
      bv64_ofNat_add st.lineStart k
    have hmask : BitVec.ofNat 64 (st.lineStart + k) &&& 0xfff#64 = BitVec.ofNat 64 (st.lineStart + k) :=
      bv64_ofNat_and_mask (Or.inr rfl) (by omega)
    have htn : (BitVec.ofNat 64 (st.lineStart + k)).toNat = st.lineStart + k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hltIn : st.lineStart + k < input.length := by omega
    have hgeA : evalCond .ule (flagsOfSub 0x41#64 (BitVec.ofNat 64 b)) = decide (65 ≤ b) := by
      rw [evalCond_ule_sub, bv64_ofNat_ule (by decide) (by omega)]
    have hleZ : evalCond .ule (flagsOfSub (BitVec.ofNat 64 b) 0x5a#64) = decide (b ≤ 90) := by
      rw [evalCond_ule_sub, bv64_ofNat_ule (by omega) (by decide)]
    have h66_to_68 : ∃ fs2, UnivReach .http op input fs1 fs2 ∧ fs2.pc = 0x9f6 ∧
        fs2.regs.r8 = BitVec.ofNat 64 k ∧ fs2.regs.r11 = BitVec.ofNat 64 (asciiLowerByte b) ∧
        fs2.slots 0x48 = (if acc then 1#64 else 0#64) ∧ UnivHttpSlots len i st fs2.slots := by
      by_cases hup : (decide (65 ≤ b) && decide (b ≤ 90)) = true
      · have hup_a : decide (65 ≤ b) = true := (Bool.and_eq_true _ _ ▸ hup).1
        have hup_z : decide (b ≤ 90) = true := (Bool.and_eq_true _ _ ▸ hup).2
        have h66 : ∃ fsa, UnivReach .http op input fs1 fsa ∧ fsa.pc = 0x9e7 ∧
            fsa.regs.r8 = BitVec.ofNat 64 k ∧ fsa.regs.r10 = BitVec.ofNat 64 b ∧ fsa.slots = fs.slots := by
          apply httpStep_ex hLen4097 69 rfl hpc1
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, hpc1, hreg1, hslot1, hr8, hslots.slot_ls, hslots.slot_io,
            hadd_bv, hmask, htn, hltIn, input_u8_to_bv64, b, hgeA, hleZ, hup_a, hup_z,
            setcc_clear_or_1, ↓reduceIte, beq_self_eq_true, Bool.and_self, decide_true, true_and, and_true]
        obtain ⟨fsa, hra, hpca, hr8a, hr10a, hslota⟩ := h66
        have h67 : ∃ fsb, UnivReach .http op input fsa fsb ∧ fsb.pc = 0x9f6 ∧
            fsb.regs.r8 = BitVec.ofNat 64 k ∧ fsb.regs.r11 = BitVec.ofNat 64 (asciiLowerByte b) ∧
            fsb.slots 0x48 = (if acc then 1#64 else 0#64) ∧ UnivHttpSlots len i st fsb.slots := by
          apply httpStep_ex hLen4097 70 rfl hpca
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, setUnivSlot, hpca, hr8a, hr10a, hslota,
            bv64_ofNat_add, asciiLowerByte, hup, ↓reduceIte, true_and, and_true]
          exact ⟨hacc, hslots.set_scratch 0x8 _ (by decide)⟩
        obtain ⟨fsb, hrb, hres⟩ := h67
        exact ⟨fsb, hra.trans hrb, hres⟩
      · have hupF : (decide (65 ≤ b) && decide (b ≤ 90)) = false := Bool.eq_false_iff.mpr hup
        apply httpStep_ex hLen4097 69 rfl hpc1
        cases ha : decide (65 ≤ b) <;> cases hz : decide (b ≤ 90)
        · simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, hpc1, hreg1, hslot1, hr8, hslots.slot_ls, hslots.slot_io,
            hadd_bv, hmask, htn, hltIn, input_u8_to_bv64, b, hgeA, hleZ, ha, hz,
            setcc_clear_or_0, asciiLowerByte, hupF, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, Bool.and_self, decide_true, true_and, and_true]
          exact ⟨hacc, hslots⟩
        · simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, hpc1, hreg1, hslot1, hr8, hslots.slot_ls, hslots.slot_io,
            hadd_bv, hmask, htn, hltIn, input_u8_to_bv64, b, hgeA, hleZ, ha, hz,
            setcc_clear_or_0, setcc_clear_or_1, asciiLowerByte, hupF, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, Bool.and_self, decide_true, true_and, and_true]
          exact ⟨hacc, hslots⟩
        · simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, hpc1, hreg1, hslot1, hr8, hslots.slot_ls, hslots.slot_io,
            hadd_bv, hmask, htn, hltIn, input_u8_to_bv64, b, hgeA, hleZ, ha, hz,
            setcc_clear_or_0, setcc_clear_or_1, asciiLowerByte, hupF, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, Bool.and_self, decide_true, true_and, and_true]
          exact ⟨hacc, hslots⟩
        · simp [ha, hz] at hupF
    obtain ⟨fs2, hr2, hpc2, hr8_2, hr11_2, hacc2, hslots2⟩ := h66_to_68
    obtain ⟨fs3, hr3, hpc3, hr8_3, hr11_3, hr9_3, hslot3⟩ := http_te_char_dispatch hLen4097 hkLt hpc2 hr8_2
    have hlowLt : asciiLowerByte b < 256 := by
      unfold asciiLowerByte
      by_cases hup : (decide (65 ≤ b) && decide (b ≤ 90)) = true
      · simp only [hup, ↓reduceIte]
        have := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hup).2
        omega
      · simp only [hup, Bool.false_eq_true, ↓reduceIte]
        exact hbLt
    let t := http1TeBytes.getD k 0
    have htLt : t < 256 := by
      dsimp only [t]; match k, hkLt with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
      | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ => decide
      | _ + 17, h => exact absurd h (by omega)
    have hdrop : http1TeBytes.drop k = t :: http1TeBytes.drop (k + 1) := by
      dsimp only [t]; match k, hkLt with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _
      | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ => rfl
      | _ + 17, h => exact absurd h (by omega)
    have heq_bv : (BitVec.ofNat 64 (asciiLowerByte b) == BitVec.ofNat 64 t) = (asciiLowerByte b == t) :=
      bv64_ofNat_beq (by omega) (by omega)
    have h102_to_104 : ∃ fs4, UnivReach .http op input fs3 fs4 ∧ fs4.pc = 0x997 ∧
        fs4.regs.r8 = BitVec.ofNat 64 (k + 1) ∧
        fs4.slots 0x48 = (if (acc && (asciiLowerByte b == t)) then 1#64 else 0#64) ∧
        UnivHttpSlots len i st fs4.slots := by
      by_cases hm : (asciiLowerByte b == t) = true
      · have h102 : ∃ fsa, UnivReach .http op input fs3 fsa ∧ fsa.pc = 0xb29 ∧
            fsa.regs.r8 = BitVec.ofNat 64 k ∧
            fsa.slots 0x48 = (if acc then 1#64 else 0#64) ∧ UnivHttpSlots len i st fsa.slots := by
          apply httpStep_ex hLen4097 105 rfl hpc3
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, setUnivSlot, hpc3, hr8_3, hr11_3, hr11_2, hr9_3, hslot3,
            evalCond_eq_sub, t, heq_bv, hm, setcc_clear_or_1, evalCond_ne_test, ↓reduceIte, true_and, and_true]
          exact ⟨hacc2, hslots2.set_scratch 0x10 _ (by decide)⟩
        obtain ⟨fsa, hra, hpca, hr8a, hacca, hslotsa⟩ := h102
        have h104 : ∃ fsb, UnivReach .http op input fsa fsb ∧ fsb.pc = 0x997 ∧
            fsb.regs.r8 = BitVec.ofNat 64 (k + 1) ∧
            fsb.slots 0x48 = (if acc then 1#64 else 0#64) ∧ UnivHttpSlots len i st fsb.slots := by
          apply httpStep_ex hLen4097 107 rfl hpca
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, hr8a, bv64_ofNat_add, ↓reduceIte, true_and, and_true]
          exact ⟨hacca, hslotsa⟩
        obtain ⟨fsb, hrb, hres⟩ := h104
        exact ⟨fsb, hra.trans hrb, by simpa [hm] using hres⟩
      · have hmF : (asciiLowerByte b == t) = false := Bool.eq_false_iff.mpr hm
        have h102 : ∃ fsa, UnivReach .http op input fs3 fsa ∧ fsa.pc = 0xb23 ∧
            fsa.regs.r8 = BitVec.ofNat 64 k ∧ UnivHttpSlots len i st fsa.slots := by
          apply httpStep_ex hLen4097 105 rfl hpc3
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, setUnivSlot, hpc3, hr8_3, hr11_3, hr11_2, hr9_3, hslot3,
            evalCond_eq_sub, t, heq_bv, hmF, Bool.false_eq_true, setcc_clear_or_0, evalCond_ne_test, ↓reduceIte, true_and, and_true]
          exact hslots2.set_scratch 0x10 _ (by decide)
        obtain ⟨fsa, hra, hpca, hr8a, hslotsa⟩ := h102
        have h103 : ∃ fsb, UnivReach .http op input fsa fsb ∧ fsb.pc = 0xb29 ∧
            fsb.regs.r8 = BitVec.ofNat 64 k ∧ fsb.slots 0x48 = 0#64 ∧ UnivHttpSlots len i st fsb.slots := by
          apply httpStep_ex hLen4097 106 rfl hpca
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set, UnivParserInst.byteLen,
            setUnivSlot, hpca, hr8a, ↓reduceIte, true_and, and_true]
          exact hslotsa.set_scratch 0x48 _ (by decide)
        obtain ⟨fsb, hrb, hpcb, hr8b, haccb, hslotsb⟩ := h103
        have h104 : ∃ fsc, UnivReach .http op input fsb fsc ∧ fsc.pc = 0x997 ∧
            fsc.regs.r8 = BitVec.ofNat 64 (k + 1) ∧ fsc.slots 0x48 = 0#64 ∧ UnivHttpSlots len i st fsc.slots := by
          apply httpStep_ex hLen4097 107 rfl hpcb
          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, hr8b, bv64_ofNat_add, ↓reduceIte, true_and, and_true]
          exact ⟨haccb, hslotsb⟩
        obtain ⟨fsc, hrc, hres⟩ := h104
        exact ⟨fsc, (hra.trans hrb).trans hrc, by simpa [hmF] using hres⟩
    obtain ⟨fs4, hr4, hpc4, hr8_4, hacc4, hslots4⟩ := h102_to_104
    obtain ⟨fsEnd, hrEnd, hres⟩ :=
      http_te_loop_run hLenHi hLenEq hRange rem (k + 1) (acc && (asciiLowerByte b == t)) fs4
        (by omega) hpc4 hr8_4 hacc4 hslots4
    rw [hdrop]; dsimp only [matchBytesCIAcc]
    exact ⟨fsEnd, (((hr1.trans hr2).trans hr3).trans hr4).trans hrEnd, hres⟩

/-- Helper: prove `matchBytesExact bs vStart http1VerBytes` equals the 8-byte conjunction. -/
private theorem matchBytesExact_http1Ver (bs : List Nat) (v : Nat) :
    matchBytesExact bs v http1VerBytes =
      (decide (bs.getD v 0 = 0x48) && decide (bs.getD (v + 1) 0 = 0x54) &&
       decide (bs.getD (v + 2) 0 = 0x54) && decide (bs.getD (v + 3) 0 = 0x50) &&
       decide (bs.getD (v + 4) 0 = 0x2f) && decide (bs.getD (v + 5) 0 = 0x31) &&
       decide (bs.getD (v + 6) 0 = 0x2e) && decide (bs.getD (v + 7) 0 = 0x31)) := by
  unfold matchBytesExact http1VerBytes
  simp only [matchBytesExact.go, Nat.add_zero]
  cases h0 : (bs.getD v 0 == 72) <;>
  cases h1 : (bs.getD (v + 1) 0 == 84) <;>
  cases h2 : (bs.getD (v + 2) 0 == 84) <;>
  cases h3 : (bs.getD (v + 3) 0 == 80) <;>
  cases h4 : (bs.getD (v + 4) 0 == 47) <;>
  cases h5 : (bs.getD (v + 5) 0 == 49) <;>
  cases h6 : (bs.getD (v + 6) 0 == 46) <;>
  cases h7 : (bs.getD (v + 7) 0 == 49) <;>
  simp_all [beq_iff_eq]

/-- Split 4-subblock `"HTTP/1.1"` version check (`0x3a6 → 0x4b1 → 0x55e → 0x603 → {0x6b1, 0x6a6}`). -/
private theorem http_ver_match_run {op : BitVec 64} {input : List UInt8}
    (hLenHi : input.length ≤ 4096)
    {len i vStart : Nat} {st : Http1State} {fs : UnivParserFrame}
    (hvRange : vStart + 8 ≤ input.length)
    (hpc : fs.pc = 0x3a6)
    (h38 : fs.slots 0x38 = BitVec.ofNat 64 vStart)
    (hslots : UnivHttpSlots len i st fs.slots) :
    ∃ fs', UnivReach .http op input fs fs' ∧
      fs'.pc = (if matchBytesExact (input.map UInt8.toNat) vStart http1VerBytes then 0x6b1 else 0x6a6) ∧
      UnivHttpSlots len i st fs'.slots := by
  have hLen4097 : input.length ≤ 4097 := by omega
  let pkt := input.map UInt8.toNat
  -- Sub-block 12.0 @ 0x3a6 -> 0x4b1: compute 8 masked offsets into b0,e0,e8,f0,f8,100,108,38
  have ha0 : BitVec.ofNat 64 vStart &&& 0xfff#64 = BitVec.ofNat 64 vStart :=
    bv64_ofNat_and_mask (Or.inr rfl) (by omega)
  have ha1 : BitVec.ofNat 64 vStart + 1#64 = BitVec.ofNat 64 (vStart + 1) := bv64_ofNat_add vStart 1
  have ha2 : BitVec.ofNat 64 vStart + 2#64 = BitVec.ofNat 64 (vStart + 2) := bv64_ofNat_add vStart 2
  have ha3 : BitVec.ofNat 64 vStart + 3#64 = BitVec.ofNat 64 (vStart + 3) := bv64_ofNat_add vStart 3
  have ha4 : BitVec.ofNat 64 vStart + 4#64 = BitVec.ofNat 64 (vStart + 4) := bv64_ofNat_add vStart 4
  have ha5 : BitVec.ofNat 64 vStart + 5#64 = BitVec.ofNat 64 (vStart + 5) := bv64_ofNat_add vStart 5
  have ha6 : BitVec.ofNat 64 vStart + 6#64 = BitVec.ofNat 64 (vStart + 6) := bv64_ofNat_add vStart 6
  have ha7 : BitVec.ofNat 64 vStart + 7#64 = BitVec.ofNat 64 (vStart + 7) := bv64_ofNat_add vStart 7
  have hm1 : BitVec.ofNat 64 (vStart + 1) &&& 0xfff#64 = BitVec.ofNat 64 (vStart + 1) := bv64_ofNat_and_mask (Or.inr rfl) (by omega)
  have hm2 : BitVec.ofNat 64 (vStart + 2) &&& 0xfff#64 = BitVec.ofNat 64 (vStart + 2) := bv64_ofNat_and_mask (Or.inr rfl) (by omega)
  have hm3 : BitVec.ofNat 64 (vStart + 3) &&& 0xfff#64 = BitVec.ofNat 64 (vStart + 3) := bv64_ofNat_and_mask (Or.inr rfl) (by omega)
  have hm4 : BitVec.ofNat 64 (vStart + 4) &&& 0xfff#64 = BitVec.ofNat 64 (vStart + 4) := bv64_ofNat_and_mask (Or.inr rfl) (by omega)
  have hm5 : BitVec.ofNat 64 (vStart + 5) &&& 0xfff#64 = BitVec.ofNat 64 (vStart + 5) := bv64_ofNat_and_mask (Or.inr rfl) (by omega)
  have hm6 : BitVec.ofNat 64 (vStart + 6) &&& 0xfff#64 = BitVec.ofNat 64 (vStart + 6) := bv64_ofNat_and_mask (Or.inr rfl) (by omega)
  have hm7 : BitVec.ofNat 64 (vStart + 7) &&& 0xfff#64 = BitVec.ofNat 64 (vStart + 7) := bv64_ofNat_and_mask (Or.inr rfl) (by omega)
  have h12_0 : ∃ f1, UnivReach .http op input fs f1 ∧ f1.pc = 0x4b1 ∧
      f1.slots 0xb0 = BitVec.ofNat 64 vStart ∧ f1.slots 0xe0 = BitVec.ofNat 64 (vStart + 1) ∧
      f1.slots 0xe8 = BitVec.ofNat 64 (vStart + 2) ∧ f1.slots 0xf0 = BitVec.ofNat 64 (vStart + 3) ∧
      f1.slots 0xf8 = BitVec.ofNat 64 (vStart + 4) ∧ f1.slots 0x100 = BitVec.ofNat 64 (vStart + 5) ∧
      f1.slots 0x108 = BitVec.ofNat 64 (vStart + 6) ∧ f1.slots 0x38 = BitVec.ofNat 64 (vStart + 7) ∧
      UnivHttpSlots len i st f1.slots := by
    apply httpStep_ex hLen4097 12 rfl hpc
    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
      UnivParserInst.byteLen, evalAluOp, setUnivSlot, hpc, h38,
      ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hm1, hm2, hm3, hm4, hm5, hm6, hm7, ↓reduceIte, true_and, and_true]
    exact       ((((((((((((((hslots.set_scratch 0xb0 _ (by decide)).set_scratch 0xb8 _ (by decide)).set_scratch 0xe0 _ (by decide)).set_scratch 0xb8 _ (by decide)).set_scratch 0xe8 _ (by decide)).set_scratch 0xb8 _ (by decide)).set_scratch 0xf0 _ (by decide)).set_scratch 0xb8 _ (by decide)).set_scratch 0xf8 _ (by decide)).set_scratch 0xb8 _ (by decide)).set_scratch 0x100 _ (by decide)).set_scratch 0xb8 _ (by decide)).set_scratch 0x108 _ (by decide)).set_scratch 0xb8 _ (by decide)).set_scratch 0x38 _ (by decide)
  obtain ⟨f1, hr1, pc1, s_b0, s_e0, s_e8, s_f0, s_f8, s_100, s_108, s_38, hs1⟩ := h12_0
  -- Sub-block 12.1 @ 0x4b1 -> 0x55e: load 8 bytes into b8,b0,e0,e8,f0,f8,100,108
  have tn0 : (BitVec.ofNat 64 vStart).toNat = vStart := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have tn1 : (BitVec.ofNat 64 (vStart + 1)).toNat = vStart + 1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have tn2 : (BitVec.ofNat 64 (vStart + 2)).toNat = vStart + 2 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have tn3 : (BitVec.ofNat 64 (vStart + 3)).toNat = vStart + 3 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have tn4 : (BitVec.ofNat 64 (vStart + 4)).toNat = vStart + 4 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have tn5 : (BitVec.ofNat 64 (vStart + 5)).toNat = vStart + 5 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have tn6 : (BitVec.ofNat 64 (vStart + 6)).toNat = vStart + 6 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have tn7 : (BitVec.ofNat 64 (vStart + 7)).toNat = vStart + 7 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have lt0 : vStart < input.length := by omega
  have lt1 : vStart + 1 < input.length := by omega
  have lt2 : vStart + 2 < input.length := by omega
  have lt3 : vStart + 3 < input.length := by omega
  have lt4 : vStart + 4 < input.length := by omega
  have lt5 : vStart + 5 < input.length := by omega
  have lt6 : vStart + 6 < input.length := by omega
  have lt7 : vStart + 7 < input.length := by omega
  have h12_1 : ∃ f2, UnivReach .http op input f1 f2 ∧ f2.pc = 0x55e ∧
      f2.slots 0xb8 = BitVec.ofNat 64 (pkt.getD vStart 0) ∧
      f2.slots 0xb0 = BitVec.ofNat 64 (pkt.getD (vStart + 1) 0) ∧
      f2.slots 0xe0 = BitVec.ofNat 64 (pkt.getD (vStart + 2) 0) ∧
      f2.slots 0xe8 = BitVec.ofNat 64 (pkt.getD (vStart + 3) 0) ∧
      f2.slots 0xf0 = BitVec.ofNat 64 (pkt.getD (vStart + 4) 0) ∧
      f2.slots 0xf8 = BitVec.ofNat 64 (pkt.getD (vStart + 5) 0) ∧
      f2.slots 0x100 = BitVec.ofNat 64 (pkt.getD (vStart + 6) 0) ∧
      f2.slots 0x108 = BitVec.ofNat 64 (pkt.getD (vStart + 7) 0) ∧
      UnivHttpSlots len i st f2.slots := by
    apply httpStep_ex hLen4097 13 rfl pc1
    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
      UnivParserInst.byteLen, setUnivSlot, pc1, hs1.slot_io,
      s_b0, s_e0, s_e8, s_f0, s_f8, s_100, s_108, s_38,
      tn0, tn1, tn2, tn3, tn4, tn5, tn6, tn7, lt0, lt1, lt2, lt3, lt4, lt5, lt6, lt7,
      input_u8_to_bv64, pkt, ↓reduceIte, beq_self_eq_true, Bool.and_self, decide_true, true_and, and_true]
    exact       ((((((((hs1.set_scratch 0xb8 _ (by decide)).set_scratch 0xb0 _ (by decide)).set_scratch 0xe0 _ (by decide)).set_scratch 0xe8 _ (by decide)).set_scratch 0xf0 _ (by decide)).set_scratch 0xf8 _ (by decide)).set_scratch 0x100 _ (by decide)).set_scratch 0x108 _ (by decide))
  obtain ⟨f2, hr2, pc2, vb0, vb1, vb2, vb3, vb4, vb5, vb6, vb7, hs2⟩ := h12_1
  -- Sub-block 12.2 @ 0x55e -> 0x603: compare each byte against "HTTP/1.1"
  let c0 := decide (pkt.getD vStart 0 = 0x48)
  let c1 := decide (pkt.getD (vStart + 1) 0 = 0x54)
  let c2 := decide (pkt.getD (vStart + 2) 0 = 0x54)
  let c3 := decide (pkt.getD (vStart + 3) 0 = 0x50)
  let c4 := decide (pkt.getD (vStart + 4) 0 = 0x2f)
  let c5 := decide (pkt.getD (vStart + 5) 0 = 0x31)
  let c6 := decide (pkt.getD (vStart + 6) 0 = 0x2e)
  let c7 := decide (pkt.getD (vStart + 7) 0 = 0x31)
  have heq0 : (BitVec.ofNat 64 (pkt.getD vStart 0) == 0x48#64) = c0 := by
    rw [bv64_ofNat_beq (Nat.lt_trans (map_toNat_getD_lt input vStart) (by decide)) (by decide)]; rfl
  have heq1 : (BitVec.ofNat 64 (pkt.getD (vStart + 1) 0) == 0x54#64) = c1 := by
    rw [bv64_ofNat_beq (Nat.lt_trans (map_toNat_getD_lt input (vStart + 1)) (by decide)) (by decide)]; rfl
  have heq2 : (BitVec.ofNat 64 (pkt.getD (vStart + 2) 0) == 0x54#64) = c2 := by
    rw [bv64_ofNat_beq (Nat.lt_trans (map_toNat_getD_lt input (vStart + 2)) (by decide)) (by decide)]; rfl
  have heq3 : (BitVec.ofNat 64 (pkt.getD (vStart + 3) 0) == 0x50#64) = c3 := by
    rw [bv64_ofNat_beq (Nat.lt_trans (map_toNat_getD_lt input (vStart + 3)) (by decide)) (by decide)]; rfl
  have heq4 : (BitVec.ofNat 64 (pkt.getD (vStart + 4) 0) == 0x2f#64) = c4 := by
    rw [bv64_ofNat_beq (Nat.lt_trans (map_toNat_getD_lt input (vStart + 4)) (by decide)) (by decide)]; rfl
  have heq5 : (BitVec.ofNat 64 (pkt.getD (vStart + 5) 0) == 0x31#64) = c5 := by
    rw [bv64_ofNat_beq (Nat.lt_trans (map_toNat_getD_lt input (vStart + 5)) (by decide)) (by decide)]; rfl
  have heq6 : (BitVec.ofNat 64 (pkt.getD (vStart + 6) 0) == 0x2e#64) = c6 := by
    rw [bv64_ofNat_beq (Nat.lt_trans (map_toNat_getD_lt input (vStart + 6)) (by decide)) (by decide)]; rfl
  have heq7 : (BitVec.ofNat 64 (pkt.getD (vStart + 7) 0) == 0x31#64) = c7 := by
    rw [bv64_ofNat_beq (Nat.lt_trans (map_toNat_getD_lt input (vStart + 7)) (by decide)) (by decide)]; rfl
  have h12_2 : ∃ f3, UnivReach .http op input f2 f3 ∧ f3.pc = 0x603 ∧
      f3.slots 0x38 = (if c0 then 1#64 else 0#64) ∧ f3.slots 0xb8 = (if c1 then 1#64 else 0#64) ∧
      f3.slots 0xb0 = (if c2 then 1#64 else 0#64) ∧ f3.slots 0xe0 = (if c3 then 1#64 else 0#64) ∧
      f3.slots 0xe8 = (if c4 then 1#64 else 0#64) ∧ f3.slots 0xf0 = (if c5 then 1#64 else 0#64) ∧
      f3.slots 0xf8 = (if c6 then 1#64 else 0#64) ∧ f3.slots 0x100 = (if c7 then 1#64 else 0#64) ∧
      UnivHttpSlots len i st f3.slots := by
    apply httpStep_ex hLen4097 14 rfl pc2
    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
      UnivParserInst.byteLen, setUnivSlot, pc2, vb0, vb1, vb2, vb3, vb4, vb5, vb6, vb7,
      evalCond_eq_sub, heq0, heq1, heq2, heq3, heq4, heq5, heq6, heq7, setcc_clear_or, ↓reduceIte, true_and, and_true]
    exact       ((((((((hs2.set_scratch 0x38 _ (by decide)).set_scratch 0xb8 _ (by decide)).set_scratch 0xb0 _ (by decide)).set_scratch 0xe0 _ (by decide)).set_scratch 0xe8 _ (by decide)).set_scratch 0xf0 _ (by decide)).set_scratch 0xf8 _ (by decide)).set_scratch 0x100 _ (by decide))
  obtain ⟨f3, hr3, pc3, sc0, sc1, sc2, sc3, sc4, sc5, sc6, sc7, hs3⟩ := h12_2
  -- Sub-block 12.3 @ 0x603 -> {0x6b1, 0x6a6}: AND all 8 booleans and branch
  have h12_3 : ∃ f4, UnivReach .http op input f3 f4 ∧
      f4.pc = (if (c0 && c1 && c2 && c3 && c4 && c5 && c6 && c7) then 0x6b1 else 0x6a6) ∧
      UnivHttpSlots len i st f4.slots := by
    apply httpStep_ex hLen4097 15 rfl pc3
    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
      UnivParserInst.byteLen, evalAluOp, setUnivSlot, pc3, sc0, sc1, sc2, sc3, sc4, sc5, sc6, sc7,
      bv64_ite_and, evalCond_ne_test, ↓reduceIte, true_and, and_true]
    refine ⟨?_, (((((((hs3.set_scratch 0x108 _ (by decide)).set_scratch 0x38 _ (by decide)).set_scratch 0xb0 _ (by decide)).set_scratch 0x38 _ (by decide)).set_scratch 0xb0 _ (by decide)).set_scratch 0x38 _ (by decide)).set_scratch 0xb0 _ (by decide))⟩
    cases (c0 && c1 && c2 && c3 && c4 && c5 && c6 && c7) <;> rfl
  obtain ⟨f4, hr4, pc4, hs4⟩ := h12_3
  refine ⟨f4, ((hr1.trans hr2).trans hr3).trans hr4, ?_, hs4⟩
  rw [pc4, matchBytesExact_http1Ver]

/-- Helper for updating one live HTTP slot in `UnivHttpSlots`. -/
private theorem UnivHttpSlots.set_err {len i : Nat} {st : Http1State} {s : Nat → BitVec 64}
    (h : UnivHttpSlots len i st s) (e : Int) :
    UnivHttpSlots len i { st with err := e } (setUnivSlot s 0x30 (BitVec.ofInt 64 e)) :=
  ⟨by simp [setUnivSlot, h.slot_ctx], by simp [setUnivSlot, h.slot_io], by simp [setUnivSlot, h.slot_len],
   by simp [setUnivSlot], by simp [setUnivSlot, h.slot_done], by simp [setUnivSlot, h.slot_lidx],
   by simp [setUnivSlot, h.slot_ls], by simp [setUnivSlot, h.slot_cl], by simp [setUnivSlot, h.slot_te],
   by simp [setUnivSlot, h.slot_bo], by simp [setUnivSlot, h.slot_elf], by simp [setUnivSlot, h.slot_rsp],
   by simp [setUnivSlot, h.slot_sp1], by simp [setUnivSlot, h.slot_sp2], by simp [setUnivSlot, h.slot_scol],
   by simp [setUnivSlot, h.slot_coff], by simp [setUnivSlot, h.slot_i]⟩

/-- One outer-loop iteration of HTTP/1.1 (`0xe1 → 0xe1`), matching `http1StepByte` bit-for-bit. -/
private theorem http_byte_step_run {op : BitVec 64} {input : List UInt8}
    (hLenLo : 1 ≤ input.length) (hLenHi : input.length ≤ 4096)
    {i : Nat} (hiLt : i < input.length) {st : Http1State}
    (hwf : UnivHttpStateWF i st) {fs : UnivParserFrame}
    (hinv : UnivHttpInv input.length i st fs) :
    ∃ fs', UnivReach .http op input fs fs' ∧
      UnivHttpInv input.length (i + 1) (http1StepByte (input.map UInt8.toNat) st i) fs' := by
  have hLen4097 : input.length ≤ 4097 := by omega
  let pkt := input.map UInt8.toNat
  have hslots0 : UnivHttpSlots input.length i st fs.slots := hinv.toSlots
  -- Block #3 @ 0xe1: cmp i, len; jae 0xd13 -> falls through to 0xf5
  have h3c : evalCond .uge (flagsOfSub (BitVec.ofNat 64 i) (BitVec.ofNat 64 input.length)) = false := by
    rw [evalCond_uge_sub, bv64_ofNat_ule (by omega) (by omega)]
    exact decide_eq_false (by omega)
  have h3 : ∃ fs3, UnivReach .http op input fs fs3 ∧ fs3.pc = 0xf5 ∧ fs3.slots = fs.slots := by
    apply httpStep_ex hLen4097 3 rfl hinv.pc_eq
    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
      UnivParserInst.byteLen, hinv.pc_eq, hinv.slot_i, hinv.slot_len, h3c, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
  obtain ⟨fs3, hr3, hpc3, hslot3⟩ := h3
  have hs3 : UnivHttpSlots input.length i st fs3.slots := by rwa [hslot3]
  -- Block #4 @ 0xf5: check err == 0 && done == 0
  by_cases hstop : (st.err != 0 || st.done) = true
  · have h4 : ∃ fs4, UnivReach .http op input fs3 fs4 ∧ fs4.pc = 0xd03 ∧ UnivHttpSlots input.length i st fs4.slots := by
      apply httpStep_ex hLen4097 4 rfl hpc3
      have herr_rng := hwf.err_range
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hstop
      rcases hstop with herr_ne | hdone
      · have he : (fs3.slots 0x30 == 0#64) = false := by
          rw [hs3.slot_err]; exact bv64_ofInt_ne_zero (by omega) (by omega) herr_ne
        cases hd : (fs3.slots 0xd0 == 0#64) <;>
          (simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, setUnivSlot, evalCond_eq_sub, he, hd,
            setcc_clear_or_0, setcc_clear_or_1, Bool.false_eq_true, ↓reduceIte, true_and, and_true];
           exact ((hs3.set_scratch 0x38 _ (by decide)).set_scratch 0x50 _ (by decide)).set_scratch 0x78 _ (by decide))
      · have hd : (fs3.slots 0xd0 == 0#64) = false := by rw [hs3.slot_done, hdone]; rfl
        cases he : (fs3.slots 0x30 == 0#64) <;>
          (simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, setUnivSlot, evalCond_eq_sub, he, hd,
            setcc_clear_or_0, setcc_clear_or_1, Bool.false_eq_true, ↓reduceIte, true_and, and_true];
           exact ((hs3.set_scratch 0x38 _ (by decide)).set_scratch 0x50 _ (by decide)).set_scratch 0x78 _ (by decide))
    obtain ⟨fs4, hr4, hpc4, hs4⟩ := h4
    obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_d03 hLen4097 hpc4 hs4
    have hstep_eq : http1StepByte pkt st i = st := by unfold http1StepByte; simp only [hstop, ↓reduceIte, true_and, and_true]
    exact ⟨fsEnd, (hr3.trans hr4).trans hrEnd, by rwa [hstep_eq]⟩
  · -- Active branch: st.err = 0 ∧ st.done = false
    have herr0 : st.err = 0 := Classical.byContradiction fun hne => hstop (by simp [hne])
    have hdone0 : st.done = false := by cases h : st.done <;> simp_all
    have h4 : ∃ fs4, UnivReach .http op input fs3 fs4 ∧ fs4.pc = 0x132 ∧ UnivHttpSlots input.length i st fs4.slots := by
      apply httpStep_ex hLen4097 4 rfl hpc3
      have he0 : fs3.slots 0x30 = 0#64 := by rw [hs3.slot_err, herr0]; rfl
      have hd0 : fs3.slots 0xd0 = 0#64 := by rw [hs3.slot_done, hdone0]; rfl
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
        UnivParserInst.byteLen, evalAluOp, setUnivSlot, evalCond_eq_sub, hpc3, he0, hd0,
        setcc_clear_or_1, ↓reduceIte, true_and, and_true]
      exact ((hs3.set_scratch 0x38 _ (by decide)).set_scratch 0x50 _ (by decide)).set_scratch 0x78 _ (by decide)
    obtain ⟨fs4, hr4, hpc4, hs4⟩ := h4
    -- Block #5 @ 0x132: load b := pkt.getD i 0, classify isTab/isLf/isCr/isDel/badCtrl
    let b := pkt.getD i 0
    have hbLt : b < 256 := map_toNat_getD_lt input i
    have hmask : BitVec.ofNat 64 i &&& 0xfff#64 = BitVec.ofNat 64 i :=
      bv64_ofNat_and_mask (Or.inr rfl) (by omega)
    have hitn : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hlt20 : evalCond .ult (flagsOfSub (BitVec.ofNat 64 b) 0x20#64) = decide (b < 32) := by
      rw [evalCond_ult_sub, bv64_ofNat_ult (by omega) (by decide)]
    have heq9 : (BitVec.ofNat 64 b == 0x9#64) = (b == 9) := bv64_ofNat_beq (by omega) (by decide)
    have heqA : (BitVec.ofNat 64 b == 0xa#64) = (b == 10) := bv64_ofNat_beq (by omega) (by decide)
    have heqD : (BitVec.ofNat 64 b == 0xd#64) = (b == 13) := bv64_ofNat_beq (by omega) (by decide)
    have heq7F : (BitVec.ofNat 64 b == 0x7f#64) = (b == 127) := bv64_ofNat_beq (by omega) (by decide)
    let isTab := (b == 9)
    let isLf  := (b == 10)
    let isCr  := (b == 13)
    let badCtrl := ((decide (b < 32) && !(isTab || isLf || isCr)) || (b == 127))
    have h5 : ∃ fs5, UnivReach .http op input fs4 fs5 ∧
        fs5.pc = (if badCtrl then 0x21e else 0x22e) ∧
        fs5.slots 0x50 = BitVec.ofNat 64 b ∧
        fs5.slots 0xa0 = (if isTab then 1#64 else 0#64) ∧
        fs5.slots 0x78 = (if isLf then 1#64 else 0#64) ∧
        fs5.slots 0xa8 = (if isCr then 1#64 else 0#64) ∧
        UnivHttpSlots input.length i st fs5.slots := by
      apply httpStep_ex hLen4097 5 rfl hpc4
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
        UnivParserInst.byteLen, evalAluOp, setUnivSlot, hpc4, hs4.slot_i, hs4.slot_io,
        hmask, hitn, hiLt, input_u8_to_bv64, b, pkt, isTab, isLf, isCr, badCtrl, hlt20, evalCond_eq_sub,
        heq9, heqA, heqD, heq7F, setcc_clear_or, bv64_ite_or, bv64_ite_and, bv64_ite_bool_beq0,
        evalCond_eq_test, ↓reduceIte, beq_self_eq_true, Bool.and_self, decide_true, true_and, and_true]
      refine ⟨?_,         (((((((((((hs4.set_scratch 0x38 _ (by decide)).set_scratch 0x50 _ (by decide)).set_scratch 0x38 _ (by decide)).set_scratch 0xa0 _ (by decide)).set_scratch 0x78 _ (by decide)).set_scratch 0xa8 _ (by decide)).set_scratch 0xb0 _ (by decide)).set_scratch 0xb8 _ (by decide)).set_scratch 0xd8 _ (by decide)).set_scratch 0xb8 _ (by decide)).set_scratch 0xd8 _ (by decide)).set_scratch 0x38 _ (by decide)⟩
      have hsw : ∀ (c : Bool), (if (!c) = true then 0x22e else 0x21e) = (if c = true then 0x21e else 0x22e) := by
        intro c; cases c <;> rfl
      exact hsw _
    obtain ⟨fs5, hr5, hpc5, sb5, stab5, slf5, scr5, hs5⟩ := h5
    have hrPref5 : UnivReach .http op input fs fs5 := (hr3.trans hr4).trans hr5
    by_cases hbad : badCtrl = true
    · -- badCtrl = true -> idx 6 @ 0x21e sets err := -3, jumps to 0xd03
      simp only [hbad, ↓reduceIte, true_and, and_true] at hpc5
      have h6 : ∃ fs6, UnivReach .http op input fs5 fs6 ∧ fs6.pc = 0xd03 ∧
          UnivHttpSlots input.length i { st with err := -3 } fs6.slots := by
        apply httpStep_ex hLen4097 6 rfl hpc5
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
          UnivParserInst.byteLen, setUnivSlot, ↓reduceIte, true_and, and_true]
        exact hs5.set_err (-3)
      obtain ⟨fs6, hr6, hpc6, hs6⟩ := h6
      obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_d03 hLen4097 hpc6 hs6
      have hstep_eq : http1StepByte pkt st i = { st with err := -3 } := by
        unfold http1StepByte; simp only [hstop, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
        exact if_pos hbad
      exact ⟨fsEnd, (hrPref5.trans hr6).trans hrEnd, by rwa [hstep_eq]⟩
    · -- badCtrl = false -> idx 7 @ 0x22e: cmp [rbp-0x88], 1; jne 0xbbf
      have hbadF : badCtrl = false := Bool.eq_false_iff.mpr hbad
      have hbadExp : ((decide (pkt.getD i 0 < 32) && !(pkt.getD i 0 == 9 || pkt.getD i 0 == 10 || pkt.getD i 0 == 13)) || (pkt.getD i 0 == 127)) = false := hbadF
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte, true_and, and_true] at hpc5
      cases helf : st.expectLf
      · -- expectLf = false -> #7 jumps to 0xbbf (idx 117)
        have h7 : ∃ fs7, UnivReach .http op input fs5 fs7 ∧ fs7.pc = 0xbbf ∧ fs7.slots = fs5.slots := by
          apply httpStep_ex hLen4097 7 rfl hpc5
          simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
            hs5.slot_elf, helf, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
        obtain ⟨fs7, hr7, hpc7, hslot7⟩ := h7
        have hs7 : UnivHttpSlots input.length i st fs7.slots := by rwa [hslot7]
        have hrPref7 : UnivReach .http op input fs fs7 := hrPref5.trans hr7
        -- idx 117 @ 0xbbf: test isCr
        cases hcr : isCr
        · have hcrExp : (pkt.getD i 0 == 13) = false := hcr -- isCr = false -> jump to 0xbe0 (idx 119)
          have h117 : ∃ fs119, UnivReach .http op input fs7 fs119 ∧ fs119.pc = 0xbe0 ∧ fs119.slots = fs5.slots := by
            apply httpStep_ex hLen4097 117 rfl hpc7
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, hslot7, scr5, hcr, evalCond_eq_test, ↓reduceIte, true_and, and_true]
          obtain ⟨fs119, hr117, hpc119, hslot119⟩ := h117
          -- idx 119 @ 0xbe0: test isLf
          cases hlf : isLf
          · have hlfExp : (pkt.getD i 0 == 10) = false := hlf -- isLf = false -> jump to 0xbfd (idx 121)
            have h119 : ∃ fs121, UnivReach .http op input fs119 fs121 ∧ fs121.pc = 0xbfd ∧ fs121.slots = fs5.slots := by
              apply httpStep_ex hLen4097 119 rfl hpc119
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                UnivParserInst.byteLen, hslot119, slf5, hlf, evalCond_eq_test, ↓reduceIte, true_and, and_true]
            obtain ⟨fs121, hr119, hpc121, hslot121⟩ := h119
            have hs121 : UnivHttpSlots input.length i st fs121.slots := by rwa [hslot121]
            have hrPref121 : UnivReach .http op input fs fs121 := (hrPref7.trans hr117).trans hr119
            -- idx 121 @ 0xbfd: cmp lineIdx, 0
            by_cases hli0 : st.lineIdx = 0
            · -- Request line byte
              have h121 : ∃ fs122, UnivReach .http op input fs121 fs122 ∧ fs122.pc = 0xc08 ∧ fs122.slots = fs5.slots := by
                apply httpStep_ex hLen4097 121 rfl hpc121
                simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                  hpc121, hs121.slot_lidx, hli0, evalCond_ne_sub, ↓reduceIte, hslot121]
              obtain ⟨fs122, hr121, hpc122, hslot122⟩ := h121
              have hs122 : UnivHttpSlots input.length i st fs122.slots := by rwa [hslot122]
              have hsp_eq : (BitVec.ofNat 64 b == 0x20#64) = (b == 32) := bv64_ofNat_beq (by omega) (by decide)
              by_cases hsp : b = 32
              · have hspT : (b == 32) = true := beq_iff_eq.mpr hsp
                have hspTExp : (pkt.getD i 0 == 32) = true := hspT
                have h122 : ∃ fs123, UnivReach .http op input fs122 fs123 ∧ fs123.pc = 0xc24 ∧
                    UnivHttpSlots input.length i st fs123.slots := by
                  apply httpStep_ex hLen4097 122 rfl hpc122
                  simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                    UnivParserInst.byteLen, setUnivSlot, hpc122, hslot122, sb5, evalCond_eq_sub,
                    hsp_eq, hspT, setcc_clear_or_1, evalCond_eq_test, ↓reduceIte, true_and, and_true]
                  exact hs5.set_scratch 0x80 _ (by decide)
                obtain ⟨fs123, hr122, hpc123, hs123⟩ := h122
                have hcnt_bv : BitVec.ofNat 64 st.reqSpCount + 1#64 = BitVec.ofNat 64 (st.reqSpCount + 1) :=
                  bv64_ofNat_add st.reqSpCount 1
                have hrspLe := hwf.reqSp_le
                have hne1_eq : (BitVec.ofNat 64 (st.reqSpCount + 1) == 1#64) = (st.reqSpCount + 1 == 1) :=
                  bv64_ofNat_beq (by omega) (by decide)
                by_cases hcnt1 : st.reqSpCount + 1 = 1
                · have h123 : ∃ fs124, UnivReach .http op input fs123 fs124 ∧ fs124.pc = 0xc43 ∧
                      UnivHttpSlots input.length i { st with reqSpCount := st.reqSpCount + 1 } fs124.slots := by
                    apply httpStep_ex hLen4097 123 rfl hpc123
                    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                      UnivParserInst.byteLen, evalAluOp, setUnivSlot, hpc123, hs123.slot_rsp,
                      hcnt_bv, evalCond_ne_sub, hne1_eq, hcnt1, ↓reduceIte, true_and, and_true]
                    refine ⟨by simp [setUnivSlot, hs123.slot_ctx], by simp [setUnivSlot, hs123.slot_io],
                      by simp [setUnivSlot, hs123.slot_len], by simp [setUnivSlot, hs123.slot_err],
                      by simp [setUnivSlot, hs123.slot_done], by simp [setUnivSlot, hs123.slot_lidx],
                      by simp [setUnivSlot, hs123.slot_ls], by simp [setUnivSlot, hs123.slot_cl],
                      by simp [setUnivSlot, hs123.slot_te], by simp [setUnivSlot, hs123.slot_bo],
                      by simp [setUnivSlot, hs123.slot_elf], by simp [setUnivSlot, hcnt1],
                      by simp [setUnivSlot, hs123.slot_sp1], by simp [setUnivSlot, hs123.slot_sp2],
                      by simp [setUnivSlot, hs123.slot_scol], by simp [setUnivSlot, hs123.slot_coff],
                      by simp [setUnivSlot, hs123.slot_i]⟩
                  obtain ⟨fs124, hr123, hpc124, hs124⟩ := h123
                  have h124 : ∃ fs127, UnivReach .http op input fs124 fs127 ∧ fs127.pc = 0xc69 ∧
                      UnivHttpSlots input.length i { st with reqSpCount := st.reqSpCount + 1, sp1Off := i } fs127.slots := by
                    apply httpStep_ex hLen4097 124 rfl hpc124
                    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                      UnivParserInst.byteLen, setUnivSlot, ↓reduceIte, true_and, and_true]
                    refine ⟨by simp [setUnivSlot, hs124.slot_ctx], by simp [setUnivSlot, hs124.slot_io],
                      by simp [setUnivSlot, hs124.slot_len], by simp [setUnivSlot, hs124.slot_err],
                      by simp [setUnivSlot, hs124.slot_done], by simp [setUnivSlot, hs124.slot_lidx],
                      by simp [setUnivSlot, hs124.slot_ls], by simp [setUnivSlot, hs124.slot_cl],
                      by simp [setUnivSlot, hs124.slot_te], by simp [setUnivSlot, hs124.slot_bo],
                      by simp [setUnivSlot, hs124.slot_elf], by simp [setUnivSlot, hs124.slot_rsp],
                      by simp [setUnivSlot, hs124.slot_i], by simp [setUnivSlot, hs124.slot_sp2],
                      by simp [setUnivSlot, hs124.slot_scol], by simp [setUnivSlot, hs124.slot_coff],
                      by simp [setUnivSlot, hs124.slot_i]⟩
                  obtain ⟨fs127, hr124, hpc127, hs127⟩ := h124
                  obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_c69 hLen4097 hpc127 hs127
                  have hstep_eq : http1StepByte pkt st i = { st with reqSpCount := st.reqSpCount + 1, sp1Off := i } := by
                    unfold http1StepByte
                    have h1ne2 : (st.reqSpCount + 1 == 2) = false := by rw [hcnt1]; rfl
                    simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]; simp only [helf, hcrExp, hlfExp, hli0, beq_self_eq_true, hspTExp, hcnt1, h1ne2, Bool.false_eq_true, ↓reduceIte]; rfl
                  exact ⟨fsEnd, ((((hrPref121.trans hr121).trans hr122).trans hr123).trans hr124).trans hrEnd, by rwa [hstep_eq]⟩
                · have hne1F : (st.reqSpCount + 1 == 1) = false := beq_eq_false_iff_ne.mpr hcnt1
                  have h123 : ∃ fs125, UnivReach .http op input fs123 fs125 ∧ fs125.pc = 0xc53 ∧
                      UnivHttpSlots input.length i { st with reqSpCount := st.reqSpCount + 1 } fs125.slots := by
                    apply httpStep_ex hLen4097 123 rfl hpc123
                    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                      UnivParserInst.byteLen, evalAluOp, setUnivSlot, hs123.slot_rsp,
                      hcnt_bv, evalCond_ne_sub, hne1_eq, hne1F, ↓reduceIte, true_and, and_true]
                    refine ⟨by simp [setUnivSlot, hs123.slot_ctx], by simp [setUnivSlot, hs123.slot_io],
                      by simp [setUnivSlot, hs123.slot_len], by simp [setUnivSlot, hs123.slot_err],
                      by simp [setUnivSlot, hs123.slot_done], by simp [setUnivSlot, hs123.slot_lidx],
                      by simp [setUnivSlot, hs123.slot_ls], by simp [setUnivSlot, hs123.slot_cl],
                      by simp [setUnivSlot, hs123.slot_te], by simp [setUnivSlot, hs123.slot_bo],
                      by simp [setUnivSlot, hs123.slot_elf], by simp [setUnivSlot],
                      by simp [setUnivSlot, hs123.slot_sp1], by simp [setUnivSlot, hs123.slot_sp2],
                      by simp [setUnivSlot, hs123.slot_scol], by simp [setUnivSlot, hs123.slot_coff],
                      by simp [setUnivSlot, hs123.slot_i]⟩
                  obtain ⟨fs125, hr123, hpc125, hs125⟩ := h123
                  have hne2_eq : (BitVec.ofNat 64 (st.reqSpCount + 1) == 2#64) = (st.reqSpCount + 1 == 2) :=
                    bv64_ofNat_beq (by omega) (by decide)
                  by_cases hcnt2 : st.reqSpCount + 1 = 2
                  · have h125 : ∃ fs126, UnivReach .http op input fs125 fs126 ∧ fs126.pc = 0xc5e ∧ fs126.slots = fs125.slots := by
                      apply httpStep_ex hLen4097 125 rfl hpc125
                      simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                        hpc125, hs125.slot_rsp, evalCond_ne_sub, hne2_eq, hcnt2, ↓reduceIte, true_and, and_true]
                    obtain ⟨fs126, hr125, hpc126, hslot126⟩ := h125
                    have hs126 : UnivHttpSlots input.length i { st with reqSpCount := st.reqSpCount + 1 } fs126.slots := by rwa [hslot126]
                    have h126 : ∃ fs127, UnivReach .http op input fs126 fs127 ∧ fs127.pc = 0xc69 ∧
                        UnivHttpSlots input.length i { st with reqSpCount := st.reqSpCount + 1, sp2Off := i } fs127.slots := by
                      apply httpStep_ex hLen4097 126 rfl hpc126
                      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                        UnivParserInst.byteLen, setUnivSlot, hpc126, ↓reduceIte, true_and, and_true]
                      refine ⟨by simp [setUnivSlot, hs126.slot_ctx], by simp [setUnivSlot, hs126.slot_io],
                        by simp [setUnivSlot, hs126.slot_len], by simp [setUnivSlot, hs126.slot_err],
                        by simp [setUnivSlot, hs126.slot_done], by simp [setUnivSlot, hs126.slot_lidx],
                        by simp [setUnivSlot, hs126.slot_ls], by simp [setUnivSlot, hs126.slot_cl],
                        by simp [setUnivSlot, hs126.slot_te], by simp [setUnivSlot, hs126.slot_bo],
                        by simp [setUnivSlot, hs126.slot_elf], by simp [setUnivSlot, hs126.slot_rsp],
                        by simp [setUnivSlot, hs126.slot_sp1], by simp [setUnivSlot, hs126.slot_i],
                        by simp [setUnivSlot, hs126.slot_scol], by simp [setUnivSlot, hs126.slot_coff],
                        by simp [setUnivSlot, hs126.slot_i]⟩
                    obtain ⟨fs127, hr126, hpc127, hs127⟩ := h126
                    obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_c69 hLen4097 hpc127 hs127
                    have hstep_eq : http1StepByte pkt st i = { st with reqSpCount := st.reqSpCount + 1, sp2Off := i } := by
                      unfold http1StepByte
                      simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]; simp only [helf, hcrExp, hlfExp, hli0, beq_self_eq_true, hspTExp, hne1F, hcnt2, Bool.false_eq_true, ↓reduceIte]; rfl
                    exact ⟨fsEnd, (((((hrPref121.trans hr121).trans hr122).trans hr123).trans hr125).trans hr126).trans hrEnd, by rwa [hstep_eq]⟩
                  · have hne2F : (st.reqSpCount + 1 == 2) = false := beq_eq_false_iff_ne.mpr hcnt2
                    have h125 : ∃ fs127, UnivReach .http op input fs125 fs127 ∧ fs127.pc = 0xc69 ∧ fs127.slots = fs125.slots := by
                      apply httpStep_ex hLen4097 125 rfl hpc125
                      simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                        hs125.slot_rsp, evalCond_ne_sub, hne2_eq, hne2F, ↓reduceIte, true_and, and_true]
                    obtain ⟨fs127, hr125, hpc127, hslot127⟩ := h125
                    obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_c69 hLen4097 hpc127 (by rwa [hslot127])
                    have hstep_eq : http1StepByte pkt st i = { st with reqSpCount := st.reqSpCount + 1 } := by
                      unfold http1StepByte
                      simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]; simp only [helf, hcrExp, hlfExp, hli0, beq_self_eq_true, hspTExp, hne1F, hne2F, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨fsEnd, ((((hrPref121.trans hr121).trans hr122).trans hr123).trans hr125).trans hrEnd, by rwa [hstep_eq]⟩
              · have hspF : (b == 32) = false := beq_eq_false_iff_ne.mpr hsp
                have hspFExp : (pkt.getD i 0 == 32) = false := hspF
                have h122 : ∃ fs127, UnivReach .http op input fs122 fs127 ∧ fs127.pc = 0xc69 ∧
                    UnivHttpSlots input.length i st fs127.slots := by
                  apply httpStep_ex hLen4097 122 rfl hpc122
                  simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                    UnivParserInst.byteLen, setUnivSlot, hslot122, sb5, evalCond_eq_sub,
                    hsp_eq, hspF, Bool.false_eq_true, setcc_clear_or_0, evalCond_eq_test, ↓reduceIte, true_and, and_true]
                  exact hs5.set_scratch 0x80 _ (by decide)
                obtain ⟨fs127, hr122, hpc127, hs127⟩ := h122
                obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_c69 hLen4097 hpc127 hs127
                have hstep_eq : http1StepByte pkt st i = st := by
                  unfold http1StepByte
                  simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]; simp only [helf, hcrExp, hlfExp, hli0, beq_self_eq_true, hspFExp, Bool.false_eq_true, ↓reduceIte]
                exact ⟨fsEnd, ((hrPref121.trans hr121).trans hr122).trans hrEnd, by rwa [hstep_eq]⟩
            · -- Header line byte (st.lineIdx ≠ 0) -> #121 jumps to 0xc6e (idx 128)
              have hliNe : (st.lineIdx == 0) = false := beq_eq_false_iff_ne.mpr hli0
              have hli_bv : (BitVec.ofNat 64 st.lineIdx == 0#64) = false := by
                have := hwf.lineIdx_le
                rw [bv64_ofNat_beq (by omega) (by decide), hliNe]
              have h121 : ∃ fs128, UnivReach .http op input fs121 fs128 ∧ fs128.pc = 0xc6e ∧ fs128.slots = fs5.slots := by
                apply httpStep_ex hLen4097 121 rfl hpc121
                simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                  hs121.slot_lidx, evalCond_ne_sub, hli_bv, ↓reduceIte, hslot121]
              obtain ⟨fs128, hr121, hpc128, hslot128⟩ := h121
              have hs128 : UnivHttpSlots input.length i st fs128.slots := by rwa [hslot128]
              have hlsLe := hwf.lineStart_le
              have hi_ls_bv : (BitVec.ofNat 64 i == BitVec.ofNat 64 st.lineStart) = (i == st.lineStart) :=
                bv64_ofNat_beq (by omega) (by omega)
              -- Obs-fold check (idx 128..130 -> idx 131 @ 0xcb8)
              -- Note: even when obs-fold triggers (err := -4), #130 falls through to #131 @ 0xcb8 (which checks seenColon & b == 58)!
              -- Wait: if b == 32 || b == 9, then b != 58, so #131 jumps to 0xd03 without modifying seenColon/colonOff!
              by_cases hobs : (i == st.lineStart && (b == 32 || isTab)) = true
              · have hi_eq_ls : i = st.lineStart := beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ hobs).1
                have hb_sp_tab : (b == 32 || isTab) = true := (Bool.and_eq_true _ _ ▸ hobs).2
                have hb_ne_col : (b == 58) = false := by
                  simp only [Bool.or_eq_true, beq_iff_eq, isTab] at hb_sp_tab
                  rcases hb_sp_tab with h | h <;> simp [h]
                have h128 : ∃ fs129, UnivReach .http op input fs128 fs129 ∧ fs129.pc = 0xc7f ∧ fs129.slots = fs5.slots := by
                  apply httpStep_ex hLen4097 128 rfl hpc128
                  simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                    UnivParserInst.byteLen, hpc128, hs5.slot_i, hs5.slot_ls, hi_eq_ls,
                    evalCond_ne_sub, beq_self_eq_true, ↓reduceIte, hslot128]
                obtain ⟨fs129, hr128, hpc129, hslot129⟩ := h128
                have hsp_bv : (BitVec.ofNat 64 b == 0x20#64) = (b == 32) := bv64_ofNat_beq (by omega) (by decide)
                have h129 : ∃ fs130, UnivReach .http op input fs129 fs130 ∧ fs130.pc = 0xcad ∧
                    fs130.slots 0x50 = BitVec.ofNat 64 b ∧ UnivHttpSlots input.length i st fs130.slots := by
                  apply httpStep_ex hLen4097 129 rfl hpc129
                  simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                    UnivParserInst.byteLen, evalAluOp, setUnivSlot, hpc129, hslot129, sb5, stab5,
                    evalCond_eq_sub, hsp_bv, setcc_clear_or, bv64_ite_or, hb_sp_tab,
                    evalCond_eq_test, ↓reduceIte, true_and, and_true]
                  exact (hs5.set_scratch 0x80 _ (by decide)).set_scratch 0x38 _ (by decide)
                obtain ⟨fs130, hr129, hpc130, sb130, hs130⟩ := h129
                have h130 : ∃ fs131, UnivReach .http op input fs130 fs131 ∧ fs131.pc = 0xcb8 ∧
                    fs131.slots 0x50 = BitVec.ofNat 64 b ∧
                    UnivHttpSlots input.length i { st with err := -4 } fs131.slots := by
                  apply httpStep_ex hLen4097 130 rfl hpc130
                  simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                    UnivParserInst.byteLen, setUnivSlot, hpc130, sb130, ↓reduceIte, true_and, and_true]
                  exact hs130.set_err (-4)
                obtain ⟨fs131, hr130, hpc131, sb131, hs131⟩ := h130
                have hcol_bv : (BitVec.ofNat 64 b == 0x3a#64) = false := by
                  rw [bv64_ofNat_beq (by omega) (by decide), hb_ne_col]
                have h131 : ∃ fs133, UnivReach .http op input fs131 fs133 ∧ fs133.pc = 0xd03 ∧
                    UnivHttpSlots input.length i { st with err := -4 } fs133.slots := by
                  apply httpStep_ex hLen4097 131 rfl hpc131
                  by_cases hsc : st.seenColon = true
                  · have hsc131 : fs131.slots 0x68 = 1#64 := by have := hs131.slot_scol; dsimp only at this; rw [this, hsc]; rfl
                    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                      UnivParserInst.byteLen, evalAluOp, setUnivSlot, hsc131, sb131,
                      evalCond_eq_sub, hcol_bv, setcc_clear_or_0, setcc_clear_or_1, evalCond_eq_test,
                      Bool.false_eq_true, ↓reduceIte, true_and, and_true]
                    exact ((hs131.set_scratch 0x38 _ (by decide)).set_scratch 0x78 _ (by decide)).set_scratch 0x50 _ (by decide)
                  · have hscF : st.seenColon = false := Bool.eq_false_iff.mpr hsc
                    have hsc131 : fs131.slots 0x68 = 0#64 := by have := hs131.slot_scol; dsimp only at this; rw [this, hscF]; rfl
                    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                      UnivParserInst.byteLen, evalAluOp, setUnivSlot, hsc131, sb131,
                      evalCond_eq_sub, hcol_bv, setcc_clear_or_0, setcc_clear_or_1, evalCond_eq_test,
                      Bool.false_eq_true, ↓reduceIte, true_and, and_true]
                    exact ((hs131.set_scratch 0x38 _ (by decide)).set_scratch 0x78 _ (by decide)).set_scratch 0x50 _ (by decide)
                obtain ⟨fs133, hr131, hpc133, hs133⟩ := h131
                obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_d03 hLen4097 hpc133 hs133
                have hstep_eq : http1StepByte pkt st i = { st with err := -4 } := by
                  unfold http1StepByte; dsimp only [b, isTab] at hobs
                  simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]; simp only [helf, hcrExp, hlfExp, hliNe, hobs, Bool.false_eq_true, ↓reduceIte]
                exact ⟨fsEnd, (((((hrPref121.trans hr121).trans hr128).trans hr129).trans hr130).trans hr131).trans hrEnd, by rwa [hstep_eq]⟩
              · -- Not obs-fold -> reaches 0xcb8 with unchanged live slots & sb = b
                have hobsF : (i == st.lineStart && (b == 32 || isTab)) = false := Bool.eq_false_iff.mpr hobs
                have hto_131 : ∃ fs131, UnivReach .http op input fs128 fs131 ∧ fs131.pc = 0xcb8 ∧
                    fs131.slots 0x50 = BitVec.ofNat 64 b ∧ UnivHttpSlots input.length i st fs131.slots := by
                  by_cases hi_ls : i = st.lineStart
                  · have hne_sp_tab : (b == 32 || isTab) = false := by
                      have := hobsF; rw [beq_iff_eq.mpr hi_ls] at this; simpa using this
                    have h128 : ∃ fs129, UnivReach .http op input fs128 fs129 ∧ fs129.pc = 0xc7f ∧ fs129.slots = fs5.slots := by
                      apply httpStep_ex hLen4097 128 rfl hpc128
                      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                        UnivParserInst.byteLen, hpc128, hs5.slot_i, hs5.slot_ls, hi_ls,
                        evalCond_ne_sub, beq_self_eq_true, ↓reduceIte, hslot128]
                    obtain ⟨fs129, hr128, hpc129, hslot129⟩ := h128
                    have hsp_bv : (BitVec.ofNat 64 b == 0x20#64) = (b == 32) := bv64_ofNat_beq (by omega) (by decide)
                    have h129 : ∃ fs131, UnivReach .http op input fs129 fs131 ∧ fs131.pc = 0xcb8 ∧
                        fs131.slots 0x50 = BitVec.ofNat 64 b ∧ UnivHttpSlots input.length i st fs131.slots := by
                      apply httpStep_ex hLen4097 129 rfl hpc129
                      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                        UnivParserInst.byteLen, evalAluOp, setUnivSlot, hslot129, sb5, stab5,
                        evalCond_eq_sub, hsp_bv, setcc_clear_or, bv64_ite_or, hne_sp_tab,
                        Bool.false_eq_true, evalCond_eq_test, ↓reduceIte, true_and, and_true]
                      exact (hs5.set_scratch 0x80 _ (by decide)).set_scratch 0x38 _ (by decide)
                    obtain ⟨fs131, hr129, hres⟩ := h129
                    exact ⟨fs131, hr128.trans hr129, hres⟩
                  · have hne_ls : (i == st.lineStart) = false := beq_eq_false_iff_ne.mpr hi_ls
                    apply httpStep_ex hLen4097 128 rfl hpc128
                    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                      UnivParserInst.byteLen, hs5.slot_i, hs5.slot_ls, evalCond_ne_sub,
                      hi_ls_bv, hne_ls, ↓reduceIte, hslot128, sb5, true_and, and_true]
                    exact hs5
                obtain ⟨fs131, hr131a, hpc131, sb131, hs131⟩ := hto_131
                have hcol_bv : (BitVec.ofNat 64 b == 0x3a#64) = (b == 58) := bv64_ofNat_beq (by omega) (by decide)
                by_cases hcolon : (!st.seenColon && (b == 58)) = true
                · have hscF : st.seenColon = false := by
                    have := (Bool.and_eq_true _ _ ▸ hcolon).1; cases h : st.seenColon <;> simp_all
                  have hb58 : (b == 58) = true := (Bool.and_eq_true _ _ ▸ hcolon).2
                  have h131 : ∃ fs132, UnivReach .http op input fs131 fs132 ∧ fs132.pc = 0xcf2 ∧
                      UnivHttpSlots input.length i st fs132.slots := by
                    apply httpStep_ex hLen4097 131 rfl hpc131
                    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                      UnivParserInst.byteLen, evalAluOp, setUnivSlot, hpc131, hs131.slot_scol, hscF,
                      sb131, evalCond_eq_sub, hcol_bv, hb58, setcc_clear_or_1, evalCond_eq_test, ↓reduceIte, true_and, and_true]
                    exact ((hs131.set_scratch 0x38 _ (by decide)).set_scratch 0x78 _ (by decide)).set_scratch 0x50 _ (by decide)
                  obtain ⟨fs132, hr131b, hpc132, hs132⟩ := h131
                  have h132 : ∃ fs133, UnivReach .http op input fs132 fs133 ∧ fs133.pc = 0xd03 ∧
                      UnivHttpSlots input.length i { st with seenColon := true, colonOff := i } fs133.slots := by
                    apply httpStep_ex hLen4097 132 rfl hpc132
                    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                      UnivParserInst.byteLen, setUnivSlot, hpc132, ↓reduceIte, true_and, and_true]
                    refine ⟨by simp [setUnivSlot, hs132.slot_ctx], by simp [setUnivSlot, hs132.slot_io],
                      by simp [setUnivSlot, hs132.slot_len], by simp [setUnivSlot, hs132.slot_err],
                      by simp [setUnivSlot, hs132.slot_done], by simp [setUnivSlot, hs132.slot_lidx],
                      by simp [setUnivSlot, hs132.slot_ls], by simp [setUnivSlot, hs132.slot_cl],
                      by simp [setUnivSlot, hs132.slot_te], by simp [setUnivSlot, hs132.slot_bo],
                      by simp [setUnivSlot, hs132.slot_elf], by simp [setUnivSlot, hs132.slot_rsp],
                      by simp [setUnivSlot, hs132.slot_sp1], by simp [setUnivSlot, hs132.slot_sp2],
                      by simp [setUnivSlot], by simp [setUnivSlot, hs132.slot_i],
                      by simp [setUnivSlot, hs132.slot_i]⟩
                  obtain ⟨fs133, hr132, hpc133, hs133⟩ := h132
                  obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_d03 hLen4097 hpc133 hs133
                  have hstep_eq : http1StepByte pkt st i = { st with seenColon := true, colonOff := i } := by
                    unfold http1StepByte; dsimp only [b, isTab] at hobsF hcolon
                    simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]; simp only [helf, hcrExp, hlfExp, hliNe, hobsF, hcolon, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨fsEnd, ((((hrPref121.trans hr121).trans hr131a).trans hr131b).trans hr132).trans hrEnd, by rwa [hstep_eq]⟩
                · have hcolonF : (!st.seenColon && (b == 58)) = false := Bool.eq_false_iff.mpr hcolon
                  have h131 : ∃ fs133, UnivReach .http op input fs131 fs133 ∧ fs133.pc = 0xd03 ∧
                      UnivHttpSlots input.length i st fs133.slots := by
                    apply httpStep_ex hLen4097 131 rfl hpc131
                    cases hsc : st.seenColon <;> cases hb58 : (b == 58)
                    · simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                        UnivParserInst.byteLen, evalAluOp, setUnivSlot, hs131.slot_scol, hsc,
                        sb131, evalCond_eq_sub, hcol_bv, hb58, setcc_clear_or_0, setcc_clear_or_1,
                        evalCond_eq_test, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
                      exact ((hs131.set_scratch 0x38 _ (by decide)).set_scratch 0x78 _ (by decide)).set_scratch 0x50 _ (by decide)
                    · simp [hsc, hb58] at hcolonF
                    · simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                        UnivParserInst.byteLen, evalAluOp, setUnivSlot, hs131.slot_scol, hsc,
                        sb131, evalCond_eq_sub, hcol_bv, hb58, setcc_clear_or_0, setcc_clear_or_1,
                        evalCond_eq_test, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
                      exact ((hs131.set_scratch 0x38 _ (by decide)).set_scratch 0x78 _ (by decide)).set_scratch 0x50 _ (by decide)
                    · simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                        UnivParserInst.byteLen, evalAluOp, setUnivSlot, hs131.slot_scol, hsc,
                        sb131, evalCond_eq_sub, hcol_bv, hb58, setcc_clear_or_0, setcc_clear_or_1,
                        evalCond_eq_test, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
                      exact ((hs131.set_scratch 0x38 _ (by decide)).set_scratch 0x78 _ (by decide)).set_scratch 0x50 _ (by decide)
                  obtain ⟨fs133, hr131b, hpc133, hs133⟩ := h131
                  obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_d03 hLen4097 hpc133 hs133
                  have hstep_eq : http1StepByte pkt st i = st := by
                    unfold http1StepByte; dsimp only [b, isTab] at hobsF hcolonF
                    simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]; simp only [helf, hcrExp, hlfExp, hliNe, hobsF, hcolonF, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨fsEnd, (((hrPref121.trans hr121).trans hr131a).trans hr131b).trans hrEnd, by rwa [hstep_eq]⟩
          · have hlfExp : (pkt.getD i 0 == 10) = true := hlf -- isLf = true (bare LF!) -> idx 120 @ 0xbed sets err := -2, jumps to 0xd03
            have h119 : ∃ fs120, UnivReach .http op input fs119 fs120 ∧ fs120.pc = 0xbed ∧ fs120.slots = fs5.slots := by
              apply httpStep_ex hLen4097 119 rfl hpc119
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                UnivParserInst.byteLen, hpc119, hslot119, slf5, hlf, evalCond_eq_test, ↓reduceIte, true_and, and_true]
            obtain ⟨fs120, hr119, hpc120, hslot120⟩ := h119
            have hs120 : UnivHttpSlots input.length i st fs120.slots := by rwa [hslot120]
            have h120 : ∃ fs133, UnivReach .http op input fs120 fs133 ∧ fs133.pc = 0xd03 ∧
                UnivHttpSlots input.length i { st with err := -2 } fs133.slots := by
              apply httpStep_ex hLen4097 120 rfl hpc120
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                UnivParserInst.byteLen, setUnivSlot, ↓reduceIte, true_and, and_true]
              exact hs120.set_err (-2)
            obtain ⟨fs133, hr120, hpc133, hs133⟩ := h120
            obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_d03 hLen4097 hpc133 hs133
            have hstep_eq : http1StepByte pkt st i = { st with err := -2 } := by
              unfold http1StepByte
              simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]; simp only [helf, hcrExp, hlfExp, Bool.false_eq_true, ↓reduceIte]
            exact ⟨fsEnd, (((hrPref7.trans hr117).trans hr119).trans hr120).trans hrEnd, by rwa [hstep_eq]⟩
        · have hcrExp : (pkt.getD i 0 == 13) = true := hcr -- isCr = true -> idx 118 @ 0xbcf sets expectLf := 1, jumps to 0xd03
          have h117 : ∃ fs118, UnivReach .http op input fs7 fs118 ∧ fs118.pc = 0xbcf ∧ fs118.slots = fs5.slots := by
            apply httpStep_ex hLen4097 117 rfl hpc7
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, hpc7, hslot7, scr5, hcr, evalCond_eq_test, ↓reduceIte, true_and, and_true]
          obtain ⟨fs118, hr117, hpc118, hslot118⟩ := h117
          have hs118 : UnivHttpSlots input.length i st fs118.slots := by rwa [hslot118]
          have h118 : ∃ fs133, UnivReach .http op input fs118 fs133 ∧ fs133.pc = 0xd03 ∧
              UnivHttpSlots input.length i { st with expectLf := true } fs133.slots := by
            apply httpStep_ex hLen4097 118 rfl hpc118
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, setUnivSlot, ↓reduceIte, true_and, and_true]
            refine ⟨by simp [setUnivSlot, hs118.slot_ctx], by simp [setUnivSlot, hs118.slot_io],
              by simp [setUnivSlot, hs118.slot_len], by simp [setUnivSlot, hs118.slot_err],
              by simp [setUnivSlot, hs118.slot_done], by simp [setUnivSlot, hs118.slot_lidx],
              by simp [setUnivSlot, hs118.slot_ls], by simp [setUnivSlot, hs118.slot_cl],
              by simp [setUnivSlot, hs118.slot_te], by simp [setUnivSlot, hs118.slot_bo],
              by simp [setUnivSlot], by simp [setUnivSlot, hs118.slot_rsp],
              by simp [setUnivSlot, hs118.slot_sp1], by simp [setUnivSlot, hs118.slot_sp2],
              by simp [setUnivSlot, hs118.slot_scol], by simp [setUnivSlot, hs118.slot_coff],
              by simp [setUnivSlot, hs118.slot_i]⟩
          obtain ⟨fs133, hr118, hpc133, hs133⟩ := h118
          obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_d03 hLen4097 hpc133 hs133
          have hstep_eq : http1StepByte pkt st i = { st with expectLf := true } := by
            unfold http1StepByte
            simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]; simp only [helf, hcrExp, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fsEnd, ((hrPref7.trans hr117).trans hr118).trans hrEnd, by rwa [hstep_eq]⟩
      · -- expectLf = true -> #7 falls through to #8 @ 0x23c
        have h7 : ∃ fs8, UnivReach .http op input fs5 fs8 ∧ fs8.pc = 0x23c ∧ fs8.slots = fs5.slots := by
          apply httpStep_ex hLen4097 7 rfl hpc5
          simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
            hpc5, hs5.slot_elf, helf, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
        obtain ⟨fs8, hr7, hpc8, hslot8⟩ := h7
        have hs8 : UnivHttpSlots input.length i st fs8.slots := by rwa [hslot8]
        have hrPref8 : UnivReach .http op input fs fs8 := hrPref5.trans hr7
        cases hlf : isLf
        · have hlfExp : (pkt.getD i 0 == 10) = false := hlf -- Not LF after CR (bare CR!) -> #8 jumps to #115 @ 0xbaf, sets err := -2, -> 0xbba -> 0xd03
          have h8 : ∃ fs115, UnivReach .http op input fs8 fs115 ∧ fs115.pc = 0xbaf ∧ fs115.slots = fs5.slots := by
            apply httpStep_ex hLen4097 8 rfl hpc8
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, hslot8, slf5, hlf, evalCond_eq_test, ↓reduceIte, true_and, and_true]
          obtain ⟨fs115, hr8, hpc115, hslot115⟩ := h8
          have hs115 : UnivHttpSlots input.length i st fs115.slots := by rwa [hslot115]
          have h115 : ∃ fs116, UnivReach .http op input fs115 fs116 ∧ fs116.pc = 0xbba ∧
              UnivHttpSlots input.length i { st with err := -2 } fs116.slots := by
            apply httpStep_ex hLen4097 115 rfl hpc115
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, setUnivSlot, hpc115, ↓reduceIte, true_and, and_true]
            exact hs115.set_err (-2)
          obtain ⟨fs116, hr115, hpc116, hs116⟩ := h115
          obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_bba hLen4097 hpc116 hs116
          have hstep_eq : http1StepByte pkt st i = { st with err := -2 } := by
            unfold http1StepByte
            simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]; simp only [helf, hlfExp, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fsEnd, ((hrPref8.trans hr8).trans hr115).trans hrEnd, by rwa [hstep_eq]⟩
        · have hlfExp : (pkt.getD i 0 == 10) = true := hlf -- CRLF completed! #8 falls through to #9 @ 0x249
          have h8 : ∃ fs9, UnivReach .http op input fs8 fs9 ∧ fs9.pc = 0x249 ∧ fs9.slots = fs5.slots := by
            apply httpStep_ex hLen4097 8 rfl hpc8
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, hpc8, hslot8, slf5, hlf, evalCond_eq_test, ↓reduceIte, true_and, and_true]
          obtain ⟨fs9, hr8, hpc9, hslot9⟩ := h8
          have hs9 : UnivHttpSlots input.length i st fs9.slots := by rwa [hslot9]
          have hrPref9 : UnivReach .http op input fs fs9 := hrPref8.trans hr8
          have helfGe : st.lineStart + 1 ≤ i := hwf.expectLf_ge helf
          let crOff := i - 1
          let contentLen := crOff - st.lineStart
          let stBase : Http1State := { st with expectLf := false }
          have hcr_bv : BitVec.ofNat 64 i - 1#64 = BitVec.ofNat 64 crOff :=
            bv64_ofNat_sub (by omega) (by omega)
          have hcl_bv : BitVec.ofNat 64 crOff - BitVec.ofNat 64 st.lineStart = BitVec.ofNat 64 contentLen :=
            bv64_ofNat_sub (by omega) (by omega)
          by_cases hli0 : st.lineIdx = 0
          · -- Request line completion: #9 falls through to #10 @ 0x281
            have hls0 : st.lineStart = 0 := hwf.reqLine_ls hli0
            have h9 : ∃ fs10, UnivReach .http op input fs9 fs10 ∧ fs10.pc = 0x281 ∧
                fs10.slots 0xb0 = BitVec.ofNat 64 crOff ∧
                UnivHttpSlots input.length i stBase fs10.slots := by
              apply httpStep_ex hLen4097 9 rfl hpc9
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                UnivParserInst.byteLen, evalAluOp, setUnivSlot, hpc9, hs9.slot_i, hs9.slot_ls,
                hs9.slot_lidx, hli0, hcr_bv, hcl_bv, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
              dsimp only [stBase]; refine ⟨by simp [setUnivSlot, hs9.slot_ctx], by simp [setUnivSlot, hs9.slot_io],
                by simp [setUnivSlot, hs9.slot_len], by simp [setUnivSlot, hs9.slot_err],
                by simp [setUnivSlot, hs9.slot_done], by simp [setUnivSlot, hs9.slot_lidx],
                by simp [setUnivSlot, hs9.slot_ls], by simp [setUnivSlot, hs9.slot_cl],
                by simp [setUnivSlot, hs9.slot_te], by simp [setUnivSlot, hs9.slot_bo],
                by simp [setUnivSlot], by simp [setUnivSlot, hs9.slot_rsp],
                by simp [setUnivSlot, hs9.slot_sp1], by simp [setUnivSlot, hs9.slot_sp2],
                by simp [setUnivSlot, hs9.slot_scol], by simp [setUnivSlot, hs9.slot_coff],
                by simp [setUnivSlot, hs9.slot_i]⟩
            obtain ⟨fs10, hr9, hpc10, sb0_10, hs10⟩ := h9
            have hrspLe := hwf.reqSp_le
            have hrsp_bv : (BitVec.ofNat 64 st.reqSpCount == 2#64) = (st.reqSpCount == 2) :=
              bv64_ofNat_beq (by omega) (by decide)
            by_cases hrsp2 : st.reqSpCount = 2
            · -- Exactly 2 spaces in request line -> #10 falls through to #11 @ 0x28c
              have h10 : ∃ fs11, UnivReach .http op input fs10 fs11 ∧ fs11.pc = 0x28c ∧ fs11.slots = fs10.slots := by
                apply httpStep_ex hLen4097 10 rfl hpc10
                simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                  hpc10, hs10.slot_rsp, stBase, evalCond_ne_sub, hrsp_bv, hrsp2, ↓reduceIte, true_and, and_true]
              obtain ⟨fs11, hr10, hpc11, hslot11⟩ := h10
              have hs11 : UnivHttpSlots input.length i stBase fs11.slots := by rwa [hslot11]
              have hsp2 := hwf.sp2_lt (by omega)
              have hsp2_cr : st.sp2Off + 1 ≤ crOff := by have := hsp2.2.2 helf; omega
              let methodLen := st.sp1Off - st.lineStart
              let targetStart := st.sp1Off + 1
              let targetLen := st.sp2Off - targetStart
              let verStart := st.sp2Off + 1
              let verLen := crOff - verStart
              have hml_bv : BitVec.ofNat 64 st.sp1Off - BitVec.ofNat 64 st.lineStart = BitVec.ofNat 64 methodLen :=
                bv64_ofNat_sub (by omega) (by omega)
              have hts_bv : BitVec.ofNat 64 st.sp1Off + 1#64 = BitVec.ofNat 64 targetStart :=
                bv64_ofNat_add st.sp1Off 1
              have htl_bv : BitVec.ofNat 64 st.sp2Off - BitVec.ofNat 64 targetStart = BitVec.ofNat 64 targetLen :=
                bv64_ofNat_sub (by omega) (by omega)
              have hvs_bv : BitVec.ofNat 64 st.sp2Off + 1#64 = BitVec.ofNat 64 verStart :=
                bv64_ofNat_add st.sp2Off 1
              have hvl_bv : BitVec.ofNat 64 crOff - BitVec.ofNat 64 verStart = BitVec.ofNat 64 verLen :=
                bv64_ofNat_sub (by omega) (by omega)
              have hc1 : evalCond .ule (flagsOfSub 1#64 (BitVec.ofNat 64 methodLen)) = decide (1 ≤ methodLen) := by
                rw [evalCond_ule_sub, bv64_ofNat_ule (by decide) (by omega)]
              have hc2 : evalCond .ule (flagsOfSub 1#64 (BitVec.ofNat 64 targetLen)) = decide (1 ≤ targetLen) := by
                rw [evalCond_ule_sub, bv64_ofNat_ule (by decide) (by omega)]
              have hc3 : evalCond .ule (flagsOfSub (BitVec.ofNat 64 targetLen) 0x400#64) = decide (targetLen ≤ 1024) := by
                rw [evalCond_ule_sub, bv64_ofNat_ule (by omega) (by decide)]
              have hc4 : (BitVec.ofNat 64 verLen == 8#64) = (verLen == 8) :=
                bv64_ofNat_beq (by omega) (by decide)
              let lenOk := (decide (1 ≤ methodLen) && decide (1 ≤ targetLen) && decide (targetLen ≤ 1024) && (verLen == 8))
              have h11 : ∃ fs12, UnivReach .http op input fs11 fs12 ∧
                  fs12.pc = (if lenOk then 0x3a6 else 0x6b6) ∧
                  fs12.slots 0x38 = BitVec.ofNat 64 verStart ∧
                  UnivHttpSlots input.length i stBase fs12.slots := by
                apply httpStep_ex hLen4097 11 rfl hpc11
                simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                  UnivParserInst.byteLen, evalAluOp, setUnivSlot, hpc11, hslot11, sb0_10,
                  hs10.slot_sp1, hs10.slot_ls, hs10.slot_sp2, stBase, hml_bv, hts_bv, htl_bv, hvs_bv, hvl_bv,
                  hc1, hc2, hc3, evalCond_eq_sub, hc4, setcc_clear_or, bv64_ite_and, evalCond_eq_test, bv64_ite_bool_beq0, ↓reduceIte, true_and, and_true]
                refine ⟨?_, (((((((((((hs10.set_scratch 0xe0 _ (by decide)).set_scratch 0x38 _ (by decide)).set_scratch 0xb8 _ (by decide)).set_scratch 0x38 _ (by decide)).set_scratch 0xe8 _ (by decide)).set_scratch 0xb0 _ (by decide)).set_scratch 0xe0 _ (by decide)).set_scratch 0xf0 _ (by decide)).set_scratch 0xb8 _ (by decide)).set_scratch 0xe8 _ (by decide)).set_scratch 0xb0 _ (by decide)).set_scratch 0xe0 _ (by decide)⟩
                have hsw : ∀ (c : Bool), (if (!c) = true then 0x6b6 else 0x3a6) = (if c = true then 0x3a6 else 0x6b6) := by
                  intro c; cases c <;> rfl
                exact hsw _
              obtain ⟨fs12, hr11, hpc12, s38_12, hs12⟩ := h11
              by_cases hlenOk : lenOk = true
              · simp only [hlenOk, ↓reduceIte, true_and, and_true] at hpc12
                have hvl8 : verLen = 8 := beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ hlenOk).2
                have hvRange : verStart + 8 ≤ input.length := by omega
                obtain ⟨fsV, hrV, hpcV, hsV⟩ := http_ver_match_run hLenHi hvRange hpc12 s38_12 hs12
                by_cases hvm : matchBytesExact pkt verStart http1VerBytes = true
                · dsimp only [pkt] at hvm; simp only [hvm, ↓reduceIte] at hpcV
                  obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_6b1 hLen4097 hpcV hsV
                  have hstep_eq : http1StepByte pkt st i =
                      { stBase with lineIdx := st.lineIdx + 1, lineStart := i + 1, seenColon := false, colonOff := 0 } := by
                    unfold http1StepByte
                    have hcond : (decide (1 ≤ methodLen) && decide (1 ≤ targetLen) && decide (targetLen ≤ 1024) &&
                        (verLen == 8) && matchBytesExact pkt verStart http1VerBytes) = true := by
                      rw [show (decide (1 ≤ methodLen) && decide (1 ≤ targetLen) && decide (targetLen ≤ 1024) && (verLen == 8)) = lenOk from rfl, hlenOk, hvm]; rfl
                    dsimp only [methodLen, targetStart, targetLen, verStart, verLen, crOff] at hcond
                    simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]
                    simp only [helf, hlfExp, hli0, hrsp2, beq_self_eq_true, hcond, Bool.false_eq_true, ↓reduceIte, stBase]
                  exact ⟨fsEnd, ((((hrPref9.trans hr9).trans hr10).trans hr11).trans hrV).trans hrEnd, by rwa [hstep_eq]⟩
                · have hvmF : matchBytesExact pkt verStart http1VerBytes = false := Bool.eq_false_iff.mpr hvm
                  dsimp only [pkt] at hvmF; simp only [hvmF, Bool.false_eq_true, ↓reduceIte] at hpcV
                  have h16 : ∃ fs17, UnivReach .http op input fsV fs17 ∧ fs17.pc = 0x6b1 ∧
                      UnivHttpSlots input.length i { stBase with err := -5 } fs17.slots := by
                    apply httpStep_ex hLen4097 16 rfl hpcV
                    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                      UnivParserInst.byteLen, setUnivSlot, hpcV, ↓reduceIte, true_and, and_true]
                    exact hsV.set_err (-5)
                  obtain ⟨fs17, hr16, hpc17, hs17⟩ := h16
                  obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_6b1 hLen4097 hpc17 hs17
                  have hstep_eq : http1StepByte pkt st i =
                      { stBase with err := -5, lineIdx := st.lineIdx + 1, lineStart := i + 1, seenColon := false, colonOff := 0 } := by
                    unfold http1StepByte
                    have hcond : (decide (1 ≤ methodLen) && decide (1 ≤ targetLen) && decide (targetLen ≤ 1024) &&
                        (verLen == 8) && matchBytesExact pkt verStart http1VerBytes) = false := by
                      rw [hvmF, Bool.and_false]
                    dsimp only [methodLen, targetStart, targetLen, verStart, verLen, crOff] at hcond
                    simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]
                    simp only [helf, hlfExp, hli0, hrsp2, beq_self_eq_true, hcond, Bool.false_eq_true, ↓reduceIte, stBase]
                  exact ⟨fsEnd, (((((hrPref9.trans hr9).trans hr10).trans hr11).trans hrV).trans hr16).trans hrEnd, by rwa [hstep_eq]⟩
              · have hlenOkF : lenOk = false := Bool.eq_false_iff.mpr hlenOk
                simp only [hlenOkF, Bool.false_eq_true, ↓reduceIte, true_and, and_true] at hpc12
                have h18 : ∃ fs19, UnivReach .http op input fs12 fs19 ∧ fs19.pc = 0x6c1 ∧
                    UnivHttpSlots input.length i { stBase with err := -5 } fs19.slots := by
                  apply httpStep_ex hLen4097 18 rfl hpc12
                  simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                    UnivParserInst.byteLen, setUnivSlot, hpc12, ↓reduceIte, true_and, and_true]
                  exact hs12.set_err (-5)
                obtain ⟨fs19, hr18, hpc19, hs19⟩ := h18
                obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_6c1 hLen4097 hpc19 hs19
                have hstep_eq : http1StepByte pkt st i =
                    { stBase with err := -5, lineIdx := st.lineIdx + 1, lineStart := i + 1, seenColon := false, colonOff := 0 } := by
                  unfold http1StepByte
                  have hcond : (decide (1 ≤ methodLen) && decide (1 ≤ targetLen) && decide (targetLen ≤ 1024) &&
                      (verLen == 8) && matchBytesExact pkt verStart http1VerBytes) = false := by
                    rw [show (decide (1 ≤ methodLen) && decide (1 ≤ targetLen) && decide (targetLen ≤ 1024) && (verLen == 8)) = lenOk from rfl, hlenOkF, Bool.false_and]
                  dsimp only [methodLen, targetStart, targetLen, verStart, verLen, crOff] at hcond
                  simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]
                  simp only [helf, hlfExp, hli0, hrsp2, beq_self_eq_true, hcond, Bool.false_eq_true, ↓reduceIte, stBase]
                exact ⟨fsEnd, ((((hrPref9.trans hr9).trans hr10).trans hr11).trans hr18).trans hrEnd, by rwa [hstep_eq]⟩
            · -- reqSpCount ≠ 2 -> #10 jumps to #20 @ 0x6c6, sets err := -5, -> 0x6d1 -> 0xb76
              have hrspNe : (st.reqSpCount == 2) = false := beq_eq_false_iff_ne.mpr hrsp2
              have h10 : ∃ fs20, UnivReach .http op input fs10 fs20 ∧ fs20.pc = 0x6c6 ∧ fs20.slots = fs10.slots := by
                apply httpStep_ex hLen4097 10 rfl hpc10
                simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                  hs10.slot_rsp, stBase, evalCond_ne_sub, hrsp_bv, hrspNe, ↓reduceIte, true_and, and_true]
              obtain ⟨fs20, hr10, hpc20, hslot20⟩ := h10
              have hs20 : UnivHttpSlots input.length i stBase fs20.slots := by rwa [hslot20]
              have h20 : ∃ fs21, UnivReach .http op input fs20 fs21 ∧ fs21.pc = 0x6d1 ∧
                  UnivHttpSlots input.length i { stBase with err := -5 } fs21.slots := by
                apply httpStep_ex hLen4097 20 rfl hpc20
                simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                  UnivParserInst.byteLen, setUnivSlot, hpc20, ↓reduceIte, true_and, and_true]
                exact hs20.set_err (-5)
              obtain ⟨fs21, hr20, hpc21, hs21⟩ := h20
              obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_6d1 hLen4097 hpc21 hs21
              have hstep_eq : http1StepByte pkt st i =
                  { stBase with err := -5, lineIdx := st.lineIdx + 1, lineStart := i + 1, seenColon := false, colonOff := 0 } := by
                unfold http1StepByte
                simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]; simp only [helf, hlfExp, hli0, beq_self_eq_true, hrspNe, Bool.false_eq_true, ↓reduceIte]; rfl
              exact ⟨fsEnd, (((hrPref9.trans hr9).trans hr10).trans hr20).trans hrEnd, by rwa [hstep_eq]⟩
          · -- Header or blank line completion (st.lineIdx ≠ 0): #9 jumps to #22 @ 0x6d6
            have hliNe : (st.lineIdx == 0) = false := beq_eq_false_iff_ne.mpr hli0
            have hli_bv : (BitVec.ofNat 64 st.lineIdx == 0#64) = false := by
              have := hwf.lineIdx_le; rw [bv64_ofNat_beq (by omega) (by decide), hliNe]
            have h9 : ∃ fs22, UnivReach .http op input fs9 fs22 ∧ fs22.pc = 0x6d6 ∧
                fs22.slots 0xd8 = BitVec.ofNat 64 contentLen ∧
                UnivHttpSlots input.length i stBase fs22.slots := by
              apply httpStep_ex hLen4097 9 rfl hpc9
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                UnivParserInst.byteLen, evalAluOp, setUnivSlot, hs9.slot_i, hs9.slot_ls,
                hs9.slot_lidx, hcr_bv, hcl_bv, evalCond_ne_sub, hli_bv, ↓reduceIte, true_and, and_true]
              dsimp only [stBase]; refine ⟨by simp [setUnivSlot, hs9.slot_ctx], by simp [setUnivSlot, hs9.slot_io],
                by simp [setUnivSlot, hs9.slot_len], by simp [setUnivSlot, hs9.slot_err],
                by simp [setUnivSlot, hs9.slot_done], by simp [setUnivSlot, hs9.slot_lidx],
                by simp [setUnivSlot, hs9.slot_ls], by simp [setUnivSlot, hs9.slot_cl],
                by simp [setUnivSlot, hs9.slot_te], by simp [setUnivSlot, hs9.slot_bo],
                by simp [setUnivSlot], by simp [setUnivSlot, hs9.slot_rsp],
                by simp [setUnivSlot, hs9.slot_sp1], by simp [setUnivSlot, hs9.slot_sp2],
                by simp [setUnivSlot, hs9.slot_scol], by simp [setUnivSlot, hs9.slot_coff],
                by simp [setUnivSlot, hs9.slot_i]⟩
            obtain ⟨fs22, hr9, hpc22, sd8_22, hs22⟩ := h9
            by_cases hcl0 : contentLen = 0
            · -- Blank line -> end of headers! #22 -> #23 @ 0x6e4 -> 0xb76
              have h22 : ∃ fs23, UnivReach .http op input fs22 fs23 ∧ fs23.pc = 0x6e4 ∧ fs23.slots = fs22.slots := by
                apply httpStep_ex hLen4097 22 rfl hpc22
                simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                  hpc22, sd8_22, hcl0, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
              obtain ⟨fs23, hr22, hpc23, hslot23⟩ := h22
              have hs23 : UnivHttpSlots input.length i stBase fs23.slots := by rwa [hslot23]
              have h23 : ∃ fs114, UnivReach .http op input fs23 fs114 ∧ fs114.pc = 0xb76 ∧
                  UnivHttpSlots input.length i { stBase with done := true, bodyOff := i + 1 } fs114.slots := by
                apply httpStep_ex hLen4097 23 rfl hpc23
                simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                  UnivParserInst.byteLen, evalAluOp, setUnivSlot, ↓reduceIte, true_and, and_true]
                refine ⟨by simp [setUnivSlot, hs23.slot_ctx], by simp [setUnivSlot, hs23.slot_io],
                  by simp [setUnivSlot, hs23.slot_len], by simp [setUnivSlot, hs23.slot_err],
                  by simp [setUnivSlot], by simp [setUnivSlot, hs23.slot_lidx],
                  by simp [setUnivSlot, hs23.slot_ls], by simp [setUnivSlot, hs23.slot_cl],
                  by simp [setUnivSlot, hs23.slot_te],
                  by simp [setUnivSlot, hs23.slot_i, bv64_ofNat_add],
                  by simp [setUnivSlot, hs23.slot_elf], by simp [setUnivSlot, hs23.slot_rsp],
                  by simp [setUnivSlot, hs23.slot_sp1], by simp [setUnivSlot, hs23.slot_sp2],
                  by simp [setUnivSlot, hs23.slot_scol], by simp [setUnivSlot, hs23.slot_coff],
                  by simp [setUnivSlot, hs23.slot_i]⟩
              obtain ⟨fs114, hr23, hpc114, hs114⟩ := h23
              obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_b76 hLen4097 hpc114 hs114
              have hstep_eq : http1StepByte pkt st i =
                  { stBase with done := true, bodyOff := i + 1, lineIdx := st.lineIdx + 1, lineStart := i + 1, seenColon := false, colonOff := 0 } := by
                unfold http1StepByte
                simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]; simp only [helf, hlfExp, hliNe, Bool.false_eq_true, ↓reduceIte]
                have hc0 : (i - 1 - st.lineStart == 0) = true := beq_iff_eq.mpr hcl0
                simp only [hc0, ↓reduceIte, true_and, and_true]; rfl
              exact ⟨fsEnd, (((hrPref9.trans hr9).trans hr22).trans hr23).trans hrEnd, by rwa [hstep_eq]⟩
            · -- Non-empty header line -> #22 jumps to #24 @ 0x70c
              have hclNe : (contentLen == 0) = false := beq_eq_false_iff_ne.mpr hcl0
              have hcl_ne_bv : (BitVec.ofNat 64 contentLen == 0#64) = false := by
                rw [bv64_ofNat_beq (by omega) (by decide), hclNe]
              have h22 : ∃ fs24, UnivReach .http op input fs22 fs24 ∧ fs24.pc = 0x70c ∧ fs24.slots = fs22.slots := by
                apply httpStep_ex hLen4097 22 rfl hpc22
                simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                  sd8_22, evalCond_ne_sub, hcl_ne_bv, ↓reduceIte, true_and, and_true]
              obtain ⟨fs24, hr22, hpc24, hslot24⟩ := h22
              have hs24 : UnivHttpSlots input.length i stBase fs24.slots := by rwa [hslot24]
              cases hsc : st.seenColon
              · -- seenColon = false -> #24 jumps to #113 @ 0xb6b, sets err := -5 -> 0xb76
                have h24 : ∃ fs113, UnivReach .http op input fs24 fs113 ∧ fs113.pc = 0xb6b ∧ fs113.slots = fs22.slots := by
                  apply httpStep_ex hLen4097 24 rfl hpc24
                  simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                    hs24.slot_scol, stBase, hsc, evalCond_ne_sub, ↓reduceIte, hslot24]
                obtain ⟨fs113, hr24, hpc113, hslot113⟩ := h24
                have hs113 : UnivHttpSlots input.length i stBase fs113.slots := by rwa [hslot113]
                have h113 : ∃ fs114, UnivReach .http op input fs113 fs114 ∧ fs114.pc = 0xb76 ∧
                    UnivHttpSlots input.length i { stBase with err := -5 } fs114.slots := by
                  apply httpStep_ex hLen4097 113 rfl hpc113
                  simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                    UnivParserInst.byteLen, setUnivSlot, hpc113, ↓reduceIte, true_and, and_true]
                  exact hs113.set_err (-5)
                obtain ⟨fs114, hr113, hpc114, hs114⟩ := h113
                obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_b76 hLen4097 hpc114 hs114
                have hstep_eq : http1StepByte pkt st i =
                    { stBase with err := -5, lineIdx := st.lineIdx + 1, lineStart := i + 1, seenColon := false, colonOff := 0 } := by
                  unfold http1StepByte
                  have hcn : (i - 1 - st.lineStart == 0) = false := hclNe
                  simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]; simp only [helf, hlfExp, hliNe, hcn, hsc, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
                exact ⟨fsEnd, ((((hrPref9.trans hr9).trans hr22).trans hr24).trans hr113).trans hrEnd, by rwa [hstep_eq]⟩
              · -- seenColon = true -> #24 falls through to #25 @ 0x717
                have h24 : ∃ fs25, UnivReach .http op input fs24 fs25 ∧ fs25.pc = 0x717 ∧ fs25.slots = fs22.slots := by
                  apply httpStep_ex hLen4097 24 rfl hpc24
                  simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                    hpc24, hs24.slot_scol, stBase, hsc, evalCond_ne_sub, ↓reduceIte, hslot24]
                obtain ⟨fs25, hr24, hpc25, hslot25⟩ := h24
                have hs25 : UnivHttpSlots input.length i stBase fs25.slots := by rwa [hslot25]
                have hcolWf := hwf.colon_wf hsc
                let nameLen := st.colonOff - st.lineStart
                have hnl_bv : BitVec.ofNat 64 st.colonOff - BitVec.ofNat 64 st.lineStart = BitVec.ofNat 64 nameLen :=
                  bv64_ofNat_sub hcolWf.1 (by omega)
                by_cases hgt : st.colonOff > st.lineStart
                · -- nameLen ≥ 1 -> #25 falls through to #26 @ 0x738
                  have h25c : evalCond .ugt (flagsOfSub 1#64 (BitVec.ofNat 64 nameLen)) = false := by
                    rw [evalCond_ugt_sub, bv64_ofNat_ult (by omega) (by decide)]
                    exact decide_eq_false (by omega)
                  have h25 : ∃ fs26, UnivReach .http op input fs25 fs26 ∧ fs26.pc = 0x738 ∧
                      fs26.slots 0x38 = BitVec.ofNat 64 nameLen ∧ UnivHttpSlots input.length i stBase fs26.slots := by
                    apply httpStep_ex hLen4097 25 rfl hpc25
                    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                      UnivParserInst.byteLen, evalAluOp, setUnivSlot, hpc25, hs25.slot_coff,
                      hs25.slot_ls, stBase, hnl_bv, h25c, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
                    exact hs25.set_scratch 0x38 _ (by decide)
                  obtain ⟨fs26, hr25, hpc26, s38_26, hs26⟩ := h25
                  -- #26 @ 0x738: load preCol := pkt.getD (colonOff - 1) 0, check == 0x20 || == 0x9
                  let preCol := pkt.getD (st.colonOff - 1) 0
                  have hpcLt : preCol < 256 := map_toNat_getD_lt input (st.colonOff - 1)
                  have hc1_bv : BitVec.ofNat 64 st.colonOff - 1#64 = BitVec.ofNat 64 (st.colonOff - 1) :=
                    bv64_ofNat_sub (by omega) (by omega)
                  have hm_pc : BitVec.ofNat 64 (st.colonOff - 1) &&& 0xfff#64 = BitVec.ofNat 64 (st.colonOff - 1) :=
                    bv64_ofNat_and_mask (Or.inr rfl) (by omega)
                  have htn_pc : (BitVec.ofNat 64 (st.colonOff - 1)).toNat = st.colonOff - 1 := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hlt_pc : st.colonOff - 1 < input.length := by omega
                  have hpc20 : (BitVec.ofNat 64 preCol == 0x20#64) = (preCol == 32) := bv64_ofNat_beq (by omega) (by decide)
                  have hpc09 : (BitVec.ofNat 64 preCol == 0x9#64) = (preCol == 9) := bv64_ofNat_beq (by omega) (by decide)
                  by_cases hpreWs : (preCol == 32 || preCol == 9) = true
                  · -- Pre-colon whitespace -> #26 falls through to #27 @ 0x7c4, err := -4 -> 0xb56
                    have h26 : ∃ fs27, UnivReach .http op input fs26 fs27 ∧ fs27.pc = 0x7c4 ∧
                        UnivHttpSlots input.length i stBase fs27.slots := by
                      apply httpStep_ex hLen4097 26 rfl hpc26
                      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                        UnivParserInst.byteLen, evalAluOp, setUnivSlot, hpc26, hs26.slot_coff, hs26.slot_io, stBase,
                        hc1_bv, hm_pc, htn_pc, hlt_pc, input_u8_to_bv64, preCol, pkt,
                        evalCond_eq_sub, hpc20, hpc09, setcc_clear_or, bv64_ite_or, hpreWs,
                        evalCond_eq_test, ↓reduceIte, beq_self_eq_true, Bool.and_self, decide_true, true_and, and_true]
                      exact (((((hs26.set_scratch 0xb0 _ (by decide)).set_scratch 0xb8 _ (by decide)).set_scratch 0xb0 _ (by decide)).set_scratch 0xb8 _ (by decide)).set_scratch 0xd8 _ (by decide)).set_scratch 0xb0 _ (by decide)
                    obtain ⟨fs27, hr26, hpc27, hs27⟩ := h26
                    have h27 : ∃ fs110, UnivReach .http op input fs27 fs110 ∧ fs110.pc = 0xb56 ∧
                        UnivHttpSlots input.length i { stBase with err := -4 } fs110.slots := by
                      apply httpStep_ex hLen4097 27 rfl hpc27
                      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                        UnivParserInst.byteLen, setUnivSlot, ↓reduceIte, true_and, and_true]
                      exact hs27.set_err (-4)
                    obtain ⟨fs110, hr27, hpc110, hs110⟩ := h27
                    obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_b56 hLen4097 hpc110 hs110
                    have hstep_eq : http1StepByte pkt st i =
                        { stBase with err := -4, lineIdx := st.lineIdx + 1, lineStart := i + 1, seenColon := false, colonOff := 0 } := by
                      unfold http1StepByte
                      have hcn : (i - 1 - st.lineStart == 0) = false := hclNe
                      simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]; dsimp only [preCol] at hpreWs; simp only [helf, hlfExp, hliNe, hcn, hsc, Bool.true_and, hgt, hpreWs, Bool.false_eq_true, ↓reduceIte]; rfl
                    exact ⟨fsEnd, (((((hrPref9.trans hr9).trans hr22).trans hr24).trans hr25).trans (hr26.trans hr27)).trans hrEnd, by rwa [hstep_eq]⟩
                  · -- Valid header name -> #26 jumps to #28 @ 0x7d4: check CL (len 14), then TE (len 17)
                    have hpreWsF : (preCol == 32 || preCol == 9) = false := Bool.eq_false_iff.mpr hpreWs
                    have h26 : ∃ fs28, UnivReach .http op input fs26 fs28 ∧ fs28.pc = 0x7d4 ∧
                        fs28.slots 0x38 = BitVec.ofNat 64 nameLen ∧ UnivHttpSlots input.length i stBase fs28.slots := by
                      apply httpStep_ex hLen4097 26 rfl hpc26
                      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                        UnivParserInst.byteLen, evalAluOp, setUnivSlot, hs26.slot_coff, hs26.slot_io, stBase,
                        hc1_bv, hm_pc, htn_pc, hlt_pc, input_u8_to_bv64, preCol, pkt,
                        evalCond_eq_sub, hpc20, hpc09, setcc_clear_or, bv64_ite_or, hpreWsF,
                        Bool.false_eq_true, evalCond_eq_test, ↓reduceIte, beq_self_eq_true, Bool.and_self, decide_true, true_and, and_true]
                      exact ⟨s38_26, (((((hs26.set_scratch 0xb0 _ (by decide)).set_scratch 0xb8 _ (by decide)).set_scratch 0xb0 _ (by decide)).set_scratch 0xb8 _ (by decide)).set_scratch 0xd8 _ (by decide)).set_scratch 0xb0 _ (by decide)⟩
                    obtain ⟨fs28, hr26, hpc28, s38_28, hs28⟩ := h26
                    -- Phase A: CL check (0x7d4 -> 0x980)
                    let cl' := if (nameLen == 14 && matchBytesCI pkt st.lineStart http1ClBytes) then st.clCount + 1 else st.clCount
                    let stAfterCl : Http1State := { stBase with clCount := cl' }
                    have hcl_phase : ∃ fs66, UnivReach .http op input fs28 fs66 ∧ fs66.pc = 0x980 ∧
                        fs66.slots 0x38 = BitVec.ofNat 64 nameLen ∧ UnivHttpSlots input.length i stAfterCl fs66.slots := by
                      by_cases hnl14 : nameLen = 14
                      · have h28 : ∃ fs29, UnivReach .http op input fs28 fs29 ∧ fs29.pc = 0x7df ∧ fs29.slots = fs28.slots := by
                          apply httpStep_ex hLen4097 28 rfl hpc28
                          simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                            hpc28, s38_28, hnl14, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
                        obtain ⟨fs29, hr28, hpc29, hslot29⟩ := h28
                        have hs29 : UnivHttpSlots input.length i stBase fs29.slots := by rwa [hslot29]
                        have h29 : ∃ fs30, UnivReach .http op input fs29 fs30 ∧ fs30.pc = 0x7eb ∧
                            fs30.regs.r8 = 0#64 ∧ fs30.slots 0x40 = 1#64 ∧ fs30.slots 0x38 = 0xe#64 ∧
                            UnivHttpSlots input.length i stBase fs30.slots := by
                          apply httpStep_ex hLen4097 29 rfl hpc29
                          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                            UnivParserInst.byteLen, setUnivSlot, hpc29, hslot29, s38_28, hnl14, ↓reduceIte, true_and, and_true]
                          exact hs28.set_scratch 0x40 _ (by decide)
                        obtain ⟨fs30, hr29, hpc30, hr8_30, s40_30, s38_30, hs30⟩ := h29
                        have hR14 : stBase.lineStart + 14 ≤ input.length := by dsimp only [stBase]; omega
                        obtain ⟨fs64, hrLoop, hpc64, s40_64, s38_64, hs64⟩ :=
                          http_cl_loop_run hLenHi rfl hR14 14 0 true fs30 rfl hpc30 hr8_30 s40_30 s38_30 hs30
                        have hm_eq : matchBytesCIAcc pkt st.lineStart true 0 (http1ClBytes.drop 0) =
                            matchBytesCI pkt st.lineStart http1ClBytes :=
                          matchBytesCIAcc_eq_go pkt st.lineStart 0 http1ClBytes
                        rw [hm_eq] at s40_64
                        cases hmcl : matchBytesCI pkt st.lineStart http1ClBytes
                        · have h64 : ∃ fs66, UnivReach .http op input fs64 fs66 ∧ fs66.pc = 0x980 ∧ fs66.slots = fs64.slots := by
                            apply httpStep_ex hLen4097 64 rfl hpc64
                            simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                              s40_64, hmcl, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
                          obtain ⟨fs66, hr64, hpc66, hslot66⟩ := h64
                          refine ⟨fs66, ((hr28.trans hr29).trans hrLoop).trans hr64, hpc66,
                            by rw [hslot66, s38_64, hnl14], ?_⟩
                          have hst_eq : stAfterCl = stBase := by
                            dsimp only [stAfterCl, cl', stBase]; simp [hmcl]
                          rw [hst_eq, hslot66]; exact hs64
                        · have h64 : ∃ fs65, UnivReach .http op input fs64 fs65 ∧ fs65.pc = 0x960 ∧ fs65.slots = fs64.slots := by
                            apply httpStep_ex hLen4097 64 rfl hpc64
                            simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                              hpc64, s40_64, hmcl, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
                          obtain ⟨fs65, hr64, hpc65, hslot65⟩ := h64
                          have hs65 : UnivHttpSlots input.length i stBase fs65.slots := by rwa [hslot65]
                          have h65 : ∃ fs66, UnivReach .http op input fs65 fs66 ∧ fs66.pc = 0x980 ∧
                              fs66.slots 0x38 = BitVec.ofNat 64 nameLen ∧
                              UnivHttpSlots input.length i stAfterCl fs66.slots := by
                            apply httpStep_ex hLen4097 65 rfl hpc65
                            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                              UnivParserInst.byteLen, evalAluOp, setUnivSlot, hpc65, hslot65, s38_64, hnl14, ↓reduceIte, true_and, and_true]
                            have hcl_eq : cl' = st.clCount + 1 := by dsimp only [cl']; simp [hnl14, hmcl]
                            dsimp only [stAfterCl, stBase]; refine ⟨by simp [setUnivSlot, hs64.slot_ctx], by simp [setUnivSlot, hs64.slot_io],
                              by simp [setUnivSlot, hs64.slot_len], by simp [setUnivSlot, hs64.slot_err, stBase],
                              by simp [setUnivSlot, hs64.slot_done, stBase], by simp [setUnivSlot, hs64.slot_lidx, stBase],
                              by simp [setUnivSlot, hs64.slot_ls, stBase],
                              by rw [hcl_eq]; simp [setUnivSlot, hs64.slot_cl, stBase, bv64_ofNat_add],
                              by simp [setUnivSlot, hs64.slot_te, stBase], by simp [setUnivSlot, hs64.slot_bo, stBase],
                              by simp [setUnivSlot, hs64.slot_elf, stBase], by simp [setUnivSlot, hs64.slot_rsp, stBase],
                              by simp [setUnivSlot, hs64.slot_sp1, stBase], by simp [setUnivSlot, hs64.slot_sp2, stBase],
                              by simp [setUnivSlot, hs64.slot_scol, stBase], by simp [setUnivSlot, hs64.slot_coff, stBase],
                              by simp [setUnivSlot, hs64.slot_i]⟩
                          obtain ⟨fs66, hr65, hres⟩ := h65
                          exact ⟨fs66, (((hr28.trans hr29).trans hrLoop).trans hr64).trans hr65, hres⟩
                      · have hnl14_ne : (nameLen == 14) = false := beq_eq_false_iff_ne.mpr hnl14
                        have hnl14_bv : (BitVec.ofNat 64 nameLen == 0xe#64) = false := by
                          rw [bv64_ofNat_beq (by omega) (by decide), hnl14_ne]
                        have h28 : ∃ fs66, UnivReach .http op input fs28 fs66 ∧ fs66.pc = 0x980 ∧ fs66.slots = fs28.slots := by
                          apply httpStep_ex hLen4097 28 rfl hpc28
                          simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                            s38_28, evalCond_ne_sub, hnl14_bv, ↓reduceIte, true_and, and_true]
                        obtain ⟨fs66, hr28, hpc66, hslot66⟩ := h28
                        have hst_eq : stAfterCl = stBase := by dsimp only [stAfterCl, cl', stBase]; simp [hnl14_ne]
                        exact ⟨fs66, hr28, hpc66, by rwa [hslot66], by rw [hst_eq, hslot66]; exact hs28⟩
                    obtain ⟨fs66, hrCl, hpc66, s38_66, hs66⟩ := hcl_phase
                    -- Phase B: TE check (0x980 -> 0xb56)
                    let te' := if (nameLen == 17 && matchBytesCI pkt st.lineStart http1TeBytes) then st.teCount + 1 else st.teCount
                    let stAfterTe : Http1State := { stAfterCl with teCount := te' }
                    have hte_phase : ∃ fs110, UnivReach .http op input fs66 fs110 ∧ fs110.pc = 0xb56 ∧
                        UnivHttpSlots input.length i stAfterTe fs110.slots := by
                      by_cases hnl17 : nameLen = 17
                      · have h66 : ∃ fs67, UnivReach .http op input fs66 fs67 ∧ fs67.pc = 0x98b ∧ fs67.slots = fs66.slots := by
                          apply httpStep_ex hLen4097 66 rfl hpc66
                          simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                            hpc66, s38_66, hnl17, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
                        obtain ⟨fs67, hr66, hpc67, hslot67⟩ := h66
                        have hs67 : UnivHttpSlots input.length i stAfterCl fs67.slots := by rwa [hslot67]
                        have h67 : ∃ fs68, UnivReach .http op input fs67 fs68 ∧ fs68.pc = 0x997 ∧
                            fs68.regs.r8 = 0#64 ∧ fs68.slots 0x48 = 1#64 ∧
                            UnivHttpSlots input.length i stAfterCl fs68.slots := by
                          apply httpStep_ex hLen4097 67 rfl hpc67
                          simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                            UnivParserInst.byteLen, setUnivSlot, hpc67, ↓reduceIte, true_and, and_true]
                          exact hs67.set_scratch 0x48 _ (by decide)
                        obtain ⟨fs68, hr67, hpc68, hr8_68, s48_68, hs68⟩ := h67
                        have hR17 : stAfterCl.lineStart + 17 ≤ input.length := by dsimp only [stAfterCl, stBase]; omega
                        obtain ⟨fs108, hrLoop, hpc108, s48_108, hs108⟩ :=
                          http_te_loop_run hLenHi rfl hR17 17 0 true fs68 rfl hpc68 hr8_68 s48_68 hs68
                        have hm_eq : matchBytesCIAcc pkt st.lineStart true 0 (http1TeBytes.drop 0) =
                            matchBytesCI pkt st.lineStart http1TeBytes :=
                          matchBytesCIAcc_eq_go pkt st.lineStart 0 http1TeBytes
                        rw [hm_eq] at s48_108
                        cases hmte : matchBytesCI pkt st.lineStart http1TeBytes
                        · have h108 : ∃ fs110, UnivReach .http op input fs108 fs110 ∧ fs110.pc = 0xb56 ∧ fs110.slots = fs108.slots := by
                            apply httpStep_ex hLen4097 108 rfl hpc108
                            simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                              s48_108, hmte, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
                          obtain ⟨fs110, hr108, hpc110, hslot110⟩ := h108
                          have hst_eq : stAfterTe = stAfterCl := by dsimp only [stAfterTe, te', stAfterCl, stBase]; simp [hmte]
                          exact ⟨fs110, ((hr66.trans hr67).trans hrLoop).trans hr108, hpc110, by rw [hst_eq, hslot110]; exact hs108⟩
                        · have h108 : ∃ fs109, UnivReach .http op input fs108 fs109 ∧ fs109.pc = 0xb3c ∧ fs109.slots = fs108.slots := by
                            apply httpStep_ex hLen4097 108 rfl hpc108
                            simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                              hpc108, s48_108, hmte, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
                          obtain ⟨fs109, hr108, hpc109, hslot109⟩ := h108
                          have hs109 : UnivHttpSlots input.length i stAfterCl fs109.slots := by rwa [hslot109]
                          have h109 : ∃ fs110, UnivReach .http op input fs109 fs110 ∧ fs110.pc = 0xb56 ∧
                              UnivHttpSlots input.length i stAfterTe fs110.slots := by
                            apply httpStep_ex hLen4097 109 rfl hpc109
                            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                              UnivParserInst.byteLen, evalAluOp, setUnivSlot, hpc109, ↓reduceIte, true_and, and_true]
                            have hte_eq : te' = st.teCount + 1 := by dsimp only [te']; simp [hnl17, hmte]
                            dsimp only [stAfterTe, stAfterCl, stBase]; refine ⟨by simp [setUnivSlot, hs109.slot_ctx], by simp [setUnivSlot, hs109.slot_io],
                              by simp [setUnivSlot, hs109.slot_len], by simp [setUnivSlot, hs109.slot_err, stAfterCl, stBase],
                              by simp [setUnivSlot, hs109.slot_done, stAfterCl, stBase], by simp [setUnivSlot, hs109.slot_lidx, stAfterCl, stBase],
                              by simp [setUnivSlot, hs109.slot_ls, stAfterCl, stBase], by simp [setUnivSlot, hs109.slot_cl, stAfterCl, stBase],
                              by rw [hte_eq]; simp [setUnivSlot, hs109.slot_te, stAfterCl, stBase, bv64_ofNat_add],
                              by simp [setUnivSlot, hs109.slot_bo, stAfterCl, stBase], by simp [setUnivSlot, hs109.slot_elf, stAfterCl, stBase],
                              by simp [setUnivSlot, hs109.slot_rsp, stAfterCl, stBase], by simp [setUnivSlot, hs109.slot_sp1, stAfterCl, stBase],
                              by simp [setUnivSlot, hs109.slot_sp2, stAfterCl, stBase], by simp [setUnivSlot, hs109.slot_scol, stAfterCl, stBase],
                              by simp [setUnivSlot, hs109.slot_coff, stAfterCl, stBase], by simp [setUnivSlot, hs109.slot_i]⟩
                          obtain ⟨fs110, hr109, hres⟩ := h109
                          exact ⟨fs110, (((hr66.trans hr67).trans hrLoop).trans hr108).trans hr109, hres⟩
                      · have hnl17_ne : (nameLen == 17) = false := beq_eq_false_iff_ne.mpr hnl17
                        have hnl17_bv : (BitVec.ofNat 64 nameLen == 0x11#64) = false := by
                          rw [bv64_ofNat_beq (by omega) (by decide), hnl17_ne]
                        have h66 : ∃ fs110, UnivReach .http op input fs66 fs110 ∧ fs110.pc = 0xb56 ∧ fs110.slots = fs66.slots := by
                          apply httpStep_ex hLen4097 66 rfl hpc66
                          simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
                            s38_66, evalCond_ne_sub, hnl17_bv, ↓reduceIte, true_and, and_true]
                        obtain ⟨fs110, hr66, hpc110, hslot110⟩ := h66
                        have hst_eq : stAfterTe = stAfterCl := by dsimp only [stAfterTe, te', stAfterCl, stBase]; simp [hnl17_ne]
                        exact ⟨fs110, hr66, hpc110, by rw [hst_eq, hslot110]; exact hs66⟩
                    obtain ⟨fs110, hrTe, hpc110, hs110⟩ := hte_phase
                    obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_b56 hLen4097 hpc110 hs110
                    have hstep_eq : http1StepByte pkt st i =
                        { stAfterTe with lineIdx := st.lineIdx + 1, lineStart := i + 1, seenColon := false, colonOff := 0 } := by
                      unfold http1StepByte
                      have hcn : (i - 1 - st.lineStart == 0) = false := hclNe
                      simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]; dsimp only [preCol] at hpreWsF; simp only [helf, hlfExp, hliNe, hcn, hsc, Bool.true_and, hgt, hpreWsF, Bool.false_eq_true, ↓reduceIte]; rfl
                    exact ⟨fsEnd, ((((((hrPref9.trans hr9).trans hr22).trans hr24).trans hr25).trans hr26).trans (hrCl.trans hrTe)).trans hrEnd, by rwa [hstep_eq]⟩
                · -- Empty header name (colonOff == lineStart, nameLen == 0) -> #25 jumps to #111 @ 0xb5b, err := -5 -> 0xb66
                  have hnl0 : nameLen = 0 := by omega
                  have h25 : ∃ fs111, UnivReach .http op input fs25 fs111 ∧ fs111.pc = 0xb5b ∧
                      UnivHttpSlots input.length i stBase fs111.slots := by
                    apply httpStep_ex hLen4097 25 rfl hpc25
                    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                      UnivParserInst.byteLen, evalAluOp, setUnivSlot, hs25.slot_coff, hs25.slot_ls, stBase,
                      hnl_bv, hnl0, evalCond_ugt_sub, ↓reduceIte, true_and, and_true]
                    exact hs25.set_scratch 0x38 _ (by decide)
                  obtain ⟨fs111, hr25, hpc111, hs111⟩ := h25
                  have h111 : ∃ fs112, UnivReach .http op input fs111 fs112 ∧ fs112.pc = 0xb66 ∧
                      UnivHttpSlots input.length i { stBase with err := -5 } fs112.slots := by
                    apply httpStep_ex hLen4097 111 rfl hpc111
                    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                      UnivParserInst.byteLen, setUnivSlot, hpc111, ↓reduceIte, true_and, and_true]
                    exact hs111.set_err (-5)
                  obtain ⟨fs112, hr111, hpc112, hs112⟩ := h111
                  obtain ⟨fsEnd, hrEnd, hinvEnd⟩ := http_tail_b66 hLen4097 hpc112 hs112
                  have hstep_eq : http1StepByte pkt st i =
                      { stBase with err := -5, lineIdx := st.lineIdx + 1, lineStart := i + 1, seenColon := false, colonOff := 0 } := by
                    unfold http1StepByte
                    have hcn : (i - 1 - st.lineStart == 0) = false := hclNe
                    simp only [hstop, Bool.false_eq_true, ↓reduceIte, hbadExp]; simp only [helf, hlfExp, hliNe, hcn, hsc, Bool.true_and, hgt, Bool.false_eq_true, ↓reduceIte]; rfl
                  exact ⟨fsEnd, (((((hrPref9.trans hr9).trans hr22).trans hr24).trans hr25).trans hr111).trans hrEnd, by rwa [hstep_eq]⟩

/-- Full HTTP/1.1 byte loop (`0xe1 → 0xe1` after `n` bytes), matching `http1RunLoop`. -/
private theorem http_byte_loop_run {op : BitVec 64} {input : List UInt8}
    (hLenLo : 1 ≤ input.length) (hLenHi : input.length ≤ 4096) :
    ∀ (n : Nat) (fs0 : UnivParserFrame),
      n ≤ input.length →
      UnivHttpInv input.length 0 http1InitState fs0 →
      ∃ fsN, UnivReach .http op input fs0 fsN ∧
        UnivHttpInv input.length n (http1RunLoop (input.map UInt8.toNat) n http1InitState) fsN
  | 0, fs0, _, hinv0 => ⟨fs0, UnivReach.refl, hinv0⟩
  | n + 1, fs0, hle, hinv0 => by
    obtain ⟨fsN, hrN, hinvN⟩ := http_byte_loop_run hLenLo hLenHi n fs0 (by omega) hinv0
    have hwfN : UnivHttpStateWF n (http1RunLoop (input.map UInt8.toNat) n http1InitState) :=
      http1RunLoop_wf (input.map UInt8.toNat) n
    obtain ⟨fsN1, hrStep, hinvN1⟩ := http_byte_step_run hLenLo hLenHi (by omega) hwfN hinvN
    exact ⟨fsN1, hrN.trans hrStep, hinvN1⟩

/-- HTTP/1.1 finalize + output store + epilogue entry (`0xd13 → 0xe50`). -/
private theorem http_finalize_outputs {op : BitVec 64} {input : List UInt8}
    (hLenHi : input.length ≤ 4096) {st : Http1State} (hwf : UnivHttpStateWF input.length st)
    {fs : UnivParserFrame} (hpc : fs.pc = 0xd13)
    (hs : UnivHttpSlots input.length input.length st fs.slots) :
    ∃ fsEnd, UnivReach .http op input fs fsEnd ∧
      fsEnd.pc = 0xe50 ∧
      fsEnd.regs.rax = BitVec.ofInt 64 (http1Finalize st) ∧
      [fsEnd.ctx0, fsEnd.ctx1, fsEnd.ctx2, fsEnd.ctx3] =
        [BitVec.ofInt 64 (http1Finalize st), BitVec.ofNat 64 st.clCount,
         BitVec.ofNat 64 st.teCount, BitVec.ofNat 64 st.bodyOff] := by
  have hLen4097 : input.length ≤ 4097 := by omega
  have herrRg := hwf.err_range
  have hclLe := hwf.clCount_le
  have hteLe := hwf.teCount_le
  -- First reach 0xdef with [rbp-0x118] = BitVec.ofInt 64 (http1Finalize st) and live slots preserved
  have hto_def : ∃ fsDef, UnivReach .http op input fs fsDef ∧ fsDef.pc = 0xdef ∧
      fsDef.slots 0x118 = BitVec.ofInt 64 (http1Finalize st) ∧
      fsDef.slots 0x128 = 0x10000#64 ∧ fsDef.slots 0xc0 = BitVec.ofNat 64 st.clCount ∧
      fsDef.slots 0xc8 = BitVec.ofNat 64 st.teCount ∧ fsDef.slots 0x120 = BitVec.ofNat 64 st.bodyOff := by
    by_cases herrNe : st.err ≠ 0
    · have herr_bv : (BitVec.ofInt 64 st.err == 0#64) = false := bv64_ofInt_ne_zero (by omega) (by omega) herrNe
      have h134 : ∃ fs146, UnivReach .http op input fs fs146 ∧ fs146.pc = 0xde4 ∧ fs146.slots = fs.slots := by
        apply httpStep_ex hLen4097 134 rfl hpc
        simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
          hs.slot_err, evalCond_ne_sub, herr_bv, ↓reduceIte, true_and, and_true]
      obtain ⟨fs146, hr134, hpc146, hslot146⟩ := h134
      have hfin : http1Finalize st = st.err := by
        unfold http1Finalize; simp [bne_iff_ne.mpr herrNe]
      have h146 : ∃ fsDef, UnivReach .http op input fs146 fsDef ∧ fsDef.pc = 0xdef ∧
          fsDef.slots 0x118 = BitVec.ofInt 64 (http1Finalize st) ∧
          fsDef.slots 0x128 = 0x10000#64 ∧ fsDef.slots 0xc0 = BitVec.ofNat 64 st.clCount ∧
          fsDef.slots 0xc8 = BitVec.ofNat 64 st.teCount ∧ fsDef.slots 0x120 = BitVec.ofNat 64 st.bodyOff := by
        apply httpStep_ex hLen4097 146 rfl hpc146
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
          UnivParserInst.byteLen, setUnivSlot, hpc146, hslot146, hs.slot_err, hs.slot_ctx,
          hs.slot_cl, hs.slot_te, hs.slot_bo, hfin, ↓reduceIte, true_and, and_true]
      obtain ⟨fsDef, hr146, hres⟩ := h146
      exact ⟨fsDef, hr134.trans hr146, hres⟩
    · have herr0 : st.err = 0 := Classical.not_not.mp herrNe
      have h134 : ∃ fs135, UnivReach .http op input fs fs135 ∧ fs135.pc = 0xd1e ∧ fs135.slots = fs.slots := by
        apply httpStep_ex hLen4097 134 rfl hpc
        simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
          hpc, hs.slot_err, herr0, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
      obtain ⟨fs135, hr134, hpc135, hslot135⟩ := h134
      cases hdone : st.done
      · -- Not done -> #135 jumps to #142 @ 0xdb0
        have h135 : ∃ fs142, UnivReach .http op input fs135 fs142 ∧ fs142.pc = 0xdb0 ∧ fs142.slots = fs.slots := by
          apply httpStep_ex hLen4097 135 rfl hpc135
          simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
            hslot135, hs.slot_done, hdone, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
        obtain ⟨fs142, hr135, hpc142, hslot142⟩ := h135
        cases helf : st.expectLf
        · have h142 : ∃ fs144, UnivReach .http op input fs142 fs144 ∧ fs144.pc = 0xdd1 ∧ fs144.slots = fs.slots := by
            apply httpStep_ex hLen4097 142 rfl hpc142
            simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
              hslot142, hs.slot_elf, helf, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
          obtain ⟨fs144, hr142, hpc144, hslot144⟩ := h142
          have h144 : ∃ fs145, UnivReach .http op input fs144 fs145 ∧ fs145.pc = 0xddf ∧
              fs145.slots 0x118 = BitVec.ofInt 64 (-8) ∧
              fs145.slots 0x128 = 0x10000#64 ∧ fs145.slots 0xc0 = BitVec.ofNat 64 st.clCount ∧
              fs145.slots 0xc8 = BitVec.ofNat 64 st.teCount ∧ fs145.slots 0x120 = BitVec.ofNat 64 st.bodyOff := by
            apply httpStep_ex hLen4097 144 rfl hpc144
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, setUnivSlot, hpc144, hslot144, hs.slot_ctx,
              hs.slot_cl, hs.slot_te, hs.slot_bo, ↓reduceIte, true_and, and_true]
          obtain ⟨fs145, hr144, hpc145, hrc, hc, hcl, hte, hbo⟩ := h144
          have h145 : UnivReach .http op input fs145 { fs145 with pc := 0xdef } :=
            httpStepBlk hLen4097 145 rfl hpc145 (by simp [runUnivBlock, fastStep])
          have hfin : http1Finalize st = -8 := by unfold http1Finalize; simp [herr0, hdone, helf]
          exact ⟨_, (((hr134.trans hr135).trans hr142).trans hr144).trans h145, rfl, by rwa [hfin], hc, hcl, hte, hbo⟩
        · have h142 : ∃ fs143, UnivReach .http op input fs142 fs143 ∧ fs143.pc = 0xdbe ∧ fs143.slots = fs.slots := by
            apply httpStep_ex hLen4097 142 rfl hpc142
            simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
              hpc142, hslot142, hs.slot_elf, helf, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
          obtain ⟨fs143, hr142, hpc143, hslot143⟩ := h142
          have h143 : ∃ fs145, UnivReach .http op input fs143 fs145 ∧ fs145.pc = 0xddf ∧
              fs145.slots 0x118 = BitVec.ofInt 64 (-2) ∧
              fs145.slots 0x128 = 0x10000#64 ∧ fs145.slots 0xc0 = BitVec.ofNat 64 st.clCount ∧
              fs145.slots 0xc8 = BitVec.ofNat 64 st.teCount ∧ fs145.slots 0x120 = BitVec.ofNat 64 st.bodyOff := by
            apply httpStep_ex hLen4097 143 rfl hpc143
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, setUnivSlot, hslot143, hs.slot_ctx,
              hs.slot_cl, hs.slot_te, hs.slot_bo, ↓reduceIte, true_and, and_true]
          obtain ⟨fs145, hr143, hpc145, hrc, hc, hcl, hte, hbo⟩ := h143
          have h145 : UnivReach .http op input fs145 { fs145 with pc := 0xdef } :=
            httpStepBlk hLen4097 145 rfl hpc145 (by simp [runUnivBlock, fastStep])
          have hfin : http1Finalize st = -2 := by unfold http1Finalize; simp [herr0, hdone, helf]
          exact ⟨_, (((hr134.trans hr135).trans hr142).trans hr143).trans h145, rfl, by rwa [hfin], hc, hcl, hte, hbo⟩
      · -- Done -> #135 falls through to #136 @ 0xd2c (check clCount > 1, then clCount ≥ 1 && teCount ≥ 1)
        have h135 : ∃ fs136, UnivReach .http op input fs135 fs136 ∧ fs136.pc = 0xd2c ∧ fs136.slots = fs.slots := by
          apply httpStep_ex hLen4097 135 rfl hpc135
          simp +decide only [runUnivBlock, fastStep, UnivParserInst.byteLen,
            hpc135, hslot135, hs.slot_done, hdone, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
        obtain ⟨fs136, hr135, hpc136, hslot136⟩ := h135
        by_cases hclGt1 : st.clCount > 1
        · have h136c : evalCond .uge (flagsOfSub 1#64 (BitVec.ofNat 64 st.clCount)) = false := by
            rw [evalCond_uge_sub, bv64_ofNat_ule (by omega) (by decide)]
            exact decide_eq_false (by omega)
          have h136 : ∃ fs137, UnivReach .http op input fs136 fs137 ∧ fs137.pc = 0xd41 ∧ fs137.slots = fs.slots := by
            apply httpStep_ex hLen4097 136 rfl hpc136
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, hpc136, hslot136, hs.slot_cl, h136c, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
          obtain ⟨fs137, hr136, hpc137, hslot137⟩ := h136
          have h137 : ∃ fs141, UnivReach .http op input fs137 fs141 ∧ fs141.pc = 0xdab ∧
              fs141.slots 0x118 = BitVec.ofInt 64 (-6) ∧
              fs141.slots 0x128 = 0x10000#64 ∧ fs141.slots 0xc0 = BitVec.ofNat 64 st.clCount ∧
              fs141.slots 0xc8 = BitVec.ofNat 64 st.teCount ∧ fs141.slots 0x120 = BitVec.ofNat 64 st.bodyOff := by
            apply httpStep_ex hLen4097 137 rfl hpc137
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, setUnivSlot, hslot137, hs.slot_ctx,
              hs.slot_cl, hs.slot_te, hs.slot_bo, ↓reduceIte, true_and, and_true]
          obtain ⟨fs141, hr137, hpc141, hrc, hc, hcl, hte, hbo⟩ := h137
          have h141 : UnivReach .http op input fs141 { fs141 with pc := 0xddf } :=
            httpStepBlk hLen4097 141 rfl hpc141 (by simp [runUnivBlock, fastStep])
          have h145 : UnivReach .http op input { fs141 with pc := 0xddf } { fs141 with pc := 0xdef } :=
            httpStepBlk hLen4097 145 rfl rfl (by simp [runUnivBlock, fastStep])
          have hfin : http1Finalize st = -6 := by unfold http1Finalize; simp [herr0, hdone, hclGt1]
          exact ⟨_, ((((hr134.trans hr135).trans hr136).trans hr137).trans h141).trans h145, rfl, by rwa [hfin], hc, hcl, hte, hbo⟩
        · have h136c : evalCond .uge (flagsOfSub 1#64 (BitVec.ofNat 64 st.clCount)) = true := by
            rw [evalCond_uge_sub, bv64_ofNat_ule (by omega) (by decide)]
            exact decide_eq_true (by omega)
          have h136 : ∃ fs138, UnivReach .http op input fs136 fs138 ∧ fs138.pc = 0xd54 ∧ fs138.slots = fs.slots := by
            apply httpStep_ex hLen4097 136 rfl hpc136
            simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
              UnivParserInst.byteLen, hslot136, hs.slot_cl, h136c, ↓reduceIte, true_and, and_true]
          obtain ⟨fs138, hr136, hpc138, hslot138⟩ := h136
          have hcl1_c : evalCond .ule (flagsOfSub 1#64 (BitVec.ofNat 64 st.clCount)) = decide (1 ≤ st.clCount) := by
            rw [evalCond_ule_sub, bv64_ofNat_ule (by decide) (by omega)]
          have hte1_c : evalCond .ule (flagsOfSub 1#64 (BitVec.ofNat 64 st.teCount)) = decide (1 ≤ st.teCount) := by
            rw [evalCond_ule_sub, bv64_ofNat_ule (by decide) (by omega)]
          by_cases hclte : (decide (1 ≤ st.clCount) && decide (1 ≤ st.teCount)) = true
          · have hcl1 : decide (1 ≤ st.clCount) = true := (Bool.and_eq_true _ _ ▸ hclte).1
            have hte1 : decide (1 ≤ st.teCount) = true := (Bool.and_eq_true _ _ ▸ hclte).2
            have h138 : ∃ fs139, UnivReach .http op input fs138 fs139 ∧ fs139.pc = 0xd8f ∧ fs139.slots = fs.slots := by
              apply httpStep_ex hLen4097 138 rfl hpc138
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                UnivParserInst.byteLen, evalAluOp, hpc138, hslot138, hs.slot_cl, hs.slot_te,
                hcl1_c, hte1_c, hcl1, hte1, setcc_clear_or_1, evalCond_eq_test, ↓reduceIte, true_and, and_true]
            obtain ⟨fs139, hr138, hpc139, hslot139⟩ := h138
            have h139 : ∃ fs141, UnivReach .http op input fs139 fs141 ∧ fs141.pc = 0xdab ∧
                fs141.slots 0x118 = BitVec.ofInt 64 (-7) ∧
                fs141.slots 0x128 = 0x10000#64 ∧ fs141.slots 0xc0 = BitVec.ofNat 64 st.clCount ∧
                fs141.slots 0xc8 = BitVec.ofNat 64 st.teCount ∧ fs141.slots 0x120 = BitVec.ofNat 64 st.bodyOff := by
              apply httpStep_ex hLen4097 139 rfl hpc139
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                UnivParserInst.byteLen, setUnivSlot, hslot139, hs.slot_ctx,
                hs.slot_cl, hs.slot_te, hs.slot_bo, ↓reduceIte, true_and, and_true]
            obtain ⟨fs141, hr139, hpc141, hrc, hc, hcl, hte, hbo⟩ := h139
            have h141 : UnivReach .http op input fs141 { fs141 with pc := 0xddf } :=
              httpStepBlk hLen4097 141 rfl hpc141 (by simp [runUnivBlock, fastStep])
            have h145 : UnivReach .http op input { fs141 with pc := 0xddf } { fs141 with pc := 0xdef } :=
              httpStepBlk hLen4097 145 rfl rfl (by simp [runUnivBlock, fastStep])
            have hfin : http1Finalize st = -7 := by
              unfold http1Finalize
              simp only [herr0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdone, Bool.not_true, hclGt1]
              have hc1 : st.clCount ≥ 1 := of_decide_eq_true hcl1
              have ht1 : st.teCount ≥ 1 := of_decide_eq_true hte1
              simp [hc1, ht1]
            exact ⟨_, (((((hr134.trans hr135).trans hr136).trans hr138).trans hr139).trans h141).trans h145, rfl, by rwa [hfin], hc, hcl, hte, hbo⟩
          · have hclteF : (decide (1 ≤ st.clCount) && decide (1 ≤ st.teCount)) = false := Bool.eq_false_iff.mpr hclte
            have h138 : ∃ fs140, UnivReach .http op input fs138 fs140 ∧ fs140.pc = 0xda2 ∧ fs140.slots = fs.slots := by
              apply httpStep_ex hLen4097 138 rfl hpc138
              cases ha : decide (1 ≤ st.clCount) <;> cases hb : decide (1 ≤ st.teCount)
              · simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                  UnivParserInst.byteLen, evalAluOp, hslot138, hs.slot_cl, hs.slot_te,
                  hcl1_c, hte1_c, ha, hb, setcc_clear_or_0, evalCond_eq_test, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
              · simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                  UnivParserInst.byteLen, evalAluOp, hslot138, hs.slot_cl, hs.slot_te,
                  hcl1_c, hte1_c, ha, hb, setcc_clear_or_0, setcc_clear_or_1, evalCond_eq_test, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
              · simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                  UnivParserInst.byteLen, evalAluOp, hslot138, hs.slot_cl, hs.slot_te,
                  hcl1_c, hte1_c, ha, hb, setcc_clear_or_0, setcc_clear_or_1, evalCond_eq_test, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
              · simp [ha, hb] at hclteF
            obtain ⟨fs140, hr138, hpc140, hslot140⟩ := h138
            have h140 : ∃ fs141, UnivReach .http op input fs140 fs141 ∧ fs141.pc = 0xdab ∧
                fs141.slots 0x118 = 0#64 ∧
                fs141.slots 0x128 = 0x10000#64 ∧ fs141.slots 0xc0 = BitVec.ofNat 64 st.clCount ∧
                fs141.slots 0xc8 = BitVec.ofNat 64 st.teCount ∧ fs141.slots 0x120 = BitVec.ofNat 64 st.bodyOff := by
              apply httpStep_ex hLen4097 140 rfl hpc140
              simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
                UnivParserInst.byteLen, setUnivSlot, hpc140, hslot140, hs.slot_ctx,
                hs.slot_cl, hs.slot_te, hs.slot_bo, ↓reduceIte, true_and, and_true]
            obtain ⟨fs141, hr140, hpc141, hrc, hc, hcl, hte, hbo⟩ := h140
            have h141 : UnivReach .http op input fs141 { fs141 with pc := 0xddf } :=
              httpStepBlk hLen4097 141 rfl hpc141 (by simp [runUnivBlock, fastStep])
            have h145 : UnivReach .http op input { fs141 with pc := 0xddf } { fs141 with pc := 0xdef } :=
              httpStepBlk hLen4097 145 rfl rfl (by simp [runUnivBlock, fastStep])
            have hfin : http1Finalize st = 0 := by
              unfold http1Finalize
              simp only [herr0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdone, Bool.not_true, hclGt1]
              have hnot : (decide (st.clCount ≥ 1) && decide (st.teCount ≥ 1)) = false := hclteF
              simp only [hnot, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
            exact ⟨_, (((((hr134.trans hr135).trans hr136).trans hr138).trans hr140).trans h141).trans h145, rfl,
              by rw [hfin]; exact hrc, hc, hcl, hte, hbo⟩
  obtain ⟨fsDef, hrDef, hpcDef, hrcDef, hctxDef, hclDef, hteDef, hboDef⟩ := hto_def
  -- idx 147 @ 0xdef: store 4 output words to ctx[0..24], jump to 0xe49
  have h147 : ∃ fs149, UnivReach .http op input fsDef fs149 ∧ fs149.pc = 0xe49 ∧
      fs149.slots 0x118 = BitVec.ofInt 64 (http1Finalize st) ∧
      fs149.ctx0 = BitVec.ofInt 64 (http1Finalize st) ∧
      fs149.ctx1 = BitVec.ofNat 64 st.clCount ∧
      fs149.ctx2 = BitVec.ofNat 64 st.teCount ∧
      fs149.ctx3 = BitVec.ofNat 64 st.bodyOff := by
    apply httpStep_ex hLen4097 147 rfl hpcDef
    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
      UnivParserInst.byteLen, hctxDef, hrcDef, hclDef, hteDef, hboDef, ↓reduceIte, beq_self_eq_true, true_and, and_true]
  obtain ⟨fs149, hr147, hpc149, hrc149, hc0, hc1, hc2, hc3⟩ := h147
  -- idx 149 @ 0xe49: load rax := [rbp-0x118], land at 0xe50
  have h149 : ∃ fsEnd, UnivReach .http op input fs149 fsEnd ∧ fsEnd.pc = 0xe50 ∧
      fsEnd.regs.rax = BitVec.ofInt 64 (http1Finalize st) ∧
      [fsEnd.ctx0, fsEnd.ctx1, fsEnd.ctx2, fsEnd.ctx3] =
        [BitVec.ofInt 64 (http1Finalize st), BitVec.ofNat 64 st.clCount,
         BitVec.ofNat 64 st.teCount, BitVec.ofNat 64 st.bodyOff] := by
    apply httpStep_ex hLen4097 149 rfl hpc149
    simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen,
      hpc149, hrc149, hc0, hc1, hc2, hc3, ↓reduceIte, true_and, and_true]
  obtain ⟨fsEnd, hr149, hres⟩ := h149
  exact ⟨fsEnd, (hrDef.trans hr147).trans hr149, hres⟩

/-- **Universal All-Input Full HTTP/1.1 Parser Refinement (`NobleFullParserExecution.Universal .http`):**
For EVERY `op : BitVec 64`, EVERY `input : List UInt8` with `input.length ≤ 4097`, and EVERY
arbitrary caller stack memory `stack : Mem`, executing the exact shipped `3,682`-byte x86-64
HTTP/1.1 parser image (`http1ShippedBytes`) halts cleanly at `0xe61` (`ret`), restores all
6 SysV callee-saved registers and `rsp` within the `352`-byte static stack budget, returns
`http1ReqParseSpec op.toInt (input.map UInt8.toNat)` in `RAX`, and writes the exact 4-word
output buffer (or preserves all four `0xaa..aa` canaries untouched on `op ≠ 1` / `len ∉ [1, 4096]`). -/
theorem http_universal : NobleFullParserExecution.Universal .http := by
  intro op input stack hLen
  let fs0 := initUnivFrame .http op input stack
  let pkt := input.map UInt8.toNat
  have hpktLen : pkt.length = input.length := List.length_map _
  by_cases hop : op = 1#64
  · have hopInt : op.toInt = 1 := by rw [hop]; rfl
    have h0 : ∃ fs1, UnivReach .http op input fs0 fs1 ∧
        fs1.pc = 0x41 ∧ fs1.slots 0x128 = 0x10000#64 ∧ fs1.slots 0x18 = 0x20000#64 ∧
        fs1.slots 0x110 = BitVec.ofNat 64 input.length ∧
        fs1.ctx0 = 0xaaaaaaaaaaaaaaaa#64 ∧ fs1.ctx1 = 0xaaaaaaaaaaaaaaaa#64 ∧
        fs1.ctx2 = 0xaaaaaaaaaaaaaaaa#64 ∧ fs1.ctx3 = 0xaaaaaaaaaaaaaaaa#64 := by
      apply httpStep_ex hLen 0 rfl (rfl : fs0.pc = 0x14)
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
        UnivParserInst.byteLen, setUnivSlot, fs0, initUnivFrame, hop, evalCond_ne_sub, ↓reduceIte, true_and, and_true]
    obtain ⟨fs1, hr0, hpc1, hsctx1, hsio1, hslen1, hc0_1, hc1_1, hc2_1, hc3_1⟩ := h0
    have hlo_c : evalCond .ule (flagsOfSub 1#64 (BitVec.ofNat 64 input.length)) = decide (1 ≤ input.length) := by
      rw [evalCond_ule_sub, bv64_ofNat_ule (by decide) (by omega)]
    have hhi_c : evalCond .ule (flagsOfSub (BitVec.ofNat 64 input.length) 0x1000#64) = decide (input.length ≤ 4096) := by
      rw [evalCond_ule_sub, bv64_ofNat_ule (by omega) (by decide)]
    by_cases hLenOk : 1 ≤ input.length ∧ input.length ≤ 4096
    · obtain ⟨hLenLo, hLenHi⟩ := hLenOk
      have hloT : decide (1 ≤ input.length) = true := decide_eq_true hLenLo
      have hhiT : decide (input.length ≤ 4096) = true := decide_eq_true hLenHi
      have h1 : ∃ fs2, UnivReach .http op input fs1 fs2 ∧
          fs2.pc = 0x78 ∧ fs2.slots 0x128 = 0x10000#64 ∧ fs2.slots 0x18 = 0x20000#64 ∧
          fs2.slots 0x110 = BitVec.ofNat 64 input.length := by
        apply httpStep_ex hLen 1 rfl hpc1
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
          UnivParserInst.byteLen, evalAluOp, hpc1, hslen1, hlo_c, hhi_c, hloT, hhiT,
          setcc_clear_or_1, evalCond_eq_test, ↓reduceIte, hsctx1, hsio1]
      obtain ⟨fs2, hr1, hpc2, hsctx2, hsio2, hslen2⟩ := h1
      -- Block #2 @ 0x78: initialize all 14 Http1State + i slots to 0, land at 0xe1
      have h2 : ∃ fs3, UnivReach .http op input fs2 fs3 ∧
          UnivHttpInv input.length 0 http1InitState fs3 := by
        apply httpStep_ex hLen 2 rfl hpc2
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
          UnivParserInst.byteLen, setUnivSlot, hpc2, ↓reduceIte, true_and, and_true]
        exact ⟨rfl, by simp [setUnivSlot, hsctx2], by simp [setUnivSlot, hsio2],
          by simp [setUnivSlot, hslen2], by simp [setUnivSlot, http1InitState], by simp [setUnivSlot, http1InitState],
          by simp [setUnivSlot, http1InitState], by simp [setUnivSlot, http1InitState], by simp [setUnivSlot, http1InitState],
          by simp [setUnivSlot, http1InitState], by simp [setUnivSlot, http1InitState], by simp [setUnivSlot, http1InitState],
          by simp [setUnivSlot, http1InitState], by simp [setUnivSlot, http1InitState], by simp [setUnivSlot, http1InitState],
          by simp [setUnivSlot, http1InitState], by simp [setUnivSlot, http1InitState], by simp [setUnivSlot]⟩
      obtain ⟨fs3, hr2, hinv3⟩ := h2
      obtain ⟨fsLoop, hrLoop, hinvLoop⟩ :=
        http_byte_loop_run hLenLo hLenHi input.length fs3 (Nat.le_refl _) hinv3
      -- Exit outer loop: idx 3 @ 0xe1 jumps to 0xd13 (i == len)
      have h3exit : ∃ fsFin, UnivReach .http op input fsLoop fsFin ∧ fsFin.pc = 0xd13 ∧ fsFin.slots = fsLoop.slots := by
        apply httpStep_ex hLen 3 rfl hinvLoop.pc_eq
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
          UnivParserInst.byteLen, hinvLoop.slot_i, hinvLoop.slot_len, evalCond_uge_sub,
          Nat.le_refl, decide_true, ↓reduceIte, true_and, and_true]
      obtain ⟨fsFin, hrExit, hpcFin, hslotFin⟩ := h3exit
      let stEnd := http1RunLoop pkt input.length http1InitState
      have hwfEnd : UnivHttpStateWF input.length stEnd := http1RunLoop_wf pkt input.length
      obtain ⟨fsEnd, hrFin, hpcEnd, hraxEnd, hwordsEnd⟩ :=
        http_finalize_outputs hLenHi hwfEnd hpcFin (by rw [hslotFin]; exact hinvLoop.toSlots)
      have hlen_ok_b : (decide ((input.map UInt8.toNat).length < 1) ||
                        decide ((input.map UInt8.toNat).length > 4096)) = false := by
        rw [List.length_map]
        simp [show ¬(input.length < 1) by omega, show ¬(input.length > 4096) by omega]
      apply univReach_to_refines .http op input stack hLen
        ((((hr0.trans hr1).trans hr2).trans hrLoop).trans (hrExit.trans hrFin)) hpcEnd
      · rw [hraxEnd]
        unfold Parser.spec http1ReqParseSpec
        simp only [hopInt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlen_ok_b]
        simp only [List.length_map]; rfl
      · rw [hwordsEnd]
        unfold Parser.outputs http1ReqParseOutputs
        simp only [hopInt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlen_ok_b, expectedWords]
        simp only [List.length_map]; rfl
    · -- Out-of-range length: len = 0 or len = 4097 -> #1 jumps to #148 @ 0xe3b -> #149 @ 0xe49 -> 0xe50, canaries untouched!
      have hbad : input.length < 1 ∨ input.length > 4096 := by omega
      have hbadBool : (decide (1 ≤ input.length) && decide (input.length ≤ 4096)) = false := by
        rcases hbad with hlt | hgt
        · simp [show ¬(1 ≤ input.length) by omega]
        · simp [show ¬(input.length ≤ 4096) by omega]
      have h1 : ∃ fs148, UnivReach .http op input fs1 fs148 ∧
          fs148.pc = 0xe3b ∧ fs148.ctx0 = 0xaaaaaaaaaaaaaaaa#64 ∧ fs148.ctx1 = 0xaaaaaaaaaaaaaaaa#64 ∧
          fs148.ctx2 = 0xaaaaaaaaaaaaaaaa#64 ∧ fs148.ctx3 = 0xaaaaaaaaaaaaaaaa#64 := by
        apply httpStep_ex hLen 1 rfl hpc1
        cases ha : decide (1 ≤ input.length) <;> cases hb : decide (input.length ≤ 4096)
        · simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, hslen1, hlo_c, hhi_c, ha, hb,
            setcc_clear_or_0, evalCond_eq_test, Bool.false_eq_true, ↓reduceIte, hc0_1, hc1_1, hc2_1, hc3_1]
        · simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, hslen1, hlo_c, hhi_c, ha, hb,
            setcc_clear_or_0, setcc_clear_or_1, evalCond_eq_test, Bool.false_eq_true, ↓reduceIte, hc0_1, hc1_1, hc2_1, hc3_1]
        · simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
            UnivParserInst.byteLen, evalAluOp, hslen1, hlo_c, hhi_c, ha, hb,
            setcc_clear_or_0, setcc_clear_or_1, evalCond_eq_test, Bool.false_eq_true, ↓reduceIte, hc0_1, hc1_1, hc2_1, hc3_1]
        · simp [ha, hb] at hbadBool
      obtain ⟨fs148, hr1, hpc148, hc0_148, hc1_148, hc2_148, hc3_148⟩ := h1
      have h148 : ∃ fs149, UnivReach .http op input fs148 fs149 ∧
          fs149.pc = 0xe49 ∧ fs149.slots 0x118 = BitVec.ofInt 64 (-1) ∧
          fs149.ctx0 = 0xaaaaaaaaaaaaaaaa#64 ∧ fs149.ctx1 = 0xaaaaaaaaaaaaaaaa#64 ∧
          fs149.ctx2 = 0xaaaaaaaaaaaaaaaa#64 ∧ fs149.ctx3 = 0xaaaaaaaaaaaaaaaa#64 := by
        apply httpStep_ex hLen 148 rfl hpc148
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
          UnivParserInst.byteLen, setUnivSlot, hpc148, ↓reduceIte, hc0_148, hc1_148, hc2_148, hc3_148]
      obtain ⟨fs149, hr148, hpc149, hrc149, hc0_149, hc1_149, hc2_149, hc3_149⟩ := h148
      have h149 : ∃ fsEnd, UnivReach .http op input fs149 fsEnd ∧
          fsEnd.pc = 0xe50 ∧ fsEnd.regs.rax = BitVec.ofInt 64 (-1) ∧
          [fsEnd.ctx0, fsEnd.ctx1, fsEnd.ctx2, fsEnd.ctx3] = List.replicate 4 0xaaaaaaaaaaaaaaaa#64 := by
        apply httpStep_ex hLen 149 rfl hpc149
        simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen,
          hpc149, hrc149, hc0_149, hc1_149, hc2_149, hc3_149, ↓reduceIte, true_and, and_true]
      obtain ⟨fsEnd, hr149, hpcEnd, hraxEnd, hwordsEnd⟩ := h149
      have horTrue : (decide ((input.map UInt8.toNat).length < 1) ||
                      decide ((input.map UInt8.toNat).length > 4096)) = true := by
        rw [List.length_map]
        rcases hbad with hlt | hgt
        · simp [hlt]
        · simp [hgt]
      apply univReach_to_refines .http op input stack hLen (((hr0.trans hr1).trans hr148).trans hr149) hpcEnd
      · rw [hraxEnd]
        simp only [Parser.spec, http1ReqParseSpec, hopInt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, horTrue]
      · rw [hwordsEnd]
        simp only [Parser.outputs, http1ReqParseOutputs, hopInt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, horTrue, expectedWords]
  · -- Wrong opcode (op ≠ 1) -> #0 jumps to #149 @ 0xe49 -> 0xe50, returns -44, canaries untouched!
    have hopIntNe : op.toInt ≠ 1 := fun h => hop ((bv64_toInt_eq_one_iff op).mp h)
    have hopNeB : (op.toInt != 1) = true := bne_iff_ne.mpr hopIntNe
    have h0c : evalCond .ne (flagsOfSub op 1#64) = true := by
      rw [evalCond_ne_sub, beq_eq_false_iff_ne.mpr hop]; rfl
    have h0 : ∃ fs149, UnivReach .http op input fs0 fs149 ∧
        fs149.pc = 0xe49 ∧ fs149.slots 0x118 = BitVec.ofInt 64 (-44) ∧
        fs149.ctx0 = 0xaaaaaaaaaaaaaaaa#64 ∧ fs149.ctx1 = 0xaaaaaaaaaaaaaaaa#64 ∧
        fs149.ctx2 = 0xaaaaaaaaaaaaaaaa#64 ∧ fs149.ctx3 = 0xaaaaaaaaaaaaaaaa#64 := by
      apply httpStep_ex hLen 0 rfl (rfl : fs0.pc = 0x14)
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.get, UnivParserRegs.set,
        UnivParserInst.byteLen, setUnivSlot, fs0, initUnivFrame, h0c, ↓reduceIte, true_and, and_true]
    obtain ⟨fs149, hr0, hpc149, hrc149, hc0_149, hc1_149, hc2_149, hc3_149⟩ := h0
    have h149 : ∃ fsEnd, UnivReach .http op input fs149 fsEnd ∧
        fsEnd.pc = 0xe50 ∧ fsEnd.regs.rax = BitVec.ofInt 64 (-44) ∧
        [fsEnd.ctx0, fsEnd.ctx1, fsEnd.ctx2, fsEnd.ctx3] = List.replicate 4 0xaaaaaaaaaaaaaaaa#64 := by
      apply httpStep_ex hLen 149 rfl hpc149
      simp +decide only [runUnivBlock, fastStep, UnivParserRegs.set, UnivParserInst.byteLen,
        hpc149, hrc149, hc0_149, hc1_149, hc2_149, hc3_149, ↓reduceIte, true_and, and_true]
    obtain ⟨fsEnd, hr149, hpcEnd, hraxEnd, hwordsEnd⟩ := h149
    apply univReach_to_refines .http op input stack hLen (hr0.trans hr149) hpcEnd
    · rw [hraxEnd]
      simp only [Parser.spec, http1ReqParseSpec, hopNeB, ↓reduceIte, true_and, and_true]
    · rw [hwordsEnd]
      simp only [Parser.outputs, http1ReqParseOutputs, hopNeB, ↓reduceIte, expectedWords]

/-- **Combined Universal All-Input Parser Refinement:**
Discharges `NobleFullParserExecution.Universal p` for BOTH shipped parsers (`Parser.dns` and `Parser.http`). -/
theorem all_parsers_universal (p : Parser) : NobleFullParserExecution.Universal p := by
  cases p
  · exact http_universal
  · exact dns_universal

/-! ============================================================================
    SECTION 6: Native-Execution Fail-Closed Malformed-Input Rejection Theorems
               & Constructive Non-Vacuity Witnesses (Arbitrary `stack : Mem`)
    ============================================================================ -/

private theorem http1RunLoop_err_absorbing (bs : List Nat) :
    ∀ (k n : Nat) (st : Http1State),
      (http1RunLoop bs n st).err ≠ 0 →
      (http1RunLoop bs (n + k) st).err = (http1RunLoop bs n st).err
  | 0, _, _, _ => rfl
  | k + 1, n, st, herr => by
    have ih := http1RunLoop_err_absorbing bs k n st herr
    change (http1StepByte bs (http1RunLoop bs (n + k) st) (n + k)).err = _
    rw [http1_err_absorbing bs _ (n + k) (by rw [ih]; exact herr), ih]

private theorem dnsWalkNameFuel_err_absorbing (pkt : List Nat) :
    ∀ (k : Nat) (st : DnsNameState), st.err ≠ 0 → (dnsWalkNameFuel pkt k st).err = st.err
  | 0, _, _ => rfl
  | k + 1, st, herr => by
    unfold dnsWalkNameFuel
    have hs := dns_step_err_absorbing pkt st herr
    rw [dnsWalkNameFuel_err_absorbing pkt k (dnsNameStep pkt st) (by rw [hs]; exact herr), hs]

private theorem bv64_ofInt_ne_zero_of_range {e : Int} (hlo : -64 ≤ e) (hhi : e ≤ 0) (hne : e ≠ 0) :
    BitVec.ofInt 64 e ≠ 0#64 := by
  intro h
  have := bv64_ofInt_ne_zero hlo hhi hne
  rw [h] at this
  exact Bool.false_ne_true this.symm

/-- **Fail-Closed Native HTTP/1.1 Rejection (Wrong Opcode + Canary Preservation):**
For EVERY `op ≠ 1#64`, EVERY `input` (`len ≤ 4097`), and EVERY `stack : Mem`, native execution
of the exact `3,682`-byte HTTP/1.1 image halts, restores SysV ABI within `352` B stack, returns
`-44`, and leaves all four `0xaa..aa` output buffer canaries untouched. -/
theorem http_native_reject_bad_op_canary (op : BitVec 64) (hop : op ≠ 1#64)
    (input : List UInt8) (hLen : input.length ≤ 4097) (stack : Mem) :
    let i := entry op input
    ∃ n sf,
      Exec .http i.readable n (mkInitialRAState i Parser.http.stack stack) sf ∧
      sf.halted = true ∧
      returned sf i Parser.http.stack = true ∧
      sf.regs .rax = BitVec.ofInt 64 (-44) ∧
      words sf.mem = List.replicate 4 0xaaaaaaaaaaaaaaaa#64 := by
  obtain ⟨_, n, sf, _, hexec, hhalt, hret, hrax, hwords⟩ :=
    http_universal op input stack hLen
  have hopNe : (op.toInt != 1) = true :=
    bne_iff_ne.mpr (fun h => hop ((bv64_toInt_eq_one_iff op).mp h))
  refine ⟨n, sf, hexec, hhalt, hret, ?_, ?_⟩
  · simpa [Parser.spec, http1ReqParseSpec, hopNe] using hrax
  · simpa [Parser.outputs, http1ReqParseOutputs, hopNe, expectedWords] using hwords

/-- **Fail-Closed Native HTTP/1.1 Rejection (Out-of-Range Length + Canary Preservation):**
For EVERY `input` with `input.length = 0 ∨ input.length = 4097` and EVERY `stack : Mem`,
native execution returns `-1` and preserves all four `0xaa..aa` canaries untouched. -/
theorem http_native_reject_bad_len_canary (input : List UInt8)
    (hBad : input.length = 0 ∨ input.length = 4097) (stack : Mem) :
    let i := entry 1#64 input
    ∃ n sf,
      Exec .http i.readable n (mkInitialRAState i Parser.http.stack stack) sf ∧
      sf.halted = true ∧
      returned sf i Parser.http.stack = true ∧
      sf.regs .rax = BitVec.ofInt 64 (-1) ∧
      words sf.mem = List.replicate 4 0xaaaaaaaaaaaaaaaa#64 := by
  have hLen : input.length ≤ 4097 := by rcases hBad with h | h <;> omega
  obtain ⟨_, n, sf, _, hexec, hhalt, hret, hrax, hwords⟩ :=
    http_universal 1#64 input stack hLen
  have hbadB : (decide ((input.map UInt8.toNat).length < 1) ||
                decide ((input.map UInt8.toNat).length > 4096)) = true := by
    rw [List.length_map]; rcases hBad with h | h <;> simp [h]
  refine ⟨n, sf, hexec, hhalt, hret, ?_, ?_⟩
  · rw [hrax]; unfold Parser.spec http1ReqParseSpec; simp only [show (1#64 : BitVec 64).toInt = 1 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hbadB]
  · rw [hwords]; unfold Parser.outputs http1ReqParseOutputs; simp only [show (1#64 : BitVec 64).toInt = 1 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hbadB, expectedWords]

/-- **Universal Native HTTP/1.1 Anti-Smuggling Rejection (`CL + TE`):**
For EVERY bounded HTTP/1.1 input (`1 ≤ len ≤ 4096`) whose parsed state has both
`Content-Length` (`clCount ≥ 1`) and `Transfer-Encoding` (`teCount ≥ 1`), and EVERY
arbitrary `stack : Mem`, native execution of the `3,682`-byte image halts, restores ABI,
and NEVER returns `0` in `RAX`. -/
theorem http_native_reject_cl_te_smuggling (input : List UInt8)
    (hLo : 1 ≤ input.length) (hHi : input.length ≤ 4096) (stack : Mem)
    (hcl : (http1RunLoop (input.map UInt8.toNat) input.length http1InitState).clCount ≥ 1)
    (hte : (http1RunLoop (input.map UInt8.toNat) input.length http1InitState).teCount ≥ 1) :
    let i := entry 1#64 input
    ∃ n sf,
      Exec .http i.readable n (mkInitialRAState i Parser.http.stack stack) sf ∧
      sf.halted = true ∧
      returned sf i Parser.http.stack = true ∧
      sf.regs .rax ≠ 0#64 := by
  obtain ⟨_, n, sf, _, hexec, hhalt, hret, hrax, _⟩ :=
    http_universal 1#64 input stack (by omega)
  refine ⟨n, sf, hexec, hhalt, hret, ?_⟩
  rw [hrax]
  have hokB : (decide ((input.map UInt8.toNat).length < 1) ||
               decide ((input.map UInt8.toNat).length > 4096)) = false := by
    rw [List.length_map]; simp [show ¬(input.length < 1) by omega, show ¬(input.length > 4096) by omega]
  have hspec : Parser.http.spec (1#64 : BitVec 64).toInt (input.map UInt8.toNat) =
      http1Finalize (http1RunLoop (input.map UInt8.toNat) input.length http1InitState) := by
    unfold Parser.spec http1ReqParseSpec
    simp only [show (1#64 : BitVec 64).toInt = 1 from rfl, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, hokB]
    simp only [List.length_map]
  rw [hspec]
  have hne := http1_finalize_rejects_cl_te_smuggling _ hcl hte
  have hwf := http1RunLoop_wf (input.map UInt8.toNat) input.length
  have hrg : -8 ≤ http1Finalize (http1RunLoop (input.map UInt8.toNat) input.length http1InitState) ∧
             http1Finalize (http1RunLoop (input.map UInt8.toNat) input.length http1InitState) ≤ 0 := by
    have herr := hwf.err_range
    unfold http1Finalize; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  exact bv64_ofInt_ne_zero_of_range (by omega) hrg.2 hne

/-- **Universal Native HTTP/1.1 Duplicate `Content-Length` Rejection (`clCount ≥ 2`):** -/
theorem http_native_reject_dup_cl (input : List UInt8)
    (hLo : 1 ≤ input.length) (hHi : input.length ≤ 4096) (stack : Mem)
    (hdup : (http1RunLoop (input.map UInt8.toNat) input.length http1InitState).clCount ≥ 2) :
    let i := entry 1#64 input
    ∃ n sf,
      Exec .http i.readable n (mkInitialRAState i Parser.http.stack stack) sf ∧
      sf.halted = true ∧
      returned sf i Parser.http.stack = true ∧
      sf.regs .rax ≠ 0#64 := by
  obtain ⟨_, n, sf, _, hexec, hhalt, hret, hrax, _⟩ :=
    http_universal 1#64 input stack (by omega)
  refine ⟨n, sf, hexec, hhalt, hret, ?_⟩
  rw [hrax]
  have hokB : (decide ((input.map UInt8.toNat).length < 1) ||
               decide ((input.map UInt8.toNat).length > 4096)) = false := by
    rw [List.length_map]; simp [show ¬(input.length < 1) by omega, show ¬(input.length > 4096) by omega]
  have hspec : Parser.http.spec (1#64 : BitVec 64).toInt (input.map UInt8.toNat) =
      http1Finalize (http1RunLoop (input.map UInt8.toNat) input.length http1InitState) := by
    unfold Parser.spec http1ReqParseSpec
    simp only [show (1#64 : BitVec 64).toInt = 1 from rfl, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, hokB]
    simp only [List.length_map]
  rw [hspec]
  have hne := http1_finalize_rejects_dup_cl _ hdup
  have hwf := http1RunLoop_wf (input.map UInt8.toNat) input.length
  have hrg : -8 ≤ http1Finalize (http1RunLoop (input.map UInt8.toNat) input.length http1InitState) ∧
             http1Finalize (http1RunLoop (input.map UInt8.toNat) input.length http1InitState) ≤ 0 := by
    have herr := hwf.err_range
    unfold http1Finalize; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  exact bv64_ofInt_ne_zero_of_range (by omega) hrg.2 hne

/-- **Universal Native HTTP/1.1 Leading NUL Rejection:**
For EVERY bounded HTTP/1.1 input (`1 ≤ len ≤ 4096`) beginning with NUL (`0x00`) and EVERY
arbitrary `stack : Mem`, native execution returns `-3` in `RAX`. -/
theorem http_native_reject_leading_nul (input : List UInt8)
    (hLo : 1 ≤ input.length) (hHi : input.length ≤ 4096)
    (hnul : input.getD 0 0 = 0) (stack : Mem) :
    let i := entry 1#64 input
    ∃ n sf,
      Exec .http i.readable n (mkInitialRAState i Parser.http.stack stack) sf ∧
      sf.halted = true ∧
      returned sf i Parser.http.stack = true ∧
      sf.regs .rax = BitVec.ofInt 64 (-3) := by
  obtain ⟨_, n, sf, _, hexec, hhalt, hret, hrax, _⟩ :=
    http_universal 1#64 input stack (by omega)
  refine ⟨n, sf, hexec, hhalt, hret, ?_⟩
  rw [hrax]
  have hokB : (decide ((input.map UInt8.toNat).length < 1) ||
               decide ((input.map UInt8.toNat).length > 4096)) = false := by
    rw [List.length_map]; simp [show ¬(input.length < 1) by omega, show ¬(input.length > 4096) by omega]
  have h0 : (input.map UInt8.toNat).getD 0 0 = 0 := by
    rw [map_toNat_getD, hnul]; rfl
  have hstep1 : (http1RunLoop (input.map UInt8.toNat) 1 http1InitState).err = -3 :=
    http1_step_rejects_nul _ http1InitState 0 rfl rfl h0
  have herrN : (http1RunLoop (input.map UInt8.toNat) input.length http1InitState).err = -3 := by
    have hsplit : input.length = 1 + (input.length - 1) := by omega
    rw [hsplit, http1RunLoop_err_absorbing _ (input.length - 1) 1 http1InitState (by rw [hstep1]; decide), hstep1]
  have hfin : http1Finalize (http1RunLoop (input.map UInt8.toNat) input.length http1InitState) = -3 := by
    unfold http1Finalize; rw [herrN]; simp
  have hspec : Parser.http.spec (1#64 : BitVec 64).toInt (input.map UInt8.toNat) = -3 := by
    unfold Parser.spec http1ReqParseSpec
    simp only [show (1#64 : BitVec 64).toInt = 1 from rfl, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, hokB]
    simp only [List.length_map, hfin]
  rw [hspec]

/-- **Universal Native HTTP/1.1 Leading Bare-LF Rejection:**
For EVERY bounded HTTP/1.1 input (`1 ≤ len ≤ 4096`) beginning with LF (`0x0A`) and EVERY
arbitrary `stack : Mem`, native execution returns `-2` in `RAX`. -/
theorem http_native_reject_leading_bare_lf (input : List UInt8)
    (hLo : 1 ≤ input.length) (hHi : input.length ≤ 4096)
    (hlf : input.getD 0 0 = 10) (stack : Mem) :
    let i := entry 1#64 input
    ∃ n sf,
      Exec .http i.readable n (mkInitialRAState i Parser.http.stack stack) sf ∧
      sf.halted = true ∧
      returned sf i Parser.http.stack = true ∧
      sf.regs .rax = BitVec.ofInt 64 (-2) := by
  obtain ⟨_, n, sf, _, hexec, hhalt, hret, hrax, _⟩ :=
    http_universal 1#64 input stack (by omega)
  refine ⟨n, sf, hexec, hhalt, hret, ?_⟩
  rw [hrax]
  have hokB : (decide ((input.map UInt8.toNat).length < 1) ||
               decide ((input.map UInt8.toNat).length > 4096)) = false := by
    rw [List.length_map]; simp [show ¬(input.length < 1) by omega, show ¬(input.length > 4096) by omega]
  have h0 : (input.map UInt8.toNat).getD 0 0 = 10 := by
    rw [map_toNat_getD, hlf]; rfl
  have hstep1 : (http1RunLoop (input.map UInt8.toNat) 1 http1InitState).err = -2 :=
    http1_step_rejects_bare_lf _ http1InitState 0 rfl rfl rfl h0
  have herrN : (http1RunLoop (input.map UInt8.toNat) input.length http1InitState).err = -2 := by
    have hsplit : input.length = 1 + (input.length - 1) := by omega
    rw [hsplit, http1RunLoop_err_absorbing _ (input.length - 1) 1 http1InitState (by rw [hstep1]; decide), hstep1]
  have hfin : http1Finalize (http1RunLoop (input.map UInt8.toNat) input.length http1InitState) = -2 := by
    unfold http1Finalize; rw [herrN]; simp
  have hspec : Parser.http.spec (1#64 : BitVec 64).toInt (input.map UInt8.toNat) = -2 := by
    unfold Parser.spec http1ReqParseSpec
    simp only [show (1#64 : BitVec 64).toInt = 1 from rfl, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, hokB]
    simp only [List.length_map, hfin]
  rw [hspec]

/-- **Fail-Closed Native DNS Rejection (Wrong Opcode + Canary Preservation):** -/
theorem dns_native_reject_bad_op_canary (op : BitVec 64) (hop : op ≠ 1#64)
    (input : List UInt8) (hLen : input.length ≤ 4097) (stack : Mem) :
    let i := entry op input
    ∃ n sf,
      Exec .dns i.readable n (mkInitialRAState i Parser.dns.stack stack) sf ∧
      sf.halted = true ∧
      returned sf i Parser.dns.stack = true ∧
      sf.regs .rax = BitVec.ofInt 64 (-44) ∧
      words sf.mem = List.replicate 4 0xaaaaaaaaaaaaaaaa#64 := by
  obtain ⟨_, n, sf, _, hexec, hhalt, hret, hrax, hwords⟩ :=
    dns_universal op input stack hLen
  have hopNe : (op.toInt != 1) = true :=
    bne_iff_ne.mpr (fun h => hop ((bv64_toInt_eq_one_iff op).mp h))
  refine ⟨n, sf, hexec, hhalt, hret, ?_, ?_⟩
  · simpa [Parser.spec, dnsWireParseSpec, hopNe] using hrax
  · simpa [Parser.outputs, dnsWireParseOutputs, hopNe, expectedWords] using hwords

/-- **Fail-Closed Native DNS Rejection (Out-of-Range Length + Canary Preservation):** -/
theorem dns_native_reject_bad_len_canary (input : List UInt8)
    (hLen : input.length ≤ 4097) (hBad : input.length < 12 ∨ input.length > 512) (stack : Mem) :
    let i := entry 1#64 input
    ∃ n sf,
      Exec .dns i.readable n (mkInitialRAState i Parser.dns.stack stack) sf ∧
      sf.halted = true ∧
      returned sf i Parser.dns.stack = true ∧
      sf.regs .rax = BitVec.ofInt 64 (-1) ∧
      words sf.mem = List.replicate 4 0xaaaaaaaaaaaaaaaa#64 := by
  obtain ⟨_, n, sf, _, hexec, hhalt, hret, hrax, hwords⟩ :=
    dns_universal 1#64 input stack hLen
  have hbadB : (decide ((input.map UInt8.toNat).length < 12) ||
                decide ((input.map UInt8.toNat).length > 512)) = true := by
    rw [List.length_map]; rcases hBad with h | h <;> simp [h]
  refine ⟨n, sf, hexec, hhalt, hret, ?_, ?_⟩
  · rw [hrax]; unfold Parser.spec dnsWireParseSpec; simp only [show (1#64 : BitVec 64).toInt = 1 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hbadB]
  · rw [hwords]; unfold Parser.outputs dnsWireParseOutputs; simp only [show (1#64 : BitVec 64).toInt = 1 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hbadB, expectedWords]

/-- **Universal Native DNS Rejection (Record Count > 128):** -/
theorem dns_native_reject_too_many_records (input : List UInt8)
    (hLo : 12 ≤ input.length) (hHi : input.length ≤ 512) (stack : Mem)
    (hMany : ((input.map UInt8.toNat).getD 4 0 <<< 8 ||| (input.map UInt8.toNat).getD 5 0) +
             ((input.map UInt8.toNat).getD 6 0 <<< 8 ||| (input.map UInt8.toNat).getD 7 0) +
             ((input.map UInt8.toNat).getD 8 0 <<< 8 ||| (input.map UInt8.toNat).getD 9 0) +
             ((input.map UInt8.toNat).getD 10 0 <<< 8 ||| (input.map UInt8.toNat).getD 11 0) > 128) :
    let i := entry 1#64 input
    ∃ n sf,
      Exec .dns i.readable n (mkInitialRAState i Parser.dns.stack stack) sf ∧
      sf.halted = true ∧
      returned sf i Parser.dns.stack = true ∧
      sf.regs .rax = BitVec.ofInt 64 (-2) := by
  obtain ⟨_, n, sf, _, hexec, hhalt, hret, hrax, _⟩ :=
    dns_universal 1#64 input stack (by omega)
  have hokB : (decide ((input.map UInt8.toNat).length < 12) ||
               decide ((input.map UInt8.toNat).length > 512)) = false := by
    rw [List.length_map]; simp [show ¬(input.length < 12) by omega, show ¬(input.length > 512) by omega]
  refine ⟨n, sf, hexec, hhalt, hret, ?_⟩
  rw [hrax]
  unfold Parser.spec dnsWireParseSpec
  dsimp only
  simp only [show (1#64 : BitVec 64).toInt = 1 from rfl, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, hokB, hMany]

/-- **Universal Native DNS Rejection (Compression Self-Loop / Forward Pointer at First Name):**
For EVERY bounded DNS packet (`14 ≤ len ≤ 512`) declaring `1 ≤ totalRecs ≤ 128` whose first
label at offset 12 is a compression pointer (`tag &&& 0xC0 = 0xC0`) targeting `ptr ≥ 12`
(self-loop or forward jump), and EVERY arbitrary `stack : Mem`, native execution of the
`1,180`-byte image returns `-3` in `RAX`. -/
theorem dns_native_reject_first_name_self_or_forward_ptr (input : List UInt8)
    (hLo : 14 ≤ input.length) (hHi : input.length ≤ 512) (stack : Mem)
    (hRecsPos : 1 ≤ ((input.map UInt8.toNat).getD 4 0 <<< 8 ||| (input.map UInt8.toNat).getD 5 0) +
                    ((input.map UInt8.toNat).getD 6 0 <<< 8 ||| (input.map UInt8.toNat).getD 7 0) +
                    ((input.map UInt8.toNat).getD 8 0 <<< 8 ||| (input.map UInt8.toNat).getD 9 0) +
                    ((input.map UInt8.toNat).getD 10 0 <<< 8 ||| (input.map UInt8.toNat).getD 11 0))
    (hRecsLe : ((input.map UInt8.toNat).getD 4 0 <<< 8 ||| (input.map UInt8.toNat).getD 5 0) +
               ((input.map UInt8.toNat).getD 6 0 <<< 8 ||| (input.map UInt8.toNat).getD 7 0) +
               ((input.map UInt8.toNat).getD 8 0 <<< 8 ||| (input.map UInt8.toNat).getD 9 0) +
               ((input.map UInt8.toNat).getD 10 0 <<< 8 ||| (input.map UInt8.toNat).getD 11 0) ≤ 128)
    (hPtrTag : ((input.map UInt8.toNat).getD 12 0 &&& 0xC0) = 0xC0)
    (hBadPtr : ((((input.map UInt8.toNat).getD 12 0 &&& 0x3F) <<< 8) ||| (input.map UInt8.toNat).getD 13 0) ≥ 12) :
    let i := entry 1#64 input
    ∃ n sf,
      Exec .dns i.readable n (mkInitialRAState i Parser.dns.stack stack) sf ∧
      sf.halted = true ∧
      returned sf i Parser.dns.stack = true ∧
      sf.regs .rax = BitVec.ofInt 64 (-3) := by
  obtain ⟨_, n, sf, _, hexec, hhalt, hret, hrax, _⟩ :=
    dns_universal 1#64 input stack (by omega)
  have hokB : (decide ((input.map UInt8.toNat).length < 12) ||
               decide ((input.map UInt8.toNat).length > 512)) = false := by
    rw [List.length_map]; simp [show ¬(input.length < 12) by omega, show ¬(input.length > 512) by omega]
  let pkt := input.map UInt8.toNat
  let st0 : DnsNameState := { err := 0, cur := 12, nameLen := 0, jumped := false, wireEnd := 12, done := false }
  have hstep1 : (dnsNameStep pkt st0).err = -3 :=
    dns_rejects_self_or_forward_ptr pkt st0 rfl rfl (by dsimp only [pkt, st0]; rw [List.length_map]; omega) hPtrTag hBadPtr
  have hwalk : (dnsWalkNameFuel pkt 64 st0).err = -3 := by
    change (dnsWalkNameFuel pkt 63 (dnsNameStep pkt st0)).err = -3
    rw [dnsWalkNameFuel_err_absorbing pkt 63 _ (by rw [hstep1]; decide), hstep1]
  have hdec : (dnsDecodeName pkt 12).1 = -3 := by
    unfold dnsDecodeName; dsimp only
    have hwalk' : (dnsWalkNameFuel pkt 64 { err := 0, cur := 12, nameLen := 0, jumped := false, wireEnd := 12, done := false }).err = -3 := hwalk
    rw [hwalk']; simp
  refine ⟨n, sf, hexec, hhalt, hret, ?_⟩
  rw [hrax]
  unfold Parser.spec dnsWireParseSpec
  dsimp only
  simp only [show (1#64 : BitVec 64).toInt = 1 from rfl, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, hokB, show ¬(((input.map UInt8.toNat).getD 4 0 <<< 8 ||| (input.map UInt8.toNat).getD 5 0) +
      ((input.map UInt8.toNat).getD 6 0 <<< 8 ||| (input.map UInt8.toNat).getD 7 0) +
      ((input.map UInt8.toNat).getD 8 0 <<< 8 ||| (input.map UInt8.toNat).getD 9 0) +
      ((input.map UInt8.toNat).getD 10 0 <<< 8 ||| (input.map UInt8.toNat).getD 11 0) > 128) by omega]
  generalize htot : ((input.map UInt8.toNat).getD 4 0 <<< 8 ||| (input.map UInt8.toNat).getD 5 0) +
      ((input.map UInt8.toNat).getD 6 0 <<< 8 ||| (input.map UInt8.toNat).getD 7 0) +
      ((input.map UInt8.toNat).getD 8 0 <<< 8 ||| (input.map UInt8.toNat).getD 9 0) +
      ((input.map UInt8.toNat).getD 10 0 <<< 8 ||| (input.map UInt8.toNat).getD 11 0) = tot at hRecsPos
  cases tot with
  | zero => omega
  | succ rem =>
    unfold dnsParseRecords
    dsimp only
    rw [show (dnsDecodeName (input.map UInt8.toNat) 12).1 = -3 from hdec]
    rfl

/-- **Universal Native DNS Rejection (Reserved Label Tag `0x40..0xBF` / Label > 63 at First Name):** -/
theorem dns_native_reject_first_name_reserved_tag (input : List UInt8)
    (hLo : 13 ≤ input.length) (hHi : input.length ≤ 512) (stack : Mem)
    (hRecsPos : 1 ≤ ((input.map UInt8.toNat).getD 4 0 <<< 8 ||| (input.map UInt8.toNat).getD 5 0) +
                    ((input.map UInt8.toNat).getD 6 0 <<< 8 ||| (input.map UInt8.toNat).getD 7 0) +
                    ((input.map UInt8.toNat).getD 8 0 <<< 8 ||| (input.map UInt8.toNat).getD 9 0) +
                    ((input.map UInt8.toNat).getD 10 0 <<< 8 ||| (input.map UInt8.toNat).getD 11 0))
    (hRecsLe : ((input.map UInt8.toNat).getD 4 0 <<< 8 ||| (input.map UInt8.toNat).getD 5 0) +
               ((input.map UInt8.toNat).getD 6 0 <<< 8 ||| (input.map UInt8.toNat).getD 7 0) +
               ((input.map UInt8.toNat).getD 8 0 <<< 8 ||| (input.map UInt8.toNat).getD 9 0) +
               ((input.map UInt8.toNat).getD 10 0 <<< 8 ||| (input.map UInt8.toNat).getD 11 0) ≤ 128)
    (hTagLo : 64 ≤ (input.map UInt8.toNat).getD 12 0)
    (hTagHi : (input.map UInt8.toNat).getD 12 0 < 192) :
    let i := entry 1#64 input
    ∃ n sf,
      Exec .dns i.readable n (mkInitialRAState i Parser.dns.stack stack) sf ∧
      sf.halted = true ∧
      returned sf i Parser.dns.stack = true ∧
      sf.regs .rax = BitVec.ofInt 64 (-4) := by
  obtain ⟨_, n, sf, _, hexec, hhalt, hret, hrax, _⟩ :=
    dns_universal 1#64 input stack (by omega)
  have hokB : (decide ((input.map UInt8.toNat).length < 12) ||
               decide ((input.map UInt8.toNat).length > 512)) = false := by
    rw [List.length_map]; simp [show ¬(input.length < 12) by omega, show ¬(input.length > 512) by omega]
  let pkt := input.map UInt8.toNat
  let st0 : DnsNameState := { err := 0, cur := 12, nameLen := 0, jumped := false, wireEnd := 12, done := false }
  have hstep1 : (dnsNameStep pkt st0).err = -4 :=
    dns_rejects_label_gt_63 pkt st0 rfl rfl (by dsimp only [pkt, st0]; rw [List.length_map]; omega) hTagLo hTagHi
  have hwalk : (dnsWalkNameFuel pkt 64 st0).err = -4 := by
    change (dnsWalkNameFuel pkt 63 (dnsNameStep pkt st0)).err = -4
    rw [dnsWalkNameFuel_err_absorbing pkt 63 _ (by rw [hstep1]; decide), hstep1]
  have hdec : (dnsDecodeName pkt 12).1 = -4 := by
    unfold dnsDecodeName; dsimp only
    have hwalk' : (dnsWalkNameFuel pkt 64 { err := 0, cur := 12, nameLen := 0, jumped := false, wireEnd := 12, done := false }).err = -4 := hwalk
    rw [hwalk']; simp
  refine ⟨n, sf, hexec, hhalt, hret, ?_⟩
  rw [hrax]
  unfold Parser.spec dnsWireParseSpec
  dsimp only
  simp only [show (1#64 : BitVec 64).toInt = 1 from rfl, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, hokB, show ¬(((input.map UInt8.toNat).getD 4 0 <<< 8 ||| (input.map UInt8.toNat).getD 5 0) +
      ((input.map UInt8.toNat).getD 6 0 <<< 8 ||| (input.map UInt8.toNat).getD 7 0) +
      ((input.map UInt8.toNat).getD 8 0 <<< 8 ||| (input.map UInt8.toNat).getD 9 0) +
      ((input.map UInt8.toNat).getD 10 0 <<< 8 ||| (input.map UInt8.toNat).getD 11 0) > 128) by omega]
  generalize htot : ((input.map UInt8.toNat).getD 4 0 <<< 8 ||| (input.map UInt8.toNat).getD 5 0) +
      ((input.map UInt8.toNat).getD 6 0 <<< 8 ||| (input.map UInt8.toNat).getD 7 0) +
      ((input.map UInt8.toNat).getD 8 0 <<< 8 ||| (input.map UInt8.toNat).getD 9 0) +
      ((input.map UInt8.toNat).getD 10 0 <<< 8 ||| (input.map UInt8.toNat).getD 11 0) = tot at hRecsPos
  cases tot with
  | zero => omega
  | succ rem =>
    unfold dnsParseRecords
    dsimp only
    rw [show (dnsDecodeName (input.map UInt8.toNat) 12).1 = -4 from hdec]
    rfl

/-! ### Constructive Non-Vacuity Witnesses (Arbitrary Caller Stack `stack : Mem`) -/

private def univHttpValidGetInput : List UInt8 := http1OkReqBytes.map UInt8.ofNat
private def univHttpClTeInput : List UInt8 := http1ClTeBytes.map UInt8.ofNat
private def univDnsValidQueryInput : List UInt8 := dnsValidQueryPkt.map UInt8.ofNat
private def univDnsSelfLoopInput : List UInt8 := dnsSelfLoopPkt.map UInt8.ofNat

/-- Constructive non-vacuity witness: valid HTTP/1.1 GET request accepted (`RAX = 0`,
exact 4 output words `[0, 0, 0, 47]`) over ANY arbitrary `stack : Mem`. -/
theorem http_universal_witness_valid_get (stack : Mem) :
    let i := entry 1#64 univHttpValidGetInput
    ∃ n sf,
      Exec .http i.readable n (mkInitialRAState i Parser.http.stack stack) sf ∧
      sf.halted = true ∧
      returned sf i Parser.http.stack = true ∧
      sf.regs .rax = 0#64 ∧
      words sf.mem = [0#64, 0#64, 0#64, 47#64] := by
  obtain ⟨_, n, sf, _, hexec, hhalt, hret, hrax, hwords⟩ :=
    http_universal 1#64 univHttpValidGetInput stack (by decide)
  exact ⟨n, sf, hexec, hhalt, hret,
    hrax.trans (by decide), hwords.trans (by decide)⟩

/-- Constructive non-vacuity witness: hostile HTTP/1.1 `CL+TE` request smuggling rejected
(`RAX = -7`, `clCount = 1`, `teCount = 1`) over ANY arbitrary `stack : Mem`. -/
theorem http_universal_witness_reject_cl_te (stack : Mem) :
    let i := entry 1#64 univHttpClTeInput
    ∃ n sf,
      Exec .http i.readable n (mkInitialRAState i Parser.http.stack stack) sf ∧
      sf.halted = true ∧
      returned sf i Parser.http.stack = true ∧
      sf.regs .rax = BitVec.ofInt 64 (-7) ∧
      words sf.mem = [BitVec.ofInt 64 (-7), 1#64, 1#64, 66#64] := by
  obtain ⟨_, n, sf, _, hexec, hhalt, hret, hrax, hwords⟩ :=
    http_universal 1#64 univHttpClTeInput stack (by decide)
  exact ⟨n, sf, hexec, hhalt, hret,
    hrax.trans (by decide), hwords.trans (by decide)⟩

/-- Constructive non-vacuity witness: valid RFC 1035 DNS A-record query accepted (`RAX = 0`,
`qdCount = 1`, `totalRrs = 0`, `wireEnd = 29`) over ANY arbitrary `stack : Mem`. -/
theorem dns_universal_witness_valid_query (stack : Mem) :
    let i := entry 1#64 univDnsValidQueryInput
    ∃ n sf,
      Exec .dns i.readable n (mkInitialRAState i Parser.dns.stack stack) sf ∧
      sf.halted = true ∧
      returned sf i Parser.dns.stack = true ∧
      sf.regs .rax = 0#64 ∧
      words sf.mem = [0#64, 1#64, 0#64, 29#64] := by
  obtain ⟨_, n, sf, _, hexec, hhalt, hret, hrax, hwords⟩ :=
    dns_universal 1#64 univDnsValidQueryInput stack (by decide)
  exact ⟨n, sf, hexec, hhalt, hret,
    hrax.trans (by decide), hwords.trans (by decide)⟩

/-- Constructive non-vacuity witness: hostile RFC 1035 DNS self-loop compression pointer
(`0xC0 0x0C`) rejected (`RAX = -3`, `qdCount = 1`, `totalRrs = 0`, `off = 12`) over ANY `stack : Mem`. -/
theorem dns_universal_witness_reject_self_loop (stack : Mem) :
    let i := entry 1#64 univDnsSelfLoopInput
    ∃ n sf,
      Exec .dns i.readable n (mkInitialRAState i Parser.dns.stack stack) sf ∧
      sf.halted = true ∧
      returned sf i Parser.dns.stack = true ∧
      sf.regs .rax = BitVec.ofInt 64 (-3) ∧
      words sf.mem = [BitVec.ofInt 64 (-3), 1#64, 0#64, 12#64] := by
  obtain ⟨_, n, sf, _, hexec, hhalt, hret, hrax, hwords⟩ :=
    dns_universal 1#64 univDnsSelfLoopInput stack (by decide)
  exact ⟨n, sf, hexec, hhalt, hret,
    hrax.trans (by decide), hwords.trans (by decide)⟩

end NobleFullParserUniversal
