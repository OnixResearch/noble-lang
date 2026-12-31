import NobleFullParserUniversalRelocProof

/-!
# NobleFullParserSymbolicStepProof — Direct Symbolic-Pointer `RelocatableLayout` Machine-Byte Stepping

Discharges the open boundary in `docs/SCOPE_CARD.md §4.10` for BOTH verbatim shipped x86-64
protocol parsers (`http1ShippedBytes` `2,831 B` / `256 B` stack and `dnsShippedBytes` `1,180 B` /
`160 B` stack):

1. **Direct Symbolic-Pointer `RALinkedState` Stepping Semantics (`stepReloc`, `ExecReloc`):**
   - Generalizes `NobleFullParserExecution.step` / `Exec` directly over arbitrary writable/readable
     ranges `(relocReadable lay inLen, relocWritable lay)` and arbitrary initial state
     `mkRelocInitState lay op inLen` (`rdi = lay.outPtr`, `rsi = lay.inPtr`, `rsp = lay.rsp0`,
     arbitrary `lay.initRegs`, arbitrary `lay.initFlags`, arbitrary `lay.mem0`).
   - Proves `stepReloc_canonical_eq`: at canonical `writable = [(0x10000, 32)]`, `stepReloc` is
     definitionally identical to `NobleFullParserExecution.step`!
2. **Kernel-Checked Static Pointer-Provenance & Small-Index Verifier (`verifyParserRelocAll`):**
   - Verified `= true` by `decide +kernel` over the verbatim machine-byte streams of BOTH
     `http1ShippedBytes` (`637` decoded instructions) AND `dnsShippedBytes` (`287` decoded
     instructions):
     - Exact 10-instruction System V prologue + pointer spills (`outSlot`, `inSlot`),
     - Complete body pointer-provenance, definite-assignment, and `< 4096` masked-index
       fixpoint across all `619` HTTP and `269` DNS body/epilogue PCs,
     - Exact 13-instruction straight-line 4-word output-store block (`[rdi+0/8/16/24]`) jumping
       directly to the 9-instruction System V epilogue + `ret`.
3. **Direct Symbolic-Pointer Step-by-Step Simulation & Universal Relocation Theorems:**
   - `exec_lifts_to_execReloc`: proves by induction on step count `n` that EVERY single execution
     step of `NobleFullParserExecution.Exec` simulates step-for-step into `ExecReloc` under ANY
     arbitrary disjoint `ValidRelocatablePre lay input.length p.stack input`.
   - `http_symbolic_reloc_exec_universal` & `dns_symbolic_reloc_exec_universal` &
     `all_parsers_symbolic_reloc_exec_universal`: directly lift
     `NobleFullParserUniversal.http_universal` and `dns_universal` to direct symbolic-pointer
     `ExecReloc` execution on `RALinkedState` across ALL `op : BitVec 64`, ALL `input : List UInt8`
     (`input.length ≤ 4097`), and ALL arbitrary disjoint `RelocatableLayout`s — proving exact `RAX`,
     exact 4 output words at `lay.outPtr + 0/8/16/24` (or untouched `lay.mem0` on `none`), full
     6-register System V callee-saved restoration, `retPc = lay.retAddr`, `rsp = lay.rsp0 + 8`,
     `stackDepth = 0`, `peakStack ≤ p.stack`, exact step-count correspondence with
     `NobleFullParserExecution.Exec`, and strict `memFramePreserved lay.mem0 sFin.mem (writableRangesOf lay p.stack)`.
4. **High-Address Non-Vacuity Witnesses & Non-Overlap / Aliasing Negative Control:**
   - `symbolic_reloc_high_addr_witnesses`: instantiates both universal symbolic-stepping theorems at
     high 64-bit addresses (`0x7fff10000000` / `0x7fff20000000` / `0x7fff80000008`, `0x55` fill).
   - `neg_aliased_out_in_corrupts_input_during_symbolic_step`: proves that violating `outInDisj`
     (`lay.outPtr = lay.inPtr`) causes `stepReloc` on `dnsShippedBytes`'s output store at PC `1106`
     to overwrite the caller's input bytes at `lay.inPtr`, breaking input isolation.

Pure Lean 4.35 (`0 sorry`, `0 admit`, `0 axiom`, `0 partial`, `0 native_decide`, `0 bv_decide`,
`#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option autoImplicit false

namespace NobleFullParserSymbolicStepProof

open NobleBaseDefs (Mem MemRange inRange inRangeB memFramePreserved readU8 readU64 writeU8 writeU8Bv writeU64)
open NobleMemSem (inAnyRangeSpanB inRangeSpanB)
open X86_64RegAllocSem (
  Gpr RegFile X86Flags CondCode AluOp ShiftOp X86Inst
  updateReg updateReg_eq updateReg_ne readMem64Le writeMem64Le
  readMem64Le_writeMem64Le_eq writeMem64Le_outside readMem64Le_writeMem64Le_disjoint
  readMem64Le_congr evalAluOp evalShiftOp evalCond flagsOfSub flagsOfTest leBytesToU32 applyRel32)
open X86_64RegAllocLinkedSem (
  LinkedX86Inst SubWidth RALinkedState mkInitialRAState decodeLinkedAt decodeLinkedPrefix
  decodeSibIdx stepRANonCall readMem64Le_eq_readU64 writeMem64Le_eq_writeU64)
open NobleFullParserExecution (Parser entry writable words expectedWords returned step Exec Refines sx8)
open NobleFullParserUniversal (all_parsers_universal http_universal dns_universal)
open NobleFullParserRelocatable (
  PicReg PicFlags isCalleeSavedReg RelocatableLayout
  outRangeOf inRangeOf stackRangeOf writableRangesOf ValidRelocatablePre)
open NobleFullParserRefinement (
  ParserOutputs http1ReqParseOutputs dnsWireParseOutputs
  http1ShippedBytes dnsShippedBytes http1OkReqBytes dnsHeaderOnlyPkt)
open NobleFullParserUniversalRelocProof (
  parserToShippedKind parserToShippedKind_stack)

/-! ============================================================================
    SECTION 1: Direct Symbolic-Pointer `RALinkedState` Stepping Semantics
    ============================================================================ -/

/-- Map `X86_64RegAllocSem.Gpr` to `NobleFullParserRelocatable.PicReg`. -/
def gprToPicReg : Gpr → PicReg
  | .rax => .rax | .rbx => .rbx | .rcx => .rcx | .rdx => .rdx
  | .rsi => .rsi | .rdi => .rdi | .rbp => .rbp | .rsp => .rsp
  | .r8  => .r8  | .r9  => .r9  | .r10 => .r10 | .r11 => .r11
  | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

/-- Map `NobleFullParserRelocatable.PicReg` back to `X86_64RegAllocSem.Gpr`. -/
def picRegToGpr : PicReg → Gpr
  | .rax => .rax | .rbx => .rbx | .rcx => .rcx | .rdx => .rdx
  | .rsi => .rsi | .rdi => .rdi | .rbp => .rbp | .rsp => .rsp
  | .r8  => .r8  | .r9  => .r9  | .r10 => .r10 | .r11 => .r11
  | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

theorem gprToPicReg_picRegToGpr (r : PicReg) : gprToPicReg (picRegToGpr r) = r := by
  cases r <;> rfl

/-- Symbolic writable output range `[lay.outPtr, lay.outPtr + 32)`. -/
def relocWritable (lay : RelocatableLayout) : List MemRange :=
  [outRangeOf lay]

/-- Symbolic readable ranges: input buffer `[lay.inPtr, lay.inPtr + inLen)` plus output buffer. -/
def relocReadable (lay : RelocatableLayout) (inLen : Nat) : List MemRange :=
  inRangeOf lay inLen :: relocWritable lay

/-- Initial `RALinkedState` directly instantiated at arbitrary symbolic `RelocatableLayout`
    (`rdi = lay.outPtr`, `rsi = lay.inPtr`, `rdx = op`, `rcx = inLen`, `rsp = lay.rsp0`,
    arbitrary `lay.initRegs`, arbitrary `lay.initFlags`, arbitrary `lay.mem0`). -/
def mkRelocInitState (lay : RelocatableLayout) (op : BitVec 64) (inLen : Nat) : RALinkedState where
  regs := fun r =>
    match r with
    | .rdi => lay.outPtr
    | .rsi => lay.inPtr
    | .rdx => op
    | .rcx => BitVec.ofNat 64 inLen
    | .rsp => lay.rsp0
    | other => lay.initRegs (gprToPicReg other)
  flags := { zf := lay.initFlags.zf, cf := lay.initFlags.cf,
             sf := lay.initFlags.sf, of_ := lay.initFlags.of }
  mem        := lay.mem0
  pc         := 0
  halted     := false
  retPc      := 0#64
  stackDepth := 0
  peakStack  := 0
  callCount  := 0

/-- Decoded extension instructions used by the shipped HTTP/1.1 & DNS parser binaries,
    matching `NobleFullParserExecution.extension` 1-to-1. -/
inductive ExtInst where
  | cmpRbp8      (disp imm : UInt8) (len : Nat)
  | cmpRbp32_8   (disp : BitVec 32) (imm : UInt8) (len : Nat)
  | cmpRbp32_32  (disp imm : BitVec 32) (len : Nat)
  | loadU8Sib    (dst base idx : Gpr) (len : Nat)
  | loadU8RdiDisp (dst : Gpr) (disp : UInt8) (len : Nat)
  | storeRdi     (disp : BitVec 64) (len : Nat)
  deriving DecidableEq, Repr

/-- Exact prefix decoder for `NobleFullParserExecution.extension`. -/
def decodeExtPrefix (bs : List UInt8) : Option ExtInst :=
  match bs with
  | 0x48 :: 0x83 :: 0x7d :: d :: v :: _ => some (.cmpRbp8 d v 5)
  | 0x48 :: 0x83 :: 0xbd :: a :: b :: c :: d :: v :: _ =>
      some (.cmpRbp32_8 (leBytesToU32 a b c d) v 8)
  | 0x48 :: 0x81 :: 0xbd :: a :: b :: c :: d :: i :: j :: k :: l :: _ =>
      some (.cmpRbp32_32 (leBytesToU32 a b c d) (leBytesToU32 i j k l) 11)
  | 0x0f :: 0xb6 :: modrm :: sib :: tail =>
      if sib >>> 6 == 0 then
        match decodeSibIdx false false false (modrm :: sib :: tail) with
        | some (dst, base, idx, len) => some (.loadU8Sib dst base idx (2 + len))
        | none => none
      else none
  | 0x44 :: 0x0f :: 0xb6 :: modrm :: d :: _ =>
      if modrm &&& 0xc7 == 0x47 then
        match Gpr.ofExtLow3 true ((modrm >>> 3) &&& 7) with
        | some dst => some (.loadU8RdiDisp dst d 5)
        | none => none
      else none
  | 0x48 :: 0x89 :: 0x07 :: _ => some (.storeRdi 0#64 3)
  | 0x48 :: 0x89 :: 0x47 :: d :: _ => some (.storeRdi (sx8 d) 4)
  | _ => none

/-- Execute a decoded extension instruction with symbolic readable/writable ranges `(rr, wr)`. -/
def stepExtReloc (rr wr : List MemRange) (ei : ExtInst) (s : RALinkedState) : Option RALinkedState :=
  match ei with
  | .cmpRbp8 d v len =>
      let addr := s.regs .rbp + sx8 d
      if inAnyRangeSpanB addr 8 [(s.regs .rsp, BitVec.ofNat 64 s.stackDepth)] then
        some { s with flags := flagsOfSub (readMem64Le s.mem addr) (sx8 v), pc := s.pc + len }
      else none
  | .cmpRbp32_8 disp v len =>
      let addr := s.regs .rbp + disp.signExtend 64
      if inAnyRangeSpanB addr 8 [(s.regs .rsp, BitVec.ofNat 64 s.stackDepth)] then
        some { s with flags := flagsOfSub (readMem64Le s.mem addr) (sx8 v), pc := s.pc + len }
      else none
  | .cmpRbp32_32 disp imm len =>
      let addr := s.regs .rbp + disp.signExtend 64
      if inAnyRangeSpanB addr 8 [(s.regs .rsp, BitVec.ofNat 64 s.stackDepth)] then
        some { s with flags := flagsOfSub (readMem64Le s.mem addr) (imm.signExtend 64), pc := s.pc + len }
      else none
  | .loadU8Sib dst base idx len =>
      stepRANonCall rr wr (.loadMemSub .u8 dst base idx) s (s.pc + len)
  | .loadU8RdiDisp dst d len =>
      let addr := s.regs .rdi + sx8 d
      if inAnyRangeSpanB addr 1 rr then
        some { s with regs := updateReg s.regs dst ((s.mem addr).toBitVec.zeroExtend 64), pc := s.pc + len }
      else none
  | .storeRdi disp len =>
      let addr := s.regs .rdi + disp
      if inAnyRangeSpanB addr 8 wr then
        some { s with mem := writeMem64Le s.mem addr (s.regs .rax), pc := s.pc + len }
      else none

/-- Symbolic-pointer extension step identical to `NobleFullParserExecution.extension`
    but parameterized by arbitrary writable ranges `wr` instead of hardcoded `[(0x10000, 32)]`. -/
def extensionReloc (bs : List UInt8) (rr wr : List MemRange) (s : RALinkedState) : Option RALinkedState :=
  match decodeExtPrefix bs with
  | some ei => stepExtReloc rr wr ei s
  | none    => none

/-- Direct symbolic-pointer single-instruction step over `p.code` on `RALinkedState`. -/
def stepReloc (p : Parser) (rr wr : List MemRange) (s : RALinkedState) : Option RALinkedState :=
  match decodeLinkedAt p.code s.pc with
  | some (inst, next) => stepRANonCall rr wr inst s next
  | none              => extensionReloc (p.code.drop s.pc) rr wr s

/-- Exact equivalence: at canonical `writable = [(0x10000, 32)]`, `extensionReloc` equals
    `NobleFullParserExecution.extension`! -/
theorem extensionReloc_canonical_eq (bs : List UInt8) (rr : List MemRange) (s : RALinkedState) :
    extensionReloc bs rr writable s = NobleFullParserExecution.extension bs rr s := by
  unfold extensionReloc decodeExtPrefix NobleFullParserExecution.extension
  cases bs with
  | nil => rfl
  | cons b0 t0 =>
      by_cases h0 : b0 = 0x48
      · subst h0
        cases t0 with
        | nil => rfl
        | cons b1 t1 =>
            by_cases h1 : b1 = 0x83
            · subst h1
              cases t1 with
              | nil => rfl
              | cons b2 t2 =>
                  by_cases h2 : b2 = 0x7d
                  · subst h2; cases t2 with | nil => rfl | cons d t3 => cases t3 with | nil => rfl | cons v t4 => rfl
                  · by_cases h2' : b2 = 0xbd
                    · subst h2'
                      cases t2 with | nil => rfl | cons a t3 =>
                      cases t3 with | nil => rfl | cons b t4 =>
                      cases t4 with | nil => rfl | cons c t5 =>
                      cases t5 with | nil => rfl | cons d t6 =>
                      cases t6 with | nil => rfl | cons v t7 => rfl
                    · simp [h2, h2']
            · by_cases h1' : b1 = 0x81
              · subst h1'
                cases t1 with | nil => rfl | cons b2 t2 =>
                by_cases h2 : b2 = 0xbd
                · subst h2
                  cases t2 with | nil => rfl | cons a t3 =>
                  cases t3 with | nil => rfl | cons b t4 =>
                  cases t4 with | nil => rfl | cons c t5 =>
                  cases t5 with | nil => rfl | cons d t6 =>
                  cases t6 with | nil => rfl | cons i t7 =>
                  cases t7 with | nil => rfl | cons j t8 =>
                  cases t8 with | nil => rfl | cons k t9 =>
                  cases t9 with | nil => rfl | cons l t10 => rfl
                · simp [h2]
              · by_cases h1'' : b1 = 0x89
                · subst h1''
                  cases t1 with | nil => rfl | cons b2 t2 =>
                  by_cases h2 : b2 = 0x07
                  · subst h2; rfl
                  · by_cases h2' : b2 = 0x47
                    · subst h2'; cases t2 with | nil => rfl | cons d t3 => rfl
                    · simp [h2, h2']
                · simp [h1, h1', h1'']
      · by_cases h0' : b0 = 0x0f
        · subst h0'
          cases t0 with | nil => rfl | cons b1 t1 =>
          by_cases h1 : b1 = 0xb6
          · subst h1
            cases t1 with | nil => rfl | cons modrm t2 =>
            cases t2 with | nil => rfl | cons sib tail =>
            by_cases hsib : sib >>> 6 = 0
            · simp only [hsib, beq_self_eq_true, ↓reduceIte, guard, Pure.pure, Bind.bind, Option.bind]
              cases hdec : decodeSibIdx false false false (modrm :: sib :: tail) with
              | none => rfl
              | some res =>
                  rcases res with ⟨dst, base, idx, len⟩
                  dsimp only [stepExtReloc]
                  rw [Nat.add_assoc]
            · simp only [beq_false_of_ne hsib, Bool.false_eq_true, ↓reduceIte, guard,
                Alternative.failure, Bind.bind, Option.bind]
          · simp [h1]
        · by_cases h0'' : b0 = 0x44
          · subst h0''
            cases t0 with | nil => rfl | cons b1 t1 =>
            by_cases h1 : b1 = 0x0f
            · subst h1
              cases t1 with | nil => rfl | cons b2 t2 =>
              by_cases h2 : b2 = 0xb6
              · subst h2
                cases t2 with | nil => rfl | cons modrm t3 =>
                cases t3 with | nil => rfl | cons d t4 =>
                by_cases hm : modrm &&& 0xc7 = 0x47
                · simp only [hm, beq_self_eq_true, ↓reduceIte, guard, Pure.pure, Bind.bind, Option.bind]
                  cases hg : Gpr.ofExtLow3 true ((modrm >>> 3) &&& 7) with
                  | none => rfl
                  | some dst =>
                      dsimp only [stepExtReloc]
                      cases hIn : inAnyRangeSpanB (s.regs .rdi + sx8 d) 1 rr <;>
                        simp [Alternative.failure]
                · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte, guard,
                    Alternative.failure, Bind.bind, Option.bind]
              · simp [h2]
            · simp [h1]
          · simp [h0, h0', h0'']

/-- Exact equivalence: at canonical `writable`, `stepReloc` equals `NobleFullParserExecution.step`! -/
theorem stepReloc_canonical_eq (p : Parser) (rr : List MemRange) (s : RALinkedState) :
    stepReloc p rr writable s = step p rr s := by
  unfold stepReloc step
  cases decodeLinkedAt p.code s.pc with
  | some pair => rfl
  | none      => exact extensionReloc_canonical_eq (p.code.drop s.pc) rr s

/-- Direct multi-step symbolic-pointer machine execution over `RALinkedState`. -/
inductive ExecReloc (p : Parser) (rr wr : List MemRange) :
    Nat → RALinkedState → RALinkedState → Prop where
  | ret {s : RALinkedState} :
      s.halted = true → ExecReloc p rr wr 0 s s
  | cons {s t u : RALinkedState} {n : Nat} :
      s.halted = false → stepReloc p rr wr s = some t →
      ExecReloc p rr wr n t u → ExecReloc p rr wr (n + 1) s u

/-- Read the 4 × 64-bit output words directly at arbitrary symbolic `outPtr + 0/8/16/24`. -/
def wordsAt (m : Mem) (outPtr : BitVec 64) : List (BitVec 64) :=
  [readMem64Le m (outPtr + 0#64), readMem64Le m (outPtr + 8#64),
   readMem64Le m (outPtr + 16#64), readMem64Le m (outPtr + 24#64)]

/-! ============================================================================
    SECTION 2: Static Pointer-Provenance & Small-Index Verifier
    ============================================================================ -/

def gprIdx : Gpr → Nat
  | .rax => 0  | .rbx => 1  | .rcx => 2  | .rdx => 3
  | .rsi => 4  | .rdi => 5  | .rbp => 6  | .rsp => 7
  | .r8  => 8  | .r9  => 9  | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

def isScalarBodyReg (r : Gpr) : Bool :=
  match r with
  | .rdi | .rsi | .rbp | .rsp => false
  | _ => true

inductive RdiTag where
  | none | outPtr | inPtr
  deriving DecidableEq, Repr

structure AbsState where
  regMask   : Nat
  smallMask : Nat
  slotSmall : Nat
  flagsOk   : Bool
  raxLoOk   : Bool
  rdiTag    : RdiTag
  deriving DecidableEq, Repr

def AbsState.hasReg (a : AbsState) (r : Gpr) : Bool :=
  isScalarBodyReg r && (((a.regMask >>> gprIdx r) &&& 1) == 1)

def AbsState.isSmall (a : AbsState) (r : Gpr) : Bool :=
  isScalarBodyReg r && (((a.smallMask >>> gprIdx r) &&& 1) == 1)

def AbsState.isSlotSmall (a : AbsState) (off : Nat) : Bool :=
  ((a.slotSmall >>> (off / 8)) &&& 1) == 1

def AbsState.setReg (a : AbsState) (r : Gpr) (sm : Bool) : AbsState :=
  let bit := 1 <<< gprIdx r
  { a with
    regMask   := a.regMask ||| bit
    smallMask := if sm then a.smallMask ||| bit else a.smallMask &&& (0xffff - bit)
    raxLoOk   := if r == .rax then true else a.raxLoOk }

def AbsState.setSlotSmall (a : AbsState) (off : Nat) (sm : Bool) : AbsState :=
  let bit := 1 <<< (off / 8)
  { a with slotSmall := if sm then a.slotSmall ||| bit else a.slotSmall &&& (0xffffffff - bit) }

/-- Abstract subsumption `a ≤ b`: `b` is at least as weak as `a` (safe to merge `a` into `b`). -/
def absLe (a b : AbsState) : Bool :=
  ((a.regMask &&& b.regMask) == b.regMask) &&
  ((a.smallMask &&& b.smallMask) == b.smallMask) &&
  ((a.slotSmall &&& b.slotSmall) == b.slotSmall) &&
  (!b.flagsOk || a.flagsOk) &&
  (!b.raxLoOk || a.raxLoOk) &&
  (b.rdiTag == .none || a.rdiTag == b.rdiTag)

structure ParserRelocCfg where
  frameSize     : Nat
  outSlot       : Nat
  inSlot        : Nat
  retSlot       : Nat
  w1Slot        : Nat
  w2Slot        : Nat
  w3Slot        : Nat
  bodyStart     : Nat
  outBlockStart : Nat
  epiStart      : Nat
  deriving DecidableEq, Repr

def dnsRelocCfg : ParserRelocCfg where
  frameSize     := 112
  outSlot       := 96
  inSlot        := 8
  retSlot       := 88
  w1Slot        := 72
  w2Slot        := 104
  w3Slot        := 56
  bodyStart     := 25
  outBlockStart := 1098
  epiStart      := 1161

def httpRelocCfg : ParserRelocCfg where
  frameSize     := 208
  outSlot       := 208
  inSlot        := 24
  retSlot       := 192
  w1Slot        := 160
  w2Slot        := 168
  w3Slot        := 200
  bodyStart     := 31
  outBlockStart := 2716
  epiStart      := 2806

def parserRelocCfg : Parser → ParserRelocCfg
  | .http => httpRelocCfg
  | .dns  => dnsRelocCfg

def validScalarSlot (cfg : ParserRelocCfg) (d : Nat) : Bool :=
  decide (8 ≤ d ∧ d ≤ cfg.frameSize ∧ d % 8 = 0 ∧ d ≠ cfg.outSlot ∧ d ≠ cfg.inSlot)

inductive AbsTree where
  | leaf
  | node (pc : Nat) (st : AbsState) (l r : AbsTree)
  deriving DecidableEq, Repr

def lookupTree : AbsTree → Nat → Option AbsState
  | .leaf, _ => none
  | .node k v l r, tgt =>
      if tgt < k then lookupTree l tgt
      else if k < tgt then lookupTree r tgt
      else some v

def checkTarget (tree : AbsTree) (tgt : Nat) (st : AbsState) : Bool :=
  match lookupTree tree tgt with
  | none     => false
  | some dst => absLe st dst

/-- Check a single body instruction at `(pc, abs)` with byte suffix `cs = p.code.drop pc`. -/
def checkBodyInstr (cfg : ParserRelocCfg) (table : AbsTree)
    (pc : Nat) (cs : List UInt8) (abs : AbsState) : Bool :=
  if pc == cfg.epiStart then true
  else if pc == cfg.outBlockStart then true
  else if pc > cfg.outBlockStart && pc < cfg.outBlockStart + 72 &&
          ((cfg.outBlockStart == 1098 && pc ≤ 1145) || (cfg.outBlockStart == 2716 && pc ≤ 2787)) then true
  else
    match decodeLinkedPrefix cs with
    | some (inst, len) =>
        let nextPc := pc + len
        match inst with
        | .loadMemSub .u8 dst base idx =>
            isScalarBodyReg dst && (base == .rdi) && (abs.rdiTag == .inPtr) &&
            abs.hasReg idx && abs.isSmall idx &&
            checkTarget table nextPc (abs.setReg dst true)
        | .loadSpillNeg128 dst =>
            isScalarBodyReg dst && validScalarSlot cfg 128 &&
            checkTarget table nextPc (abs.setReg dst (abs.isSlotSmall 128))
        | .storeSpillNeg128 src =>
            validScalarSlot cfg 128 && abs.hasReg src &&
            checkTarget table nextPc (abs.setSlotSmall 128 (abs.isSmall src))
        | .loadSpill32 dst d =>
            if dst == .rdi then
              if d == cfg.outSlot then checkTarget table nextPc { abs with rdiTag := .outPtr }
              else if d == cfg.inSlot then checkTarget table nextPc { abs with rdiTag := .inPtr }
              else false
            else
              isScalarBodyReg dst && validScalarSlot cfg d &&
              checkTarget table nextPc (abs.setReg dst (abs.isSlotSmall d))
        | .storeSpill32 d src =>
            validScalarSlot cfg d && abs.hasReg src &&
            checkTarget table nextPc (abs.setSlotSmall d (abs.isSmall src))
        | .base b =>
            match b with
            | .movRR dst src =>
                isScalarBodyReg dst && abs.hasReg src &&
                checkTarget table nextPc (abs.setReg dst (abs.isSmall src))
            | .movImm32Z dst imm =>
                isScalarBodyReg dst &&
                checkTarget table nextPc (abs.setReg dst (decide (imm.toNat < 4096)))
            | .movImm32S dst imm =>
                isScalarBodyReg dst &&
                checkTarget table nextPc (abs.setReg dst (decide (imm.toNat < 4096)))
            | .xorSelf32 dst =>
                isScalarBodyReg dst &&
                checkTarget table nextPc { (abs.setReg dst true) with flagsOk := true }
            | .aluRR _ dst src =>
                isScalarBodyReg dst && abs.hasReg dst && abs.hasReg src &&
                checkTarget table nextPc (abs.setReg dst false)
            | .aluRI8 op dst imm8 =>
                isScalarBodyReg dst && abs.hasReg dst &&
                let sm := (op == .band) && decide (imm8.toNat < 128)
                checkTarget table nextPc (abs.setReg dst sm)
            | .aluRI32 op dst imm32 =>
                isScalarBodyReg dst && abs.hasReg dst &&
                let sm := (op == .band) && decide (imm32.toNat < 4096)
                checkTarget table nextPc (abs.setReg dst sm)
            | .shiftImm8 _ dst _ =>
                isScalarBodyReg dst && abs.hasReg dst &&
                checkTarget table nextPc (abs.setReg dst false)
            | .incReg dst =>
                isScalarBodyReg dst && abs.hasReg dst &&
                checkTarget table nextPc (abs.setReg dst false)
            | .cmpRR lhs rhs =>
                abs.hasReg lhs && abs.hasReg rhs &&
                checkTarget table nextPc { abs with flagsOk := true }
            | .cmpRI8 lhs _ =>
                abs.hasReg lhs &&
                checkTarget table nextPc { abs with flagsOk := true }
            | .cmpRI32 lhs _ =>
                abs.hasReg lhs &&
                checkTarget table nextPc { abs with flagsOk := true }
            | .testSelf r =>
                abs.hasReg r &&
                checkTarget table nextPc { abs with flagsOk := true }
            | .setccAl _ =>
                abs.flagsOk &&
                checkTarget table nextPc
                  { abs with regMask := abs.regMask &&& (0xffff - 1),
                             smallMask := abs.smallMask &&& (0xffff - 1),
                             raxLoOk := true }
            | .movzxAl dst =>
                isScalarBodyReg dst && abs.raxLoOk &&
                checkTarget table nextPc (abs.setReg dst true)
            | .loadSpill dst d8 =>
                let d := d8.toNat
                if dst == .rdi then
                  if d == cfg.outSlot then checkTarget table nextPc { abs with rdiTag := .outPtr }
                  else if d == cfg.inSlot then checkTarget table nextPc { abs with rdiTag := .inPtr }
                  else false
                else
                  isScalarBodyReg dst && validScalarSlot cfg d &&
                  checkTarget table nextPc (abs.setReg dst (abs.isSlotSmall d))
            | .storeSpill d8 src =>
                let d := d8.toNat
                validScalarSlot cfg d && abs.hasReg src &&
                checkTarget table nextPc (abs.setSlotSmall d (abs.isSmall src))
            | .jccRel32 _ rel32 =>
                abs.flagsOk &&
                match applyRel32 nextPc rel32 with
                | none     => false
                | some tgt => checkTarget table nextPc abs && checkTarget table tgt abs
            | .jmpRel32 rel32 =>
                match applyRel32 nextPc rel32 with
                | none     => false
                | some tgt => checkTarget table tgt abs
            | _ => false
        | _ => false
    | none =>
        match decodeExtPrefix cs with
        | none => false
        | some ei =>
            match ei with
            | .cmpRbp8 d _ len =>
                let off := (0#64 - sx8 d).toNat
                validScalarSlot cfg off &&
                checkTarget table (pc + len) { abs with flagsOk := true }
            | .cmpRbp32_8 disp _ len =>
                let off := (0#64 - disp.signExtend 64).toNat
                validScalarSlot cfg off &&
                checkTarget table (pc + len) { abs with flagsOk := true }
            | .cmpRbp32_32 disp _ len =>
                let off := (0#64 - disp.signExtend 64).toNat
                validScalarSlot cfg off &&
                checkTarget table (pc + len) { abs with flagsOk := true }
            | .loadU8Sib dst base idx len =>
                isScalarBodyReg dst && (base == .rdi) && (abs.rdiTag == .inPtr) &&
                abs.hasReg idx && abs.isSmall idx &&
                checkTarget table (pc + len) (abs.setReg dst true)
            | .loadU8RdiDisp dst d len =>
                isScalarBodyReg dst && (abs.rdiTag == .inPtr) && decide (d.toNat < 128) &&
                checkTarget table (pc + len) (abs.setReg dst true)
            | .storeRdi _ _ => false

/-- Single-pass `O(N log N)` suffix-cursor checker across all sorted `(pc, abs)` entries of `entries`,
    checking every entry matches `lookupTree tree pc = some abs` and its step checks against `tree`. -/
def checkStreamAux (cfg : ParserRelocCfg) (tree : AbsTree) :
    Nat → List UInt8 → List (Nat × AbsState) → Bool
  | _, _, [] => true
  | curPc, cs, (pc, abs) :: rest =>
      decide (curPc ≤ pc) &&
      (lookupTree tree pc == some abs) &&
      let cs' := cs.drop (pc - curPc)
      checkBodyInstr cfg tree pc cs' abs &&
      checkStreamAux cfg tree pc cs' rest

/-- Verify that a contiguous sequence of `LinkedX86Inst`s decodes at `cs`. -/
def checkLinkedSeq : List UInt8 → List LinkedX86Inst → Bool
  | _, [] => true
  | cs, inst :: rest =>
      match decodeLinkedPrefix cs with
      | none => false
      | some (dInst, len) => (dInst == inst) && checkLinkedSeq (cs.drop len) rest

def checkLinkedSeqLen : List UInt8 → Nat → List LinkedX86Inst → Option Nat
  | _, pc, [] => some pc
  | cs, pc, inst :: rest =>
      match decodeLinkedPrefix cs with
      | none => none
      | some (dInst, len) =>
          if dInst == inst then checkLinkedSeqLen (cs.drop len) (pc + len) rest else none

def loadSpillInst (dst : Gpr) (off : Nat) : LinkedX86Inst :=
  if off < 128 then .base (.loadSpill dst (UInt8.ofNat off)) else .loadSpill32 dst off

def storeSpillInst (off : Nat) (src : Gpr) : LinkedX86Inst :=
  if off < 128 then .base (.storeSpill (UInt8.ofNat off) src) else .storeSpill32 off src

def subRspInst (frameSize : Nat) : LinkedX86Inst :=
  if frameSize < 128 then .base (.aluRI8 .sub .rsp (BitVec.ofNat 8 frameSize))
  else .base (.aluRI32 .sub .rsp (BitVec.ofNat 32 frameSize))

def addRspInst (frameSize : Nat) : LinkedX86Inst :=
  if frameSize < 128 then .base (.aluRI8 .add .rsp (BitVec.ofNat 8 frameSize))
  else .base (.aluRI32 .add .rsp (BitVec.ofNat 32 frameSize))

def prologueInsts (cfg : ParserRelocCfg) : List LinkedX86Inst :=
  [ .base (.pushReg .rbx), .base (.pushReg .r12), .base (.pushReg .r13),
    .base (.pushReg .r14), .base (.pushReg .r15), .base (.pushReg .rbp),
    .base (.movRR .rbp .rsp), subRspInst cfg.frameSize,
    storeSpillInst cfg.outSlot .rdi, storeSpillInst cfg.inSlot .rsi ]

def epilogueInsts (cfg : ParserRelocCfg) : List LinkedX86Inst :=
  [ loadSpillInst .rax cfg.retSlot, addRspInst cfg.frameSize,
    .base (.popReg .rbp), .base (.popReg .r15), .base (.popReg .r14),
    .base (.popReg .r13), .base (.popReg .r12), .base (.popReg .rbx),
    .base .ret ]

/-- Verify the exact 13-instruction straight-line output-store block starting at `cfg.outBlockStart`
    and jumping directly to `cfg.epiStart`. -/
def checkOutBlock (code : List UInt8) (cfg : ParserRelocCfg) : Bool :=
  let cs0 := code.drop cfg.outBlockStart
  match checkLinkedSeqLen cs0 cfg.outBlockStart [loadSpillInst .rdi cfg.outSlot, loadSpillInst .rax cfg.retSlot] with
  | none => false
  | some pc1 =>
      match decodeLinkedPrefix (code.drop pc1), decodeExtPrefix (code.drop pc1) with
      | none, some (.storeRdi 0#64 len1) =>
          let pc2 := pc1 + len1
          match checkLinkedSeqLen (code.drop pc2) pc2 [loadSpillInst .rdi cfg.outSlot, loadSpillInst .rax cfg.w1Slot] with
          | none => false
          | some pc3 =>
              match decodeLinkedPrefix (code.drop pc3), decodeExtPrefix (code.drop pc3) with
              | none, some (.storeRdi 8#64 len2) =>
                  let pc4 := pc3 + len2
                  match checkLinkedSeqLen (code.drop pc4) pc4 [loadSpillInst .rdi cfg.outSlot, loadSpillInst .rax cfg.w2Slot] with
                  | none => false
                  | some pc5 =>
                      match decodeLinkedPrefix (code.drop pc5), decodeExtPrefix (code.drop pc5) with
                      | none, some (.storeRdi 16#64 len3) =>
                          let pc6 := pc5 + len3
                          match checkLinkedSeqLen (code.drop pc6) pc6 [loadSpillInst .rdi cfg.outSlot, loadSpillInst .rax cfg.w3Slot] with
                          | none => false
                          | some pc7 =>
                              match decodeLinkedPrefix (code.drop pc7), decodeExtPrefix (code.drop pc7) with
                              | none, some (.storeRdi 24#64 len4) =>
                                  let pc8 := pc7 + len4
                                  match decodeLinkedPrefix (code.drop pc8) with
                                  | some (.base (.jmpRel32 rel32), len5) =>
                                      applyRel32 (pc8 + len5) rel32 == some cfg.epiStart
                                  | _ => false
                              | _, _ => false
                      | _, _ => false
              | _, _ => false
      | _, _ => false

def initBodyAbs : AbsState := ⟨12, 0, 0, false, false, .none⟩

/-- Check every node in `tree` is covered by `entries` with identical `(pc, abs)`. -/
def treeSubsetList (tree : AbsTree) (entries : List (Nat × AbsState)) : Bool :=
  match tree with
  | .leaf => true
  | .node k v l r =>
      (entries.any fun p => p.1 == k && p.2 == v) &&
      treeSubsetList l entries && treeSubsetList r entries

/-- Even faster: check all nodes of `tree` directly using a single-pass in-order cursor! -/
def checkTreeInOrder (cfg : ParserRelocCfg) (root : AbsTree) :
    AbsTree → Nat → List UInt8 → Option (Nat × List UInt8)
  | .leaf, curPc, cs => some (curPc, cs)
  | .node k v l r, curPc, cs =>
      match checkTreeInOrder cfg root l curPc cs with
      | none => none
      | some (pc1, cs1) =>
          if pc1 ≤ k then
            let cs' := cs1.drop (k - pc1)
            if checkBodyInstr cfg root k cs' v then
              checkTreeInOrder cfg root r k cs'
            else none
          else none

def verifyParserRelocAll (p : Parser) (tree : AbsTree) : Bool :=
  let cfg := parserRelocCfg p
  (checkLinkedSeqLen p.code 0 (prologueInsts cfg) == some cfg.bodyStart) &&
  checkTarget tree cfg.bodyStart initBodyAbs &&
  (checkTreeInOrder cfg tree tree 0 p.code).isSome &&
  checkOutBlock p.code cfg &&
  checkLinkedSeq (p.code.drop cfg.epiStart) (epilogueInsts cfg) &&
  validScalarSlot cfg cfg.retSlot && validScalarSlot cfg cfg.w1Slot &&
  validScalarSlot cfg cfg.w2Slot && validScalarSlot cfg cfg.w3Slot &&
  decide (8 ≤ cfg.outSlot ∧ cfg.outSlot ≤ cfg.frameSize ∧ cfg.outSlot % 8 = 0) &&
  decide (8 ≤ cfg.inSlot ∧ cfg.inSlot ≤ cfg.frameSize ∧ cfg.inSlot % 8 = 0) &&
  decide (cfg.outSlot ≠ cfg.inSlot)

/-! ### Precomputed Pointer-Provenance & Small-Index Fixpoint Tables -/

private def dnsSub_0 : AbsTree := AbsTree.node 60 ⟨8461, 1, 0, true, true, .none⟩ (AbsTree.node 42 ⟨8461, 0, 0, false, true, .none⟩ (AbsTree.node 31 ⟨8460, 0, 0, false, false, .none⟩ (AbsTree.node 28 ⟨268, 0, 0, false, false, .none⟩ (AbsTree.node 25 ⟨12, 0, 0, false, false, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 38 ⟨8461, 0, 0, false, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 52 ⟨8461, 0, 0, true, true, .none⟩ (AbsTree.node 46 ⟨8461, 0, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 57 ⟨8461, 1, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 77 ⟨8460, 256, 0, true, true, .none⟩ (AbsTree.node 67 ⟨8460, 256, 0, true, true, .none⟩ (AbsTree.node 63 ⟨8460, 0, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 74 ⟨8460, 256, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 84 ⟨9996, 1792, 0, true, true, .none⟩ (AbsTree.node 81 ⟨8972, 768, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 87 ⟨9996, 768, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))))
private def dnsSub_1 : AbsTree := AbsTree.node 127 ⟨9997, 768, 0, true, true, .inPtr⟩ (AbsTree.node 114 ⟨9996, 768, 0, true, true, .inPtr⟩ (AbsTree.node 105 ⟨9996, 768, 0, true, true, .inPtr⟩ (AbsTree.node 100 ⟨9996, 768, 0, true, true, .inPtr⟩ (AbsTree.node 96 ⟨9996, 768, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 109 ⟨9996, 768, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 121 ⟨9996, 768, 0, true, true, .inPtr⟩ (AbsTree.node 117 ⟨9996, 1792, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 124 ⟨9997, 768, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 144 ⟨9997, 768, 0, true, true, .inPtr⟩ (AbsTree.node 135 ⟨9997, 768, 0, true, true, .inPtr⟩ (AbsTree.node 131 ⟨9997, 768, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 140 ⟨9997, 768, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 152 ⟨9997, 1792, 0, true, true, .inPtr⟩ (AbsTree.node 149 ⟨9997, 768, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 156 ⟨9997, 768, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))
private def dnsSub_2 : AbsTree := AbsTree.node 193 ⟨12045, 1024, 0, true, true, .inPtr⟩ (AbsTree.node 180 ⟨9997, 1536, 0, true, true, .inPtr⟩ (AbsTree.node 171 ⟨9997, 512, 0, true, true, .inPtr⟩ (AbsTree.node 166 ⟨9997, 512, 0, true, true, .inPtr⟩ (AbsTree.node 162 ⟨9997, 512, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 175 ⟨9997, 512, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 187 ⟨12045, 1536, 0, true, true, .inPtr⟩ (AbsTree.node 183 ⟨12045, 3584, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 190 ⟨12045, 1024, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 211 ⟨12045, 3072, 0, true, true, .inPtr⟩ (AbsTree.node 202 ⟨12045, 1024, 0, true, true, .inPtr⟩ (AbsTree.node 197 ⟨12045, 1024, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 206 ⟨12045, 1024, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 218 ⟨12047, 3072, 0, true, true, .inPtr⟩ (AbsTree.node 214 ⟨12047, 3074, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 221 ⟨12047, 2048, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))
private def dnsSub_3 : AbsTree := AbsTree.node 255 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.node 240 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.node 233 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.node 230 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.node 227 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 236 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 248 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.node 244 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 251 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 273 ⟨12047, 769, 128, true, true, .inPtr⟩ (AbsTree.node 263 ⟨12047, 513, 0, true, true, .inPtr⟩ (AbsTree.node 258 ⟨12047, 512, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 267 ⟨12047, 513, 128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 280 ⟨12047, 768, 128, true, true, .inPtr⟩ (AbsTree.node 277 ⟨12047, 768, 128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 286 ⟨12047, 768, 128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))
private def dnsSub_4 : AbsTree := AbsTree.node 326 ⟨12047, 1024, 0, true, true, .inPtr⟩ (AbsTree.node 309 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.node 300 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.node 296 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.node 292 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 303 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 319 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.node 313 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 323 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 339 ⟨28431, 17409, 0, true, true, .inPtr⟩ (AbsTree.node 333 ⟨28431, 17408, 0, true, true, .inPtr⟩ (AbsTree.node 329 ⟨28431, 17408, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 337 ⟨28431, 17408, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 345 ⟨28430, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 343 ⟨28431, 17409, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 349 ⟨28430, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))
private def dnsSub_5 : AbsTree := AbsTree.node 387 ⟨65294, 22528, 8, true, true, .inPtr⟩ (AbsTree.node 374 ⟨28430, 18432, 8, true, true, .inPtr⟩ (AbsTree.node 366 ⟨28430, 18432, 8, true, true, .inPtr⟩ (AbsTree.node 362 ⟨28430, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 359 ⟨28430, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 371 ⟨28430, 18432, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 381 ⟨65294, 55296, 8, true, true, .inPtr⟩ (AbsTree.node 378 ⟨32526, 22528, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 384 ⟨65294, 22528, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 405 ⟨65294, 18432, 8, true, true, .inPtr⟩ (AbsTree.node 396 ⟨65294, 22528, 8, true, true, .inPtr⟩ (AbsTree.node 393 ⟨65294, 22528, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 402 ⟨65294, 22528, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 416 ⟨65294, 22528, 8, true, true, .inPtr⟩ (AbsTree.node 412 ⟨65294, 22528, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 421 ⟨65294, 22528, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))
private def dnsSub_6 : AbsTree := AbsTree.node 467 ⟨65295, 18433, 8, true, true, .inPtr⟩ (AbsTree.node 446 ⟨65295, 18433, 8, true, true, .inPtr⟩ (AbsTree.node 438 ⟨65294, 18432, 8, true, true, .inPtr⟩ (AbsTree.node 434 ⟨65294, 18432, 8, true, true, .inPtr⟩ (AbsTree.node 431 ⟨65294, 22528, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 441 ⟨65294, 18432, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 455 ⟨65295, 18433, 8, true, true, .inPtr⟩ (AbsTree.node 449 ⟨65295, 18433, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 462 ⟨65295, 18433, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 484 ⟨65295, 18433, 8, true, true, .inPtr⟩ (AbsTree.node 477 ⟨65295, 18433, 8, true, true, .inPtr⟩ (AbsTree.node 471 ⟨65295, 18433, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 480 ⟨65295, 18433, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 493 ⟨65295, 18433, 8, true, true, .inPtr⟩ (AbsTree.node 488 ⟨65295, 18433, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 497 ⟨65295, 18433, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))
private def dnsSub_7 : AbsTree := AbsTree.node 541 ⟨65294, 51200, 8, true, true, .inPtr⟩ (AbsTree.node 525 ⟨65294, 55296, 8, true, true, .inPtr⟩ (AbsTree.node 512 ⟨65294, 55296, 8, true, true, .inPtr⟩ (AbsTree.node 505 ⟨65294, 55296, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 519 ⟨65294, 55296, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 532 ⟨65294, 51200, 8, true, true, .inPtr⟩ (AbsTree.node 528 ⟨65294, 51200, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 535 ⟨65294, 51200, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 559 ⟨65295, 51201, 24, true, true, .inPtr⟩ (AbsTree.node 551 ⟨65295, 51201, 8, true, true, .inPtr⟩ (AbsTree.node 544 ⟨65295, 51200, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 555 ⟨65295, 51201, 24, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 567 ⟨65295, 51205, 24, true, true, .inPtr⟩ (AbsTree.node 563 ⟨65295, 51205, 24, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 571 ⟨65295, 51205, 56, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))
private def dnsSub_8 : AbsTree := AbsTree.node 606 ⟨65295, 51204, 40, true, true, .inPtr⟩ (AbsTree.node 593 ⟨65295, 55300, 40, true, true, .inPtr⟩ (AbsTree.node 585 ⟨65295, 55300, 56, true, true, .inPtr⟩ (AbsTree.node 581 ⟨65295, 55301, 56, true, true, .inPtr⟩ (AbsTree.node 578 ⟨65295, 55301, 56, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 589 ⟨65295, 55300, 40, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 600 ⟨65295, 55300, 40, true, true, .inPtr⟩ (AbsTree.node 597 ⟨65295, 55300, 40, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 603 ⟨65295, 51204, 40, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 621 ⟨65295, 51205, 56, true, true, .inPtr⟩ (AbsTree.node 612 ⟨65295, 51205, 40, true, true, .inPtr⟩ (AbsTree.node 609 ⟨65294, 51204, 40, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 616 ⟨65295, 51205, 56, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 627 ⟨65294, 51204, 56, true, true, .inPtr⟩ (AbsTree.node 624 ⟨65295, 51205, 56, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 630 ⟨65295, 51205, 56, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))
private def dnsSub_9 : AbsTree := AbsTree.node 672 ⟨65295, 51204, 56, true, true, .inPtr⟩ (AbsTree.node 653 ⟨65295, 51204, 56, true, true, .inPtr⟩ (AbsTree.node 645 ⟨65295, 51204, 56, true, true, .inPtr⟩ (AbsTree.node 642 ⟨65295, 51205, 56, true, true, .inPtr⟩ (AbsTree.node 638 ⟨65295, 51205, 56, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 649 ⟨65295, 51204, 56, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 662 ⟨65295, 51204, 56, true, true, .inPtr⟩ (AbsTree.node 656 ⟨65295, 51204, 56, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 666 ⟨65295, 51204, 56, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 687 ⟨65295, 51204, 40, true, true, .inPtr⟩ (AbsTree.node 679 ⟨65295, 51204, 56, true, true, .inPtr⟩ (AbsTree.node 675 ⟨65295, 51204, 56, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 683 ⟨65295, 51204, 40, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 697 ⟨65295, 51204, 40, true, true, .inPtr⟩ (AbsTree.node 691 ⟨65295, 51204, 40, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 700 ⟨65295, 51204, 40, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))
private def dnsSub_10 : AbsTree := AbsTree.node 749 ⟨65294, 49152, 8, true, true, .inPtr⟩ (AbsTree.node 733 ⟨65294, 55296, 8, true, true, .inPtr⟩ (AbsTree.node 724 ⟨65294, 51200, 8, true, true, .inPtr⟩ (AbsTree.node 717 ⟨65294, 51200, 8, true, true, .inPtr⟩ (AbsTree.node 712 ⟨65295, 51204, 40, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 729 ⟨65294, 55296, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 742 ⟨65294, 55296, 8, true, true, .inPtr⟩ (AbsTree.node 739 ⟨65294, 55296, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 746 ⟨65294, 51200, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 764 ⟨65294, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 755 ⟨65294, 49152, 8, true, true, .inPtr⟩ (AbsTree.node 752 ⟨65294, 49152, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 761 ⟨65294, 49152, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 770 ⟨65294, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 767 ⟨65294, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 775 ⟨65295, 16385, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))
private def dnsSub_11 : AbsTree := AbsTree.node 828 ⟨65294, 22528, 8, true, true, .inPtr⟩ (AbsTree.node 804 ⟨65294, 49152, 8, true, true, .inPtr⟩ (AbsTree.node 796 ⟨65295, 16385, 8, true, true, .inPtr⟩ (AbsTree.node 791 ⟨65295, 16385, 8, true, true, .inPtr⟩ (AbsTree.node 784 ⟨65295, 16385, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 799 ⟨65295, 16385, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 816 ⟨65294, 55296, 8, true, true, .inPtr⟩ (AbsTree.node 811 ⟨65294, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 823 ⟨65294, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 847 ⟨28430, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 838 ⟨65294, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 835 ⟨65294, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 843 ⟨28430, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 858 ⟨28430, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 853 ⟨28430, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 864 ⟨28430, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))
private def dnsSub_12 : AbsTree := AbsTree.node 906 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 889 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 880 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 876 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 872 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 883 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 897 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 893 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 900 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 927 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 915 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 910 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 922 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 935 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 931 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 938 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))
private def dnsSub_13 : AbsTree := AbsTree.node 984 ⟨28431, 17410, 8, true, true, .inPtr⟩ (AbsTree.node 963 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 956 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 952 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 948 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 960 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 973 ⟨28431, 16386, 8, true, true, .inPtr⟩ (AbsTree.node 970 ⟨28431, 16386, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 980 ⟨28431, 17410, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 1001 ⟨28431, 19458, 8, true, true, .inPtr⟩ (AbsTree.node 993 ⟨28431, 19458, 8, true, true, .inPtr⟩ (AbsTree.node 989 ⟨28431, 19458, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 998 ⟨28431, 19458, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1008 ⟨28431, 16386, 8, true, true, .inPtr⟩ (AbsTree.node 1005 ⟨28431, 18434, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 1011 ⟨28431, 16386, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))
private def dnsSub_14 : AbsTree := AbsTree.node 1059 ⟨28430, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 1035 ⟨28431, 16386, 8, true, true, .inPtr⟩ (AbsTree.node 1026 ⟨28431, 16386, 8, true, true, .inPtr⟩ (AbsTree.node 1020 ⟨28431, 16386, 8, true, true, .inPtr⟩ (AbsTree.node 1017 ⟨28431, 16386, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1030 ⟨28431, 16386, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1047 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 1042 ⟨28431, 16386, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 1054 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 1077 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.node 1070 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.node 1066 ⟨12046, 0, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 1073 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1087 ⟨12047, 768, 128, true, true, .inPtr⟩ (AbsTree.node 1082 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 1094 ⟨12047, 0, 0, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))
private def dnsSub_15 : AbsTree := AbsTree.node 1129 ⟨12047, 0, 0, true, true, .outPtr⟩ (AbsTree.node 1113 ⟨12047, 0, 0, true, true, .outPtr⟩ (AbsTree.node 1106 ⟨12047, 0, 0, true, true, .outPtr⟩ (AbsTree.node 1102 ⟨12047, 0, 0, true, true, .outPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 1109 ⟨12047, 0, 0, true, true, .outPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1121 ⟨12047, 0, 0, true, true, .outPtr⟩ (AbsTree.node 1117 ⟨12047, 0, 0, true, true, .outPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 1125 ⟨12047, 0, 0, true, true, .outPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 1145 ⟨12047, 0, 0, true, true, .outPtr⟩ (AbsTree.node 1137 ⟨12047, 0, 0, true, true, .outPtr⟩ (AbsTree.node 1133 ⟨12047, 0, 0, true, true, .outPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 1141 ⟨12047, 0, 0, true, true, .outPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1157 ⟨9997, 768, 0, true, true, .none⟩ (AbsTree.node 1150 ⟨9996, 768, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 1161 ⟨8461, 0, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))))
private def dnsRelocTree : AbsTree := AbsTree.node 574 ⟨65295, 55301, 56, true, true, .inPtr⟩ (AbsTree.node 288 ⟨12047, 769, 128, true, true, .inPtr⟩ (AbsTree.node 159 ⟨9997, 512, 0, true, true, .inPtr⟩ (AbsTree.node 90 ⟨9996, 768, 0, true, true, .none⟩ (dnsSub_0) (dnsSub_1)) (AbsTree.node 224 ⟨12047, 2048, 0, true, true, .inPtr⟩ (dnsSub_2) (dnsSub_3))) (AbsTree.node 425 ⟨65294, 22528, 8, true, true, .inPtr⟩ (AbsTree.node 355 ⟨28430, 16384, 8, true, true, .inPtr⟩ (dnsSub_4) (dnsSub_5)) (AbsTree.node 502 ⟨65294, 22528, 8, true, true, .inPtr⟩ (dnsSub_6) (dnsSub_7)))) (AbsTree.node 868 ⟨28431, 16384, 8, true, true, .inPtr⟩ (AbsTree.node 705 ⟨65295, 51204, 56, true, true, .inPtr⟩ (AbsTree.node 634 ⟨65295, 51205, 56, true, true, .inPtr⟩ (dnsSub_8) (dnsSub_9)) (AbsTree.node 778 ⟨65295, 16385, 8, true, true, .inPtr⟩ (dnsSub_10) (dnsSub_11))) (AbsTree.node 1014 ⟨28431, 16386, 8, true, true, .inPtr⟩ (AbsTree.node 944 ⟨28431, 16384, 8, true, true, .inPtr⟩ (dnsSub_12) (dnsSub_13)) (AbsTree.node 1098 ⟨12047, 0, 0, true, true, .inPtr⟩ (dnsSub_14) (dnsSub_15))))

private def dnsList_0 : List (Nat × AbsState) := [
  (25, ⟨12, 0, 0, false, false, .none⟩),
  (28, ⟨268, 0, 0, false, false, .none⟩),
  (31, ⟨8460, 0, 0, false, false, .none⟩),
  (38, ⟨8461, 0, 0, false, true, .none⟩),
  (42, ⟨8461, 0, 0, false, true, .none⟩),
  (46, ⟨8461, 0, 0, true, true, .none⟩),
  (52, ⟨8461, 0, 0, true, true, .none⟩),
  (57, ⟨8461, 1, 0, true, true, .none⟩),
  (60, ⟨8461, 1, 0, true, true, .none⟩),
  (63, ⟨8460, 0, 0, true, true, .none⟩),
  (67, ⟨8460, 256, 0, true, true, .none⟩),
  (74, ⟨8460, 256, 0, true, true, .none⟩),
  (77, ⟨8460, 256, 0, true, true, .none⟩),
  (81, ⟨8972, 768, 0, true, true, .none⟩),
  (84, ⟨9996, 1792, 0, true, true, .none⟩),
  (87, ⟨9996, 768, 0, true, true, .none⟩),
  (90, ⟨9996, 768, 0, true, true, .none⟩),
  (96, ⟨9996, 768, 0, true, true, .none⟩),
  (100, ⟨9996, 768, 0, true, true, .inPtr⟩),
  (105, ⟨9996, 768, 0, true, true, .inPtr⟩),
  (109, ⟨9996, 768, 0, true, true, .inPtr⟩),
  (114, ⟨9996, 768, 0, true, true, .inPtr⟩),
  (117, ⟨9996, 1792, 0, true, true, .inPtr⟩),
  (121, ⟨9996, 768, 0, true, true, .inPtr⟩),
  (124, ⟨9997, 768, 0, true, true, .inPtr⟩),
  (127, ⟨9997, 768, 0, true, true, .inPtr⟩),
  (131, ⟨9997, 768, 0, true, true, .inPtr⟩),
  (135, ⟨9997, 768, 0, true, true, .inPtr⟩),
  (140, ⟨9997, 768, 0, true, true, .inPtr⟩),
  (144, ⟨9997, 768, 0, true, true, .inPtr⟩),
  (149, ⟨9997, 768, 0, true, true, .inPtr⟩),
  (152, ⟨9997, 1792, 0, true, true, .inPtr⟩),
  (156, ⟨9997, 768, 0, true, true, .inPtr⟩),
  (159, ⟨9997, 512, 0, true, true, .inPtr⟩),
  (162, ⟨9997, 512, 0, true, true, .inPtr⟩),
  (166, ⟨9997, 512, 0, true, true, .inPtr⟩),
  (171, ⟨9997, 512, 0, true, true, .inPtr⟩),
  (175, ⟨9997, 512, 0, true, true, .inPtr⟩),
  (180, ⟨9997, 1536, 0, true, true, .inPtr⟩),
  (183, ⟨12045, 3584, 0, true, true, .inPtr⟩)
]
private def dnsList_1 : List (Nat × AbsState) := [
  (187, ⟨12045, 1536, 0, true, true, .inPtr⟩),
  (190, ⟨12045, 1024, 0, true, true, .inPtr⟩),
  (193, ⟨12045, 1024, 0, true, true, .inPtr⟩),
  (197, ⟨12045, 1024, 0, true, true, .inPtr⟩),
  (202, ⟨12045, 1024, 0, true, true, .inPtr⟩),
  (206, ⟨12045, 1024, 0, true, true, .inPtr⟩),
  (211, ⟨12045, 3072, 0, true, true, .inPtr⟩),
  (214, ⟨12047, 3074, 0, true, true, .inPtr⟩),
  (218, ⟨12047, 3072, 0, true, true, .inPtr⟩),
  (221, ⟨12047, 2048, 0, true, true, .inPtr⟩),
  (224, ⟨12047, 2048, 0, true, true, .inPtr⟩),
  (227, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (230, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (233, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (236, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (240, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (244, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (248, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (251, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (255, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (258, ⟨12047, 512, 0, true, true, .inPtr⟩),
  (263, ⟨12047, 513, 0, true, true, .inPtr⟩),
  (267, ⟨12047, 513, 128, true, true, .inPtr⟩),
  (273, ⟨12047, 769, 128, true, true, .inPtr⟩),
  (277, ⟨12047, 768, 128, true, true, .inPtr⟩),
  (280, ⟨12047, 768, 128, true, true, .inPtr⟩),
  (286, ⟨12047, 768, 128, true, true, .inPtr⟩),
  (288, ⟨12047, 769, 128, true, true, .inPtr⟩),
  (292, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (296, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (300, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (303, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (309, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (313, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (319, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (323, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (326, ⟨12047, 1024, 0, true, true, .inPtr⟩),
  (329, ⟨28431, 17408, 0, true, true, .inPtr⟩),
  (333, ⟨28431, 17408, 0, true, true, .inPtr⟩),
  (337, ⟨28431, 17408, 0, true, true, .inPtr⟩)
]
private def dnsList_2 : List (Nat × AbsState) := [
  (339, ⟨28431, 17409, 0, true, true, .inPtr⟩),
  (343, ⟨28431, 17409, 8, true, true, .inPtr⟩),
  (345, ⟨28430, 16384, 8, true, true, .inPtr⟩),
  (349, ⟨28430, 16384, 8, true, true, .inPtr⟩),
  (355, ⟨28430, 16384, 8, true, true, .inPtr⟩),
  (359, ⟨28430, 16384, 8, true, true, .inPtr⟩),
  (362, ⟨28430, 16384, 8, true, true, .inPtr⟩),
  (366, ⟨28430, 18432, 8, true, true, .inPtr⟩),
  (371, ⟨28430, 18432, 8, true, true, .inPtr⟩),
  (374, ⟨28430, 18432, 8, true, true, .inPtr⟩),
  (378, ⟨32526, 22528, 8, true, true, .inPtr⟩),
  (381, ⟨65294, 55296, 8, true, true, .inPtr⟩),
  (384, ⟨65294, 22528, 8, true, true, .inPtr⟩),
  (387, ⟨65294, 22528, 8, true, true, .inPtr⟩),
  (393, ⟨65294, 22528, 8, true, true, .inPtr⟩),
  (396, ⟨65294, 22528, 8, true, true, .inPtr⟩),
  (402, ⟨65294, 22528, 8, true, true, .inPtr⟩),
  (405, ⟨65294, 18432, 8, true, true, .inPtr⟩),
  (412, ⟨65294, 22528, 8, true, true, .inPtr⟩),
  (416, ⟨65294, 22528, 8, true, true, .inPtr⟩),
  (421, ⟨65294, 22528, 8, true, true, .inPtr⟩),
  (425, ⟨65294, 22528, 8, true, true, .inPtr⟩),
  (431, ⟨65294, 22528, 8, true, true, .inPtr⟩),
  (434, ⟨65294, 18432, 8, true, true, .inPtr⟩),
  (438, ⟨65294, 18432, 8, true, true, .inPtr⟩),
  (441, ⟨65294, 18432, 8, true, true, .inPtr⟩),
  (446, ⟨65295, 18433, 8, true, true, .inPtr⟩),
  (449, ⟨65295, 18433, 8, true, true, .inPtr⟩),
  (455, ⟨65295, 18433, 8, true, true, .inPtr⟩),
  (462, ⟨65295, 18433, 8, true, true, .inPtr⟩),
  (467, ⟨65295, 18433, 8, true, true, .inPtr⟩),
  (471, ⟨65295, 18433, 8, true, true, .inPtr⟩),
  (477, ⟨65295, 18433, 8, true, true, .inPtr⟩),
  (480, ⟨65295, 18433, 8, true, true, .inPtr⟩),
  (484, ⟨65295, 18433, 8, true, true, .inPtr⟩),
  (488, ⟨65295, 18433, 8, true, true, .inPtr⟩),
  (493, ⟨65295, 18433, 8, true, true, .inPtr⟩),
  (497, ⟨65295, 18433, 8, true, true, .inPtr⟩),
  (502, ⟨65294, 22528, 8, true, true, .inPtr⟩),
  (505, ⟨65294, 55296, 8, true, true, .inPtr⟩)
]
private def dnsList_3 : List (Nat × AbsState) := [
  (512, ⟨65294, 55296, 8, true, true, .inPtr⟩),
  (519, ⟨65294, 55296, 8, true, true, .inPtr⟩),
  (525, ⟨65294, 55296, 8, true, true, .inPtr⟩),
  (528, ⟨65294, 51200, 8, true, true, .inPtr⟩),
  (532, ⟨65294, 51200, 8, true, true, .inPtr⟩),
  (535, ⟨65294, 51200, 8, true, true, .inPtr⟩),
  (541, ⟨65294, 51200, 8, true, true, .inPtr⟩),
  (544, ⟨65295, 51200, 8, true, true, .inPtr⟩),
  (551, ⟨65295, 51201, 8, true, true, .inPtr⟩),
  (555, ⟨65295, 51201, 24, true, true, .inPtr⟩),
  (559, ⟨65295, 51201, 24, true, true, .inPtr⟩),
  (563, ⟨65295, 51205, 24, true, true, .inPtr⟩),
  (567, ⟨65295, 51205, 24, true, true, .inPtr⟩),
  (571, ⟨65295, 51205, 56, true, true, .inPtr⟩),
  (574, ⟨65295, 55301, 56, true, true, .inPtr⟩),
  (578, ⟨65295, 55301, 56, true, true, .inPtr⟩),
  (581, ⟨65295, 55301, 56, true, true, .inPtr⟩),
  (585, ⟨65295, 55300, 56, true, true, .inPtr⟩),
  (589, ⟨65295, 55300, 40, true, true, .inPtr⟩),
  (593, ⟨65295, 55300, 40, true, true, .inPtr⟩),
  (597, ⟨65295, 55300, 40, true, true, .inPtr⟩),
  (600, ⟨65295, 55300, 40, true, true, .inPtr⟩),
  (603, ⟨65295, 51204, 40, true, true, .inPtr⟩),
  (606, ⟨65295, 51204, 40, true, true, .inPtr⟩),
  (609, ⟨65294, 51204, 40, true, true, .inPtr⟩),
  (612, ⟨65295, 51205, 40, true, true, .inPtr⟩),
  (616, ⟨65295, 51205, 56, true, true, .inPtr⟩),
  (621, ⟨65295, 51205, 56, true, true, .inPtr⟩),
  (624, ⟨65295, 51205, 56, true, true, .inPtr⟩),
  (627, ⟨65294, 51204, 56, true, true, .inPtr⟩),
  (630, ⟨65295, 51205, 56, true, true, .inPtr⟩),
  (634, ⟨65295, 51205, 56, true, true, .inPtr⟩),
  (638, ⟨65295, 51205, 56, true, true, .inPtr⟩),
  (642, ⟨65295, 51205, 56, true, true, .inPtr⟩),
  (645, ⟨65295, 51204, 56, true, true, .inPtr⟩),
  (649, ⟨65295, 51204, 56, true, true, .inPtr⟩),
  (653, ⟨65295, 51204, 56, true, true, .inPtr⟩),
  (656, ⟨65295, 51204, 56, true, true, .inPtr⟩),
  (662, ⟨65295, 51204, 56, true, true, .inPtr⟩),
  (666, ⟨65295, 51204, 56, true, true, .inPtr⟩)
]
private def dnsList_4 : List (Nat × AbsState) := [
  (672, ⟨65295, 51204, 56, true, true, .inPtr⟩),
  (675, ⟨65295, 51204, 56, true, true, .inPtr⟩),
  (679, ⟨65295, 51204, 56, true, true, .inPtr⟩),
  (683, ⟨65295, 51204, 40, true, true, .inPtr⟩),
  (687, ⟨65295, 51204, 40, true, true, .inPtr⟩),
  (691, ⟨65295, 51204, 40, true, true, .inPtr⟩),
  (697, ⟨65295, 51204, 40, true, true, .inPtr⟩),
  (700, ⟨65295, 51204, 40, true, true, .inPtr⟩),
  (705, ⟨65295, 51204, 56, true, true, .inPtr⟩),
  (712, ⟨65295, 51204, 40, true, true, .inPtr⟩),
  (717, ⟨65294, 51200, 8, true, true, .inPtr⟩),
  (724, ⟨65294, 51200, 8, true, true, .inPtr⟩),
  (729, ⟨65294, 55296, 8, true, true, .inPtr⟩),
  (733, ⟨65294, 55296, 8, true, true, .inPtr⟩),
  (739, ⟨65294, 55296, 8, true, true, .inPtr⟩),
  (742, ⟨65294, 55296, 8, true, true, .inPtr⟩),
  (746, ⟨65294, 51200, 8, true, true, .inPtr⟩),
  (749, ⟨65294, 49152, 8, true, true, .inPtr⟩),
  (752, ⟨65294, 49152, 8, true, true, .inPtr⟩),
  (755, ⟨65294, 49152, 8, true, true, .inPtr⟩),
  (761, ⟨65294, 49152, 8, true, true, .inPtr⟩),
  (764, ⟨65294, 16384, 8, true, true, .inPtr⟩),
  (767, ⟨65294, 16384, 8, true, true, .inPtr⟩),
  (770, ⟨65294, 16384, 8, true, true, .inPtr⟩),
  (775, ⟨65295, 16385, 8, true, true, .inPtr⟩),
  (778, ⟨65295, 16385, 8, true, true, .inPtr⟩),
  (784, ⟨65295, 16385, 8, true, true, .inPtr⟩),
  (791, ⟨65295, 16385, 8, true, true, .inPtr⟩),
  (796, ⟨65295, 16385, 8, true, true, .inPtr⟩),
  (799, ⟨65295, 16385, 8, true, true, .inPtr⟩),
  (804, ⟨65294, 49152, 8, true, true, .inPtr⟩),
  (811, ⟨65294, 16384, 8, true, true, .inPtr⟩),
  (816, ⟨65294, 55296, 8, true, true, .inPtr⟩),
  (823, ⟨65294, 16384, 8, true, true, .inPtr⟩),
  (828, ⟨65294, 22528, 8, true, true, .inPtr⟩),
  (835, ⟨65294, 16384, 8, true, true, .inPtr⟩),
  (838, ⟨65294, 16384, 8, true, true, .inPtr⟩),
  (843, ⟨28430, 16384, 8, true, true, .inPtr⟩),
  (847, ⟨28430, 16384, 8, true, true, .inPtr⟩),
  (853, ⟨28430, 16384, 8, true, true, .inPtr⟩)
]
private def dnsList_5 : List (Nat × AbsState) := [
  (858, ⟨28430, 16384, 8, true, true, .inPtr⟩),
  (864, ⟨28430, 16384, 8, true, true, .inPtr⟩),
  (868, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (872, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (876, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (880, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (883, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (889, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (893, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (897, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (900, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (906, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (910, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (915, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (922, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (927, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (931, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (935, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (938, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (944, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (948, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (952, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (956, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (960, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (963, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (970, ⟨28431, 16386, 8, true, true, .inPtr⟩),
  (973, ⟨28431, 16386, 8, true, true, .inPtr⟩),
  (980, ⟨28431, 17410, 8, true, true, .inPtr⟩),
  (984, ⟨28431, 17410, 8, true, true, .inPtr⟩),
  (989, ⟨28431, 19458, 8, true, true, .inPtr⟩),
  (993, ⟨28431, 19458, 8, true, true, .inPtr⟩),
  (998, ⟨28431, 19458, 8, true, true, .inPtr⟩),
  (1001, ⟨28431, 19458, 8, true, true, .inPtr⟩),
  (1005, ⟨28431, 18434, 8, true, true, .inPtr⟩),
  (1008, ⟨28431, 16386, 8, true, true, .inPtr⟩),
  (1011, ⟨28431, 16386, 8, true, true, .inPtr⟩),
  (1014, ⟨28431, 16386, 8, true, true, .inPtr⟩),
  (1017, ⟨28431, 16386, 8, true, true, .inPtr⟩),
  (1020, ⟨28431, 16386, 8, true, true, .inPtr⟩),
  (1026, ⟨28431, 16386, 8, true, true, .inPtr⟩)
]
private def dnsList_6 : List (Nat × AbsState) := [
  (1030, ⟨28431, 16386, 8, true, true, .inPtr⟩),
  (1035, ⟨28431, 16386, 8, true, true, .inPtr⟩),
  (1042, ⟨28431, 16386, 8, true, true, .inPtr⟩),
  (1047, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (1054, ⟨28431, 16384, 8, true, true, .inPtr⟩),
  (1059, ⟨28430, 16384, 8, true, true, .inPtr⟩),
  (1066, ⟨12046, 0, 0, true, true, .inPtr⟩),
  (1070, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (1073, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (1077, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (1082, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (1087, ⟨12047, 768, 128, true, true, .inPtr⟩),
  (1094, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (1098, ⟨12047, 0, 0, true, true, .inPtr⟩),
  (1102, ⟨12047, 0, 0, true, true, .outPtr⟩),
  (1106, ⟨12047, 0, 0, true, true, .outPtr⟩),
  (1109, ⟨12047, 0, 0, true, true, .outPtr⟩),
  (1113, ⟨12047, 0, 0, true, true, .outPtr⟩),
  (1117, ⟨12047, 0, 0, true, true, .outPtr⟩),
  (1121, ⟨12047, 0, 0, true, true, .outPtr⟩),
  (1125, ⟨12047, 0, 0, true, true, .outPtr⟩),
  (1129, ⟨12047, 0, 0, true, true, .outPtr⟩),
  (1133, ⟨12047, 0, 0, true, true, .outPtr⟩),
  (1137, ⟨12047, 0, 0, true, true, .outPtr⟩),
  (1141, ⟨12047, 0, 0, true, true, .outPtr⟩),
  (1145, ⟨12047, 0, 0, true, true, .outPtr⟩),
  (1150, ⟨9996, 768, 0, true, true, .none⟩),
  (1157, ⟨9997, 768, 0, true, true, .none⟩),
  (1161, ⟨8461, 0, 0, true, true, .none⟩)
]
private def dnsRelocList : List (Nat × AbsState) := dnsList_0 ++ dnsList_1 ++ dnsList_2 ++ dnsList_3 ++ dnsList_4 ++ dnsList_5 ++ dnsList_6

private def httpSub_0 : AbsTree := AbsTree.node 122 ⟨1805, 769, 0, true, true, .none⟩ (AbsTree.node 80 ⟨269, 1, 0, true, true, .none⟩ (AbsTree.node 55 ⟨269, 0, 0, false, true, .none⟩ (AbsTree.node 41 ⟨268, 0, 0, false, false, .none⟩ (AbsTree.node 34 ⟨268, 0, 0, false, false, .none⟩ (AbsTree.node 31 ⟨12, 0, 0, false, false, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 48 ⟨269, 0, 0, false, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 70 ⟨269, 1, 0, true, true, .none⟩ (AbsTree.node 65 ⟨269, 0, 0, true, true, .none⟩ (AbsTree.node 59 ⟨269, 0, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 77 ⟨269, 1, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 105 ⟨780, 768, 0, true, true, .none⟩ (AbsTree.node 98 ⟨268, 256, 0, true, true, .none⟩ (AbsTree.node 87 ⟨268, 256, 0, true, true, .none⟩ (AbsTree.node 83 ⟨268, 0, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 101 ⟨268, 256, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 114 ⟨1804, 768, 0, true, true, .none⟩ (AbsTree.node 111 ⟨1804, 768, 0, true, true, .none⟩ (AbsTree.node 108 ⟨1804, 1792, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 120 ⟨1804, 768, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))))) (AbsTree.node 158 ⟨1805, 769, 5243984, true, true, .none⟩ (AbsTree.node 141 ⟨1805, 769, 4195392, true, true, .none⟩ (AbsTree.node 135 ⟨1805, 769, 4194368, true, true, .none⟩ (AbsTree.node 128 ⟨1805, 769, 64, true, true, .none⟩ (AbsTree.node 126 ⟨1805, 769, 64, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 137 ⟨1805, 769, 4194368, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 149 ⟨1805, 769, 4195408, true, true, .none⟩ (AbsTree.node 147 ⟨1805, 769, 4195408, true, true, .none⟩ (AbsTree.node 143 ⟨1805, 769, 4195392, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 156 ⟨1805, 769, 5243984, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 180 ⟨1805, 769, 40928336, true, true, .none⟩ (AbsTree.node 174 ⟨1805, 769, 40895568, true, true, .none⟩ (AbsTree.node 167 ⟨1805, 769, 7341136, true, true, .none⟩ (AbsTree.node 165 ⟨1805, 769, 7341136, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 176 ⟨1805, 769, 40895568, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 186 ⟨1805, 769, 40928848, true, true, .none⟩ (AbsTree.node 182 ⟨1805, 769, 40928336, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 188 ⟨1805, 769, 40928848, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)))))
private def httpSub_1 : AbsTree := AbsTree.node 272 ⟨1804, 768, 4229120, true, true, .none⟩ (AbsTree.node 230 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 209 ⟨1805, 769, 41127504, true, true, .none⟩ (AbsTree.node 203 ⟨1805, 769, 41125456, true, true, .none⟩ (AbsTree.node 201 ⟨1805, 769, 41125456, true, true, .none⟩ (AbsTree.node 194 ⟨1805, 769, 40994384, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 207 ⟨1805, 769, 41127504, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 219 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 215 ⟨1805, 769, 41131600, true, true, .none⟩ (AbsTree.node 213 ⟨1805, 769, 41131600, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 223 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 251 ⟨1804, 256, 4229120, true, true, .none⟩ (AbsTree.node 244 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 239 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 233 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 247 ⟨1804, 0, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 266 ⟨1804, 768, 4229120, true, true, .none⟩ (AbsTree.node 262 ⟨1804, 256, 4229120, true, true, .none⟩ (AbsTree.node 259 ⟨1804, 256, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 269 ⟨1804, 1792, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))))) (AbsTree.node 317 ⟨1804, 768, 4229376, true, true, .inPtr⟩ (AbsTree.node 296 ⟨1804, 768, 4229120, true, true, .inPtr⟩ (AbsTree.node 285 ⟨1804, 512, 4229120, true, true, .none⟩ (AbsTree.node 281 ⟨1804, 768, 4229120, true, true, .none⟩ (AbsTree.node 275 ⟨1804, 768, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 292 ⟨1804, 768, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 310 ⟨1805, 769, 4229376, true, true, .inPtr⟩ (AbsTree.node 305 ⟨1805, 769, 4229376, true, true, .inPtr⟩ (AbsTree.node 301 ⟨1805, 769, 4229120, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 313 ⟨1804, 768, 4229376, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 340 ⟨1805, 769, 4491520, true, true, .inPtr⟩ (AbsTree.node 328 ⟨1805, 769, 4229376, true, true, .inPtr⟩ (AbsTree.node 325 ⟨1804, 768, 4229376, true, true, .inPtr⟩ (AbsTree.node 322 ⟨1804, 768, 4229376, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 335 ⟨1805, 769, 4491520, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 346 ⟨1805, 769, 4491520, true, true, .inPtr⟩ (AbsTree.node 343 ⟨1804, 768, 4491520, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 350 ⟨1805, 769, 4499712, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))))
private def httpSub_2 : AbsTree := AbsTree.node 433 ⟨3852, 1540, 5024000, true, true, .inPtr⟩ (AbsTree.node 397 ⟨1805, 772, 5024000, true, true, .inPtr⟩ (AbsTree.node 376 ⟨1804, 768, 5024000, true, true, .inPtr⟩ (AbsTree.node 368 ⟨1805, 769, 5024000, true, true, .inPtr⟩ (AbsTree.node 361 ⟨1805, 769, 4499712, true, true, .inPtr⟩ (AbsTree.node 358 ⟨1804, 768, 4499712, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 373 ⟨1805, 769, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 391 ⟨1805, 773, 5024000, true, true, .inPtr⟩ (AbsTree.node 387 ⟨1805, 769, 5024000, true, true, .inPtr⟩ (AbsTree.node 380 ⟨1804, 768, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 394 ⟨1805, 772, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 417 ⟨3853, 772, 5024000, true, true, .inPtr⟩ (AbsTree.node 410 ⟨1805, 772, 5024000, true, true, .inPtr⟩ (AbsTree.node 407 ⟨1805, 772, 5024000, true, true, .inPtr⟩ (AbsTree.node 400 ⟨1805, 772, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 413 ⟨3853, 772, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 427 ⟨3852, 3844, 5024000, true, true, .inPtr⟩ (AbsTree.node 424 ⟨3852, 1796, 5024000, true, true, .inPtr⟩ (AbsTree.node 420 ⟨3852, 772, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 430 ⟨3852, 1796, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))) (AbsTree.node 479 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.node 456 ⟨3853, 1540, 5024000, true, true, .inPtr⟩ (AbsTree.node 445 ⟨3852, 1540, 5024000, true, true, .inPtr⟩ (AbsTree.node 439 ⟨3852, 1540, 5024000, true, true, .inPtr⟩ (AbsTree.node 436 ⟨3852, 1540, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 452 ⟨3853, 1540, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 472 ⟨3852, 1540, 5024000, true, true, .inPtr⟩ (AbsTree.node 466 ⟨3852, 1540, 5024000, true, true, .inPtr⟩ (AbsTree.node 461 ⟨3852, 1540, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 476 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 499 ⟨3853, 1029, 5024000, true, true, .inPtr⟩ (AbsTree.node 491 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.node 487 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.node 485 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 495 ⟨3853, 1029, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 506 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 502 ⟨3853, 1028, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 509 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))))
private def httpSub_3 : AbsTree := AbsTree.node 594 ⟨7950, 0, 5024000, true, true, .inPtr⟩ (AbsTree.node 556 ⟨3855, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 538 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 528 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 523 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 517 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 534 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 548 ⟨3855, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 545 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 542 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 552 ⟨3855, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 580 ⟨7951, 0, 5024000, true, true, .inPtr⟩ (AbsTree.node 573 ⟨3855, 0, 5024000, true, true, .inPtr⟩ (AbsTree.node 566 ⟨3855, 0, 5024000, true, true, .inPtr⟩ (AbsTree.node 563 ⟨3855, 0, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 577 ⟨3855, 0, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 588 ⟨7951, 1, 5024000, true, true, .inPtr⟩ (AbsTree.node 583 ⟨7951, 0, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 591 ⟨7951, 1, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))) (AbsTree.node 633 ⟨16142, 8706, 5024000, true, true, .inPtr⟩ (AbsTree.node 612 ⟨7950, 514, 5024000, true, true, .inPtr⟩ (AbsTree.node 606 ⟨7951, 513, 5024000, true, true, .inPtr⟩ (AbsTree.node 603 ⟨7951, 513, 5024000, true, true, .inPtr⟩ (AbsTree.node 598 ⟨7950, 512, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 609 ⟨7950, 512, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 626 ⟨16142, 8706, 5024000, true, true, .inPtr⟩ (AbsTree.node 622 ⟨7950, 514, 5024000, true, true, .inPtr⟩ (AbsTree.node 619 ⟨7950, 514, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 630 ⟨16142, 8706, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 649 ⟨16142, 9218, 5024000, true, true, .inPtr⟩ (AbsTree.node 643 ⟨16142, 9730, 5024000, true, true, .inPtr⟩ (AbsTree.node 640 ⟨16142, 13826, 5024000, true, true, .inPtr⟩ (AbsTree.node 637 ⟨16142, 9730, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 646 ⟨16142, 9218, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 655 ⟨16142, 9216, 5024000, true, true, .inPtr⟩ (AbsTree.node 652 ⟨16142, 9216, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 658 ⟨16142, 9216, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))))
private def httpSub_4 : AbsTree := AbsTree.node 749 ⟨32526, 29186, 5024000, true, true, .inPtr⟩ (AbsTree.node 708 ⟨16142, 12802, 5024000, true, true, .inPtr⟩ (AbsTree.node 684 ⟨16142, 8704, 5024000, true, true, .inPtr⟩ (AbsTree.node 677 ⟨16142, 8704, 5024000, true, true, .inPtr⟩ (AbsTree.node 674 ⟨16142, 9728, 5024000, true, true, .inPtr⟩ (AbsTree.node 667 ⟨16142, 9216, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 681 ⟨16142, 8704, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 698 ⟨16142, 8706, 5024000, true, true, .inPtr⟩ (AbsTree.node 694 ⟨16142, 8706, 5024000, true, true, .inPtr⟩ (AbsTree.node 691 ⟨16142, 8706, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 701 ⟨16142, 8706, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 728 ⟨16142, 12802, 5024000, true, true, .inPtr⟩ (AbsTree.node 718 ⟨16142, 4610, 5024000, true, true, .inPtr⟩ (AbsTree.node 715 ⟨16142, 12802, 5024000, true, true, .inPtr⟩ (AbsTree.node 711 ⟨16142, 12802, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 725 ⟨16142, 12802, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 742 ⟨32526, 29186, 5024000, true, true, .inPtr⟩ (AbsTree.node 735 ⟨32526, 12802, 5024000, true, true, .inPtr⟩ (AbsTree.node 732 ⟨16142, 12802, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 745 ⟨32526, 29186, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))) (AbsTree.node 790 ⟨65295, 61955, 5024002, true, true, .inPtr⟩ (AbsTree.node 769 ⟨65295, 61954, 5024000, true, true, .inPtr⟩ (AbsTree.node 762 ⟨65294, 61954, 5024000, true, true, .inPtr⟩ (AbsTree.node 759 ⟨65294, 61954, 5024000, true, true, .inPtr⟩ (AbsTree.node 752 ⟨65294, 29186, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 766 ⟨65294, 61954, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 783 ⟨65295, 61955, 5024002, true, true, .inPtr⟩ (AbsTree.node 780 ⟨65295, 61955, 5024002, true, true, .inPtr⟩ (AbsTree.node 776 ⟨65295, 61955, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 787 ⟨65295, 61955, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 815 ⟨65295, 63235, 5024002, true, true, .inPtr⟩ (AbsTree.node 806 ⟨65295, 63235, 5024002, true, true, .inPtr⟩ (AbsTree.node 801 ⟨65295, 62211, 5024002, true, true, .inPtr⟩ (AbsTree.node 797 ⟨65295, 62211, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 810 ⟨65295, 63235, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 824 ⟨65295, 63235, 5024002, true, true, .inPtr⟩ (AbsTree.node 819 ⟨65295, 63235, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 828 ⟨65295, 63235, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))))
private def httpSub_5 : AbsTree := AbsTree.node 914 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.node 877 ⟨65295, 63239, 5024002, true, true, .inPtr⟩ (AbsTree.node 855 ⟨65295, 63235, 5024002, true, true, .inPtr⟩ (AbsTree.node 846 ⟨65295, 63235, 5024002, true, true, .inPtr⟩ (AbsTree.node 842 ⟨65295, 63235, 5024002, true, true, .inPtr⟩ (AbsTree.node 837 ⟨65295, 63235, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 851 ⟨65295, 63235, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 868 ⟨65295, 63239, 5024002, true, true, .inPtr⟩ (AbsTree.node 864 ⟨65295, 63239, 5024002, true, true, .inPtr⟩ (AbsTree.node 859 ⟨65295, 63239, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 873 ⟨65295, 63239, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 895 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.node 888 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.node 884 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.node 881 ⟨65295, 63239, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 892 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 906 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.node 903 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.node 899 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 910 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))) (AbsTree.node 949 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.node 931 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.node 924 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.node 920 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.node 917 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 927 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 942 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.node 938 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.node 935 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 946 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 968 ⟨65295, 63239, 5024002, true, true, .inPtr⟩ (AbsTree.node 961 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.node 958 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.node 953 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 965 ⟨65294, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 975 ⟨65295, 63238, 5024000, true, true, .inPtr⟩ (AbsTree.node 971 ⟨65295, 63238, 5024002, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 979 ⟨65295, 62982, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))))
private def httpSub_6 : AbsTree := AbsTree.node 1064 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 1012 ⟨65295, 62470, 5024000, true, true, .inPtr⟩ (AbsTree.node 997 ⟨65295, 62470, 5024000, true, true, .inPtr⟩ (AbsTree.node 991 ⟨65295, 62470, 5024000, true, true, .inPtr⟩ (AbsTree.node 988 ⟨65295, 62470, 5024000, true, true, .inPtr⟩ (AbsTree.node 985 ⟨65295, 62470, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 994 ⟨65295, 62470, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1006 ⟨65295, 62470, 5024000, true, true, .inPtr⟩ (AbsTree.node 1003 ⟨65295, 62470, 5024000, true, true, .inPtr⟩ (AbsTree.node 1000 ⟨65295, 62470, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1009 ⟨65295, 62470, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 1037 ⟨16142, 9216, 5024000, true, true, .inPtr⟩ (AbsTree.node 1028 ⟨65295, 62470, 5024000, true, true, .inPtr⟩ (AbsTree.node 1021 ⟨65295, 62470, 5024000, true, true, .inPtr⟩ (AbsTree.node 1015 ⟨65295, 62470, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1032 ⟨65295, 62470, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1053 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 1048 ⟨16143, 9216, 5024000, true, true, .inPtr⟩ (AbsTree.node 1044 ⟨16143, 9216, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1060 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))) (AbsTree.node 1116 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 1091 ⟨3853, 1025, 5024000, true, true, .inPtr⟩ (AbsTree.node 1079 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 1073 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 1069 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1084 ⟨3853, 1025, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1106 ⟨3853, 1025, 5024000, true, true, .inPtr⟩ (AbsTree.node 1099 ⟨3853, 1025, 5024000, true, true, .inPtr⟩ (AbsTree.node 1095 ⟨3853, 1025, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1111 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 1137 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 1130 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 1126 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 1122 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1133 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1146 ⟨3853, 1025, 5024000, true, true, .inPtr⟩ (AbsTree.node 1142 ⟨3853, 1025, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 1149 ⟨3853, 1025, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))))
private def httpSub_7 : AbsTree := AbsTree.node 1235 ⟨3852, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.node 1197 ⟨3852, 1792, 5024000, true, true, .inPtr⟩ (AbsTree.node 1177 ⟨3853, 1537, 5024000, true, true, .inPtr⟩ (AbsTree.node 1166 ⟨3853, 1025, 5024000, true, true, .inPtr⟩ (AbsTree.node 1163 ⟨3853, 1025, 5024000, true, true, .inPtr⟩ (AbsTree.node 1159 ⟨3853, 1025, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1173 ⟨3853, 1537, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1189 ⟨3852, 1792, 5024000, true, true, .inPtr⟩ (AbsTree.node 1186 ⟨3853, 1793, 5024000, true, true, .inPtr⟩ (AbsTree.node 1182 ⟨3853, 1793, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1193 ⟨3852, 1792, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 1213 ⟨3852, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.node 1207 ⟨3852, 1792, 5024000, true, true, .inPtr⟩ (AbsTree.node 1204 ⟨3852, 1792, 5024000, true, true, .inPtr⟩ (AbsTree.node 1200 ⟨3852, 1792, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1210 ⟨3852, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1226 ⟨3853, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.node 1219 ⟨3852, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 1230 ⟨3853, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))) (AbsTree.node 1278 ⟨7951, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.node 1258 ⟨3853, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.node 1251 ⟨3853, 1537, 5024000, true, true, .inPtr⟩ (AbsTree.node 1246 ⟨3852, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.node 1240 ⟨3852, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1255 ⟨3853, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1272 ⟨3855, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.node 1268 ⟨3853, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.node 1262 ⟨3853, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1275 ⟨3855, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 1302 ⟨7951, 5633, 5024128, true, true, .inPtr⟩ (AbsTree.node 1294 ⟨7951, 5633, 5024128, true, true, .inPtr⟩ (AbsTree.node 1289 ⟨7951, 5633, 5024128, true, true, .inPtr⟩ (AbsTree.node 1285 ⟨7951, 5633, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1299 ⟨7951, 5633, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1309 ⟨16142, 13824, 5024128, true, true, .inPtr⟩ (AbsTree.node 1305 ⟨7950, 5632, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 1313 ⟨16142, 13824, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))))
private def httpSub_8 : AbsTree := AbsTree.node 1404 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1353 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1332 ⟨65294, 32256, 5024128, true, true, .inPtr⟩ (AbsTree.node 1326 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1323 ⟨65294, 62976, 5024128, true, true, .inPtr⟩ (AbsTree.node 1320 ⟨32526, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1329 ⟨65294, 32256, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1345 ⟨65295, 32256, 5024128, true, true, .inPtr⟩ (AbsTree.node 1341 ⟨65295, 32257, 5024128, true, true, .inPtr⟩ (AbsTree.node 1338 ⟨65294, 32256, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1349 ⟨65295, 32256, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 1376 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1366 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1360 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1356 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1372 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1392 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1388 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1382 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1398 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))) (AbsTree.node 1456 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1430 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1420 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1414 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1408 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1424 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1446 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1440 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1436 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1452 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 1484 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1472 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1468 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1462 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1478 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1494 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1488 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 1500 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))))
private def httpSub_9 : AbsTree := AbsTree.node 1600 ⟨65295, 30209, 5024132, true, true, .inPtr⟩ (AbsTree.node 1558 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1532 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1520 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1516 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1510 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1526 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1548 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1542 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1536 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1552 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 1583 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1574 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1568 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1564 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1580 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1593 ⟨65295, 30209, 5024132, true, true, .inPtr⟩ (AbsTree.node 1589 ⟨65295, 30209, 5024128, true, true, .inPtr⟩ (AbsTree.node 1586 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1597 ⟨65295, 30209, 5024132, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))) (AbsTree.node 1646 ⟨3853, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.node 1620 ⟨3853, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.node 1612 ⟨65295, 30209, 5024132, true, true, .inPtr⟩ (AbsTree.node 1608 ⟨65295, 30209, 5024132, true, true, .inPtr⟩ (AbsTree.node 1606 ⟨65295, 30209, 5024132, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1615 ⟨65295, 30209, 5024132, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1638 ⟨3853, 1536, 5024128, true, true, .inPtr⟩ (AbsTree.node 1631 ⟨3853, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.node 1625 ⟨3853, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1642 ⟨3853, 1536, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 1673 ⟨3853, 1537, 5024000, true, true, .inPtr⟩ (AbsTree.node 1662 ⟨3852, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.node 1657 ⟨3852, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.node 1650 ⟨3853, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1668 ⟨3852, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1680 ⟨3853, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.node 1677 ⟨3853, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 1684 ⟨3853, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))))
private def httpSub_10 : AbsTree := AbsTree.node 1767 ⟨65295, 32256, 5024128, true, true, .inPtr⟩ (AbsTree.node 1731 ⟨16142, 13824, 5024128, true, true, .inPtr⟩ (AbsTree.node 1711 ⟨7951, 5633, 5024128, true, true, .inPtr⟩ (AbsTree.node 1700 ⟨7951, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.node 1697 ⟨3855, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.node 1694 ⟨3855, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1707 ⟨7951, 5633, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1724 ⟨7951, 5633, 5024128, true, true, .inPtr⟩ (AbsTree.node 1721 ⟨7951, 5633, 5024128, true, true, .inPtr⟩ (AbsTree.node 1716 ⟨7951, 5633, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1727 ⟨7950, 5632, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 1748 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1742 ⟨32526, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1738 ⟨16142, 13824, 5024128, true, true, .inPtr⟩ (AbsTree.node 1735 ⟨16142, 13824, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1745 ⟨65294, 62976, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1760 ⟨65294, 32256, 5024128, true, true, .inPtr⟩ (AbsTree.node 1754 ⟨65294, 32256, 5024128, true, true, .inPtr⟩ (AbsTree.node 1751 ⟨65294, 32256, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1763 ⟨65295, 32257, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))) (AbsTree.node 1814 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1788 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1778 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1775 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1771 ⟨65295, 32256, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1782 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1804 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1798 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1794 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1810 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 1842 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1830 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1826 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1820 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1836 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1852 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1846 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 1858 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))))
private def httpSub_11 : AbsTree := AbsTree.node 1964 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1916 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1890 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1878 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1874 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1868 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1884 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1906 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1900 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1894 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1910 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 1942 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1932 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1926 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1922 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1938 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 1954 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1948 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 1958 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))) (AbsTree.node 2018 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1990 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1980 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1974 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1970 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 1986 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2006 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 2002 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 1996 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2012 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 2044 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 2034 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 2028 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 2022 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2038 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2053 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.node 2050 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 2056 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))))
private def httpSub_12 : AbsTree := AbsTree.node 2155 ⟨3852, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 2101 ⟨3853, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.node 2078 ⟨65295, 30209, 5024132, true, true, .inPtr⟩ (AbsTree.node 2070 ⟨65295, 30209, 5024132, true, true, .inPtr⟩ (AbsTree.node 2067 ⟨65295, 30209, 5024132, true, true, .inPtr⟩ (AbsTree.node 2063 ⟨65295, 30209, 5024132, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2076 ⟨65295, 30209, 5024132, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2090 ⟨3853, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.node 2085 ⟨65295, 30209, 5024132, true, true, .inPtr⟩ (AbsTree.node 2082 ⟨65295, 30209, 5024132, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2095 ⟨3853, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 2131 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 2119 ⟨3852, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.node 2112 ⟨3853, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.node 2108 ⟨3853, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2124 ⟨3853, 1025, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2147 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 2140 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 2135 ⟨3852, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2151 ⟨3852, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))) (AbsTree.node 2192 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.node 2175 ⟨3852, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 2167 ⟨3852, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 2163 ⟨3852, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 2159 ⟨3852, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2171 ⟨3852, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2183 ⟨3853, 1025, 5024000, true, true, .inPtr⟩ (AbsTree.node 2181 ⟨3853, 1025, 5024000, true, true, .inPtr⟩ (AbsTree.node 2177 ⟨3853, 1025, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2187 ⟨3853, 1025, 5028096, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 2218 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.node 2208 ⟨3852, 1540, 5024000, true, true, .inPtr⟩ (AbsTree.node 2203 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 2199 ⟨3853, 1540, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2215 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2229 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.node 2224 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 2233 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))))
private def httpSub_13 : AbsTree := AbsTree.node 2330 ⟨3853, 1284, 5024000, true, true, .inPtr⟩ (AbsTree.node 2286 ⟨3852, 1540, 5024000, true, true, .inPtr⟩ (AbsTree.node 2262 ⟨3853, 1540, 5024000, true, true, .inPtr⟩ (AbsTree.node 2251 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.node 2245 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.node 2242 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2258 ⟨3853, 1540, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2278 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.node 2272 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.node 2267 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2283 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 2307 ⟨3852, 1284, 5024000, true, true, .inPtr⟩ (AbsTree.node 2299 ⟨3852, 1796, 5024000, true, true, .inPtr⟩ (AbsTree.node 2293 ⟨3852, 1796, 5024000, true, true, .inPtr⟩ (AbsTree.node 2290 ⟨3852, 1796, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2303 ⟨3852, 1284, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2322 ⟨3852, 1284, 5024000, true, true, .inPtr⟩ (AbsTree.node 2316 ⟨3852, 1284, 5024000, true, true, .inPtr⟩ (AbsTree.node 2311 ⟨3852, 1284, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2326 ⟨3853, 1284, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))))) (AbsTree.node 2379 ⟨3853, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.node 2357 ⟨3852, 1284, 5024000, true, true, .inPtr⟩ (AbsTree.node 2346 ⟨3852, 1284, 5024000, true, true, .inPtr⟩ (AbsTree.node 2340 ⟨3852, 1284, 5024000, true, true, .inPtr⟩ (AbsTree.node 2335 ⟨3852, 1284, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2350 ⟨3853, 1284, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2370 ⟨3853, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.node 2366 ⟨3853, 1540, 5024000, true, true, .inPtr⟩ (AbsTree.node 2362 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2373 ⟨3853, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 2401 ⟨3853, 1797, 5024000, true, true, .inPtr⟩ (AbsTree.node 2391 ⟨3852, 1792, 5024000, true, true, .inPtr⟩ (AbsTree.node 2387 ⟨3852, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.node 2384 ⟨3853, 1536, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2394 ⟨3853, 1793, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2407 ⟨3853, 1284, 5024000, true, true, .inPtr⟩ (AbsTree.node 2404 ⟨3853, 1796, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 2410 ⟨3853, 1284, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))))
private def httpSub_14 : AbsTree := AbsTree.node 2499 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 2457 ⟨3852, 768, 5024000, true, true, .inPtr⟩ (AbsTree.node 2439 ⟨3852, 1280, 5024000, true, true, .inPtr⟩ (AbsTree.node 2432 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 2427 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.node 2423 ⟨3853, 1284, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2435 ⟨3852, 1024, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2451 ⟨3852, 1792, 5024000, true, true, .inPtr⟩ (AbsTree.node 2447 ⟨3852, 1280, 5024000, true, true, .inPtr⟩ (AbsTree.node 2444 ⟨3852, 1280, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2454 ⟨3852, 1792, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 2479 ⟨3853, 768, 5024000, true, true, .inPtr⟩ (AbsTree.node 2471 ⟨3853, 769, 5024000, true, true, .inPtr⟩ (AbsTree.node 2466 ⟨3852, 768, 5024000, true, true, .inPtr⟩ (AbsTree.node 2460 ⟨3852, 768, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2475 ⟨3853, 769, 5024000, true, true, .inPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2490 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 2487 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 2483 ⟨1804, 0, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2494 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))))) (AbsTree.node 2559 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 2529 ⟨1805, 1, 4229120, true, true, .none⟩ (AbsTree.node 2518 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 2510 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 2504 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2524 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2545 ⟨1805, 1, 4229120, true, true, .none⟩ (AbsTree.node 2539 ⟨1805, 1, 4229120, true, true, .none⟩ (AbsTree.node 2536 ⟨1805, 1, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2552 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 2582 ⟨1804, 0, 4229120, true, true, .none⟩ (AbsTree.node 2576 ⟨1805, 1, 4229120, true, true, .none⟩ (AbsTree.node 2569 ⟨1805, 1, 4229120, true, true, .none⟩ (AbsTree.node 2564 ⟨1805, 1, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2579 ⟨1805, 1, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2591 ⟨1805, 257, 4229120, true, true, .none⟩ (AbsTree.node 2586 ⟨1804, 256, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 2598 ⟨1805, 257, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)))))
private def httpSub_15 : AbsTree := AbsTree.node 2700 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 2644 ⟨1805, 769, 4229120, true, true, .none⟩ (AbsTree.node 2617 ⟨1804, 768, 4229120, true, true, .none⟩ (AbsTree.node 2611 ⟨1804, 1792, 4229120, true, true, .none⟩ (AbsTree.node 2608 ⟨1804, 768, 4229120, true, true, .none⟩ (AbsTree.node 2604 ⟨1804, 256, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2614 ⟨1804, 768, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2637 ⟨1805, 768, 4229120, true, true, .none⟩ (AbsTree.node 2630 ⟨1805, 768, 4229120, true, true, .none⟩ (AbsTree.node 2623 ⟨1804, 768, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2642 ⟨1804, 768, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 2674 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 2661 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 2656 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 2651 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2667 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2686 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 2681 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 2693 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf))))) (AbsTree.node 2758 ⟨1805, 0, 4229120, true, true, .outPtr⟩ (AbsTree.node 2730 ⟨1805, 0, 4229120, true, true, .outPtr⟩ (AbsTree.node 2716 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 2709 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.node 2705 ⟨1805, 0, 4229120, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2723 ⟨1805, 0, 4229120, true, true, .outPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2747 ⟨1805, 0, 4229120, true, true, .outPtr⟩ (AbsTree.node 2740 ⟨1805, 0, 4229120, true, true, .outPtr⟩ (AbsTree.node 2733 ⟨1805, 0, 4229120, true, true, .outPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2751 ⟨1805, 0, 4229120, true, true, .outPtr⟩ (AbsTree.leaf) (AbsTree.leaf)))) (AbsTree.node 2787 ⟨1805, 0, 4229120, true, true, .outPtr⟩ (AbsTree.node 2776 ⟨1805, 0, 4229120, true, true, .outPtr⟩ (AbsTree.node 2769 ⟨1805, 0, 4229120, true, true, .outPtr⟩ (AbsTree.node 2765 ⟨1805, 0, 4229120, true, true, .outPtr⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.leaf)) (AbsTree.node 2783 ⟨1805, 0, 4229120, true, true, .outPtr⟩ (AbsTree.leaf) (AbsTree.leaf))) (AbsTree.node 2799 ⟨1805, 768, 0, true, true, .none⟩ (AbsTree.node 2792 ⟨1804, 768, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)) (AbsTree.node 2806 ⟨269, 0, 0, true, true, .none⟩ (AbsTree.leaf) (AbsTree.leaf)))))
private def httpRelocTree : AbsTree := AbsTree.node 1316 ⟨16142, 13824, 5024128, true, true, .inPtr⟩ (AbsTree.node 664 ⟨16142, 9216, 5024000, true, true, .inPtr⟩ (AbsTree.node 355 ⟨1805, 769, 4499712, true, true, .inPtr⟩ (AbsTree.node 192 ⟨1805, 769, 40994384, true, true, .none⟩ (httpSub_0) (httpSub_1)) (AbsTree.node 512 ⟨3853, 1024, 5024000, true, true, .inPtr⟩ (httpSub_2) (httpSub_3))) (AbsTree.node 982 ⟨65295, 62982, 5024000, true, true, .inPtr⟩ (AbsTree.node 833 ⟨65295, 63235, 5024002, true, true, .inPtr⟩ (httpSub_4) (httpSub_5)) (AbsTree.node 1155 ⟨3853, 1025, 5024000, true, true, .inPtr⟩ (httpSub_6) (httpSub_7)))) (AbsTree.node 2059 ⟨65295, 30209, 5024128, true, true, .inPtr⟩ (AbsTree.node 1690 ⟨3853, 1537, 5024128, true, true, .inPtr⟩ (AbsTree.node 1504 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (httpSub_8) (httpSub_9)) (AbsTree.node 1862 ⟨65294, 30208, 5024128, true, true, .inPtr⟩ (httpSub_10) (httpSub_11))) (AbsTree.node 2416 ⟨3853, 1284, 5024000, true, true, .inPtr⟩ (AbsTree.node 2238 ⟨3853, 1541, 5024000, true, true, .inPtr⟩ (httpSub_12) (httpSub_13)) (AbsTree.node 2601 ⟨1805, 257, 4229120, true, true, .none⟩ (httpSub_14) (httpSub_15))))

private def httpList_0 : List (Nat × AbsState) := [
  (31, ⟨12, 0, 0, false, false, .none⟩),
  (34, ⟨268, 0, 0, false, false, .none⟩),
  (41, ⟨268, 0, 0, false, false, .none⟩),
  (48, ⟨269, 0, 0, false, true, .none⟩),
  (55, ⟨269, 0, 0, false, true, .none⟩),
  (59, ⟨269, 0, 0, true, true, .none⟩),
  (65, ⟨269, 0, 0, true, true, .none⟩),
  (70, ⟨269, 1, 0, true, true, .none⟩),
  (77, ⟨269, 1, 0, true, true, .none⟩),
  (80, ⟨269, 1, 0, true, true, .none⟩),
  (83, ⟨268, 0, 0, true, true, .none⟩),
  (87, ⟨268, 256, 0, true, true, .none⟩),
  (98, ⟨268, 256, 0, true, true, .none⟩),
  (101, ⟨268, 256, 0, true, true, .none⟩),
  (105, ⟨780, 768, 0, true, true, .none⟩),
  (108, ⟨1804, 1792, 0, true, true, .none⟩),
  (111, ⟨1804, 768, 0, true, true, .none⟩),
  (114, ⟨1804, 768, 0, true, true, .none⟩),
  (120, ⟨1804, 768, 0, true, true, .none⟩),
  (122, ⟨1805, 769, 0, true, true, .none⟩),
  (126, ⟨1805, 769, 64, true, true, .none⟩),
  (128, ⟨1805, 769, 64, true, true, .none⟩),
  (135, ⟨1805, 769, 4194368, true, true, .none⟩),
  (137, ⟨1805, 769, 4194368, true, true, .none⟩),
  (141, ⟨1805, 769, 4195392, true, true, .none⟩),
  (143, ⟨1805, 769, 4195392, true, true, .none⟩),
  (147, ⟨1805, 769, 4195408, true, true, .none⟩),
  (149, ⟨1805, 769, 4195408, true, true, .none⟩),
  (156, ⟨1805, 769, 5243984, true, true, .none⟩),
  (158, ⟨1805, 769, 5243984, true, true, .none⟩),
  (165, ⟨1805, 769, 7341136, true, true, .none⟩),
  (167, ⟨1805, 769, 7341136, true, true, .none⟩),
  (174, ⟨1805, 769, 40895568, true, true, .none⟩),
  (176, ⟨1805, 769, 40895568, true, true, .none⟩),
  (180, ⟨1805, 769, 40928336, true, true, .none⟩),
  (182, ⟨1805, 769, 40928336, true, true, .none⟩),
  (186, ⟨1805, 769, 40928848, true, true, .none⟩),
  (188, ⟨1805, 769, 40928848, true, true, .none⟩),
  (192, ⟨1805, 769, 40994384, true, true, .none⟩),
  (194, ⟨1805, 769, 40994384, true, true, .none⟩)
]
private def httpList_1 : List (Nat × AbsState) := [
  (201, ⟨1805, 769, 41125456, true, true, .none⟩),
  (203, ⟨1805, 769, 41125456, true, true, .none⟩),
  (207, ⟨1805, 769, 41127504, true, true, .none⟩),
  (209, ⟨1805, 769, 41127504, true, true, .none⟩),
  (213, ⟨1805, 769, 41131600, true, true, .none⟩),
  (215, ⟨1805, 769, 41131600, true, true, .none⟩),
  (219, ⟨1805, 0, 4229120, true, true, .none⟩),
  (223, ⟨1805, 0, 4229120, true, true, .none⟩),
  (230, ⟨1805, 0, 4229120, true, true, .none⟩),
  (233, ⟨1805, 0, 4229120, true, true, .none⟩),
  (239, ⟨1805, 0, 4229120, true, true, .none⟩),
  (244, ⟨1805, 0, 4229120, true, true, .none⟩),
  (247, ⟨1804, 0, 4229120, true, true, .none⟩),
  (251, ⟨1804, 256, 4229120, true, true, .none⟩),
  (259, ⟨1804, 256, 4229120, true, true, .none⟩),
  (262, ⟨1804, 256, 4229120, true, true, .none⟩),
  (266, ⟨1804, 768, 4229120, true, true, .none⟩),
  (269, ⟨1804, 1792, 4229120, true, true, .none⟩),
  (272, ⟨1804, 768, 4229120, true, true, .none⟩),
  (275, ⟨1804, 768, 4229120, true, true, .none⟩),
  (281, ⟨1804, 768, 4229120, true, true, .none⟩),
  (285, ⟨1804, 512, 4229120, true, true, .none⟩),
  (292, ⟨1804, 768, 4229120, true, true, .none⟩),
  (296, ⟨1804, 768, 4229120, true, true, .inPtr⟩),
  (301, ⟨1805, 769, 4229120, true, true, .inPtr⟩),
  (305, ⟨1805, 769, 4229376, true, true, .inPtr⟩),
  (310, ⟨1805, 769, 4229376, true, true, .inPtr⟩),
  (313, ⟨1804, 768, 4229376, true, true, .inPtr⟩),
  (317, ⟨1804, 768, 4229376, true, true, .inPtr⟩),
  (322, ⟨1804, 768, 4229376, true, true, .inPtr⟩),
  (325, ⟨1804, 768, 4229376, true, true, .inPtr⟩),
  (328, ⟨1805, 769, 4229376, true, true, .inPtr⟩),
  (335, ⟨1805, 769, 4491520, true, true, .inPtr⟩),
  (340, ⟨1805, 769, 4491520, true, true, .inPtr⟩),
  (343, ⟨1804, 768, 4491520, true, true, .inPtr⟩),
  (346, ⟨1805, 769, 4491520, true, true, .inPtr⟩),
  (350, ⟨1805, 769, 4499712, true, true, .inPtr⟩),
  (355, ⟨1805, 769, 4499712, true, true, .inPtr⟩),
  (358, ⟨1804, 768, 4499712, true, true, .inPtr⟩),
  (361, ⟨1805, 769, 4499712, true, true, .inPtr⟩)
]
private def httpList_2 : List (Nat × AbsState) := [
  (368, ⟨1805, 769, 5024000, true, true, .inPtr⟩),
  (373, ⟨1805, 769, 5024000, true, true, .inPtr⟩),
  (376, ⟨1804, 768, 5024000, true, true, .inPtr⟩),
  (380, ⟨1804, 768, 5024000, true, true, .inPtr⟩),
  (387, ⟨1805, 769, 5024000, true, true, .inPtr⟩),
  (391, ⟨1805, 773, 5024000, true, true, .inPtr⟩),
  (394, ⟨1805, 772, 5024000, true, true, .inPtr⟩),
  (397, ⟨1805, 772, 5024000, true, true, .inPtr⟩),
  (400, ⟨1805, 772, 5024000, true, true, .inPtr⟩),
  (407, ⟨1805, 772, 5024000, true, true, .inPtr⟩),
  (410, ⟨1805, 772, 5024000, true, true, .inPtr⟩),
  (413, ⟨3853, 772, 5024000, true, true, .inPtr⟩),
  (417, ⟨3853, 772, 5024000, true, true, .inPtr⟩),
  (420, ⟨3852, 772, 5024000, true, true, .inPtr⟩),
  (424, ⟨3852, 1796, 5024000, true, true, .inPtr⟩),
  (427, ⟨3852, 3844, 5024000, true, true, .inPtr⟩),
  (430, ⟨3852, 1796, 5024000, true, true, .inPtr⟩),
  (433, ⟨3852, 1540, 5024000, true, true, .inPtr⟩),
  (436, ⟨3852, 1540, 5024000, true, true, .inPtr⟩),
  (439, ⟨3852, 1540, 5024000, true, true, .inPtr⟩),
  (445, ⟨3852, 1540, 5024000, true, true, .inPtr⟩),
  (452, ⟨3853, 1540, 5024000, true, true, .inPtr⟩),
  (456, ⟨3853, 1540, 5024000, true, true, .inPtr⟩),
  (461, ⟨3852, 1540, 5024000, true, true, .inPtr⟩),
  (466, ⟨3852, 1540, 5024000, true, true, .inPtr⟩),
  (472, ⟨3852, 1540, 5024000, true, true, .inPtr⟩),
  (476, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (479, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (485, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (487, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (491, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (495, ⟨3853, 1029, 5024000, true, true, .inPtr⟩),
  (499, ⟨3853, 1029, 5024000, true, true, .inPtr⟩),
  (502, ⟨3853, 1028, 5024000, true, true, .inPtr⟩),
  (506, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (509, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (512, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (517, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (523, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (528, ⟨3853, 1024, 5024000, true, true, .inPtr⟩)
]
private def httpList_3 : List (Nat × AbsState) := [
  (534, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (538, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (542, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (545, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (548, ⟨3855, 1024, 5024000, true, true, .inPtr⟩),
  (552, ⟨3855, 1024, 5024000, true, true, .inPtr⟩),
  (556, ⟨3855, 1024, 5024000, true, true, .inPtr⟩),
  (563, ⟨3855, 0, 5024000, true, true, .inPtr⟩),
  (566, ⟨3855, 0, 5024000, true, true, .inPtr⟩),
  (573, ⟨3855, 0, 5024000, true, true, .inPtr⟩),
  (577, ⟨3855, 0, 5024000, true, true, .inPtr⟩),
  (580, ⟨7951, 0, 5024000, true, true, .inPtr⟩),
  (583, ⟨7951, 0, 5024000, true, true, .inPtr⟩),
  (588, ⟨7951, 1, 5024000, true, true, .inPtr⟩),
  (591, ⟨7951, 1, 5024000, true, true, .inPtr⟩),
  (594, ⟨7950, 0, 5024000, true, true, .inPtr⟩),
  (598, ⟨7950, 512, 5024000, true, true, .inPtr⟩),
  (603, ⟨7951, 513, 5024000, true, true, .inPtr⟩),
  (606, ⟨7951, 513, 5024000, true, true, .inPtr⟩),
  (609, ⟨7950, 512, 5024000, true, true, .inPtr⟩),
  (612, ⟨7950, 514, 5024000, true, true, .inPtr⟩),
  (619, ⟨7950, 514, 5024000, true, true, .inPtr⟩),
  (622, ⟨7950, 514, 5024000, true, true, .inPtr⟩),
  (626, ⟨16142, 8706, 5024000, true, true, .inPtr⟩),
  (630, ⟨16142, 8706, 5024000, true, true, .inPtr⟩),
  (633, ⟨16142, 8706, 5024000, true, true, .inPtr⟩),
  (637, ⟨16142, 9730, 5024000, true, true, .inPtr⟩),
  (640, ⟨16142, 13826, 5024000, true, true, .inPtr⟩),
  (643, ⟨16142, 9730, 5024000, true, true, .inPtr⟩),
  (646, ⟨16142, 9218, 5024000, true, true, .inPtr⟩),
  (649, ⟨16142, 9218, 5024000, true, true, .inPtr⟩),
  (652, ⟨16142, 9216, 5024000, true, true, .inPtr⟩),
  (655, ⟨16142, 9216, 5024000, true, true, .inPtr⟩),
  (658, ⟨16142, 9216, 5024000, true, true, .inPtr⟩),
  (664, ⟨16142, 9216, 5024000, true, true, .inPtr⟩),
  (667, ⟨16142, 9216, 5024000, true, true, .inPtr⟩),
  (674, ⟨16142, 9728, 5024000, true, true, .inPtr⟩),
  (677, ⟨16142, 8704, 5024000, true, true, .inPtr⟩),
  (681, ⟨16142, 8704, 5024000, true, true, .inPtr⟩),
  (684, ⟨16142, 8704, 5024000, true, true, .inPtr⟩)
]
private def httpList_4 : List (Nat × AbsState) := [
  (691, ⟨16142, 8706, 5024000, true, true, .inPtr⟩),
  (694, ⟨16142, 8706, 5024000, true, true, .inPtr⟩),
  (698, ⟨16142, 8706, 5024000, true, true, .inPtr⟩),
  (701, ⟨16142, 8706, 5024000, true, true, .inPtr⟩),
  (708, ⟨16142, 12802, 5024000, true, true, .inPtr⟩),
  (711, ⟨16142, 12802, 5024000, true, true, .inPtr⟩),
  (715, ⟨16142, 12802, 5024000, true, true, .inPtr⟩),
  (718, ⟨16142, 4610, 5024000, true, true, .inPtr⟩),
  (725, ⟨16142, 12802, 5024000, true, true, .inPtr⟩),
  (728, ⟨16142, 12802, 5024000, true, true, .inPtr⟩),
  (732, ⟨16142, 12802, 5024000, true, true, .inPtr⟩),
  (735, ⟨32526, 12802, 5024000, true, true, .inPtr⟩),
  (742, ⟨32526, 29186, 5024000, true, true, .inPtr⟩),
  (745, ⟨32526, 29186, 5024000, true, true, .inPtr⟩),
  (749, ⟨32526, 29186, 5024000, true, true, .inPtr⟩),
  (752, ⟨65294, 29186, 5024000, true, true, .inPtr⟩),
  (759, ⟨65294, 61954, 5024000, true, true, .inPtr⟩),
  (762, ⟨65294, 61954, 5024000, true, true, .inPtr⟩),
  (766, ⟨65294, 61954, 5024000, true, true, .inPtr⟩),
  (769, ⟨65295, 61954, 5024000, true, true, .inPtr⟩),
  (776, ⟨65295, 61955, 5024000, true, true, .inPtr⟩),
  (780, ⟨65295, 61955, 5024002, true, true, .inPtr⟩),
  (783, ⟨65295, 61955, 5024002, true, true, .inPtr⟩),
  (787, ⟨65295, 61955, 5024002, true, true, .inPtr⟩),
  (790, ⟨65295, 61955, 5024002, true, true, .inPtr⟩),
  (797, ⟨65295, 62211, 5024002, true, true, .inPtr⟩),
  (801, ⟨65295, 62211, 5024002, true, true, .inPtr⟩),
  (806, ⟨65295, 63235, 5024002, true, true, .inPtr⟩),
  (810, ⟨65295, 63235, 5024002, true, true, .inPtr⟩),
  (815, ⟨65295, 63235, 5024002, true, true, .inPtr⟩),
  (819, ⟨65295, 63235, 5024002, true, true, .inPtr⟩),
  (824, ⟨65295, 63235, 5024002, true, true, .inPtr⟩),
  (828, ⟨65295, 63235, 5024002, true, true, .inPtr⟩),
  (833, ⟨65295, 63235, 5024002, true, true, .inPtr⟩),
  (837, ⟨65295, 63235, 5024002, true, true, .inPtr⟩),
  (842, ⟨65295, 63235, 5024002, true, true, .inPtr⟩),
  (846, ⟨65295, 63235, 5024002, true, true, .inPtr⟩),
  (851, ⟨65295, 63235, 5024002, true, true, .inPtr⟩),
  (855, ⟨65295, 63235, 5024002, true, true, .inPtr⟩),
  (859, ⟨65295, 63239, 5024002, true, true, .inPtr⟩)
]
private def httpList_5 : List (Nat × AbsState) := [
  (864, ⟨65295, 63239, 5024002, true, true, .inPtr⟩),
  (868, ⟨65295, 63239, 5024002, true, true, .inPtr⟩),
  (873, ⟨65295, 63239, 5024002, true, true, .inPtr⟩),
  (877, ⟨65295, 63239, 5024002, true, true, .inPtr⟩),
  (881, ⟨65295, 63239, 5024002, true, true, .inPtr⟩),
  (884, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (888, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (892, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (895, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (899, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (903, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (906, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (910, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (914, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (917, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (920, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (924, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (927, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (931, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (935, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (938, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (942, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (946, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (949, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (953, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (958, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (961, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (965, ⟨65294, 63238, 5024002, true, true, .inPtr⟩),
  (968, ⟨65295, 63239, 5024002, true, true, .inPtr⟩),
  (971, ⟨65295, 63238, 5024002, true, true, .inPtr⟩),
  (975, ⟨65295, 63238, 5024000, true, true, .inPtr⟩),
  (979, ⟨65295, 62982, 5024000, true, true, .inPtr⟩),
  (982, ⟨65295, 62982, 5024000, true, true, .inPtr⟩),
  (985, ⟨65295, 62470, 5024000, true, true, .inPtr⟩),
  (988, ⟨65295, 62470, 5024000, true, true, .inPtr⟩),
  (991, ⟨65295, 62470, 5024000, true, true, .inPtr⟩),
  (994, ⟨65295, 62470, 5024000, true, true, .inPtr⟩),
  (997, ⟨65295, 62470, 5024000, true, true, .inPtr⟩),
  (1000, ⟨65295, 62470, 5024000, true, true, .inPtr⟩),
  (1003, ⟨65295, 62470, 5024000, true, true, .inPtr⟩)
]
private def httpList_6 : List (Nat × AbsState) := [
  (1006, ⟨65295, 62470, 5024000, true, true, .inPtr⟩),
  (1009, ⟨65295, 62470, 5024000, true, true, .inPtr⟩),
  (1012, ⟨65295, 62470, 5024000, true, true, .inPtr⟩),
  (1015, ⟨65295, 62470, 5024000, true, true, .inPtr⟩),
  (1021, ⟨65295, 62470, 5024000, true, true, .inPtr⟩),
  (1028, ⟨65295, 62470, 5024000, true, true, .inPtr⟩),
  (1032, ⟨65295, 62470, 5024000, true, true, .inPtr⟩),
  (1037, ⟨16142, 9216, 5024000, true, true, .inPtr⟩),
  (1044, ⟨16143, 9216, 5024000, true, true, .inPtr⟩),
  (1048, ⟨16143, 9216, 5024000, true, true, .inPtr⟩),
  (1053, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (1060, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (1064, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (1069, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (1073, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (1079, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (1084, ⟨3853, 1025, 5024000, true, true, .inPtr⟩),
  (1091, ⟨3853, 1025, 5024000, true, true, .inPtr⟩),
  (1095, ⟨3853, 1025, 5024000, true, true, .inPtr⟩),
  (1099, ⟨3853, 1025, 5024000, true, true, .inPtr⟩),
  (1106, ⟨3853, 1025, 5024000, true, true, .inPtr⟩),
  (1111, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (1116, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (1122, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (1126, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (1130, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (1133, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (1137, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (1142, ⟨3853, 1025, 5024000, true, true, .inPtr⟩),
  (1146, ⟨3853, 1025, 5024000, true, true, .inPtr⟩),
  (1149, ⟨3853, 1025, 5024000, true, true, .inPtr⟩),
  (1155, ⟨3853, 1025, 5024000, true, true, .inPtr⟩),
  (1159, ⟨3853, 1025, 5024000, true, true, .inPtr⟩),
  (1163, ⟨3853, 1025, 5024000, true, true, .inPtr⟩),
  (1166, ⟨3853, 1025, 5024000, true, true, .inPtr⟩),
  (1173, ⟨3853, 1537, 5024000, true, true, .inPtr⟩),
  (1177, ⟨3853, 1537, 5024000, true, true, .inPtr⟩),
  (1182, ⟨3853, 1793, 5024000, true, true, .inPtr⟩),
  (1186, ⟨3853, 1793, 5024000, true, true, .inPtr⟩),
  (1189, ⟨3852, 1792, 5024000, true, true, .inPtr⟩)
]
private def httpList_7 : List (Nat × AbsState) := [
  (1193, ⟨3852, 1792, 5024000, true, true, .inPtr⟩),
  (1197, ⟨3852, 1792, 5024000, true, true, .inPtr⟩),
  (1200, ⟨3852, 1792, 5024000, true, true, .inPtr⟩),
  (1204, ⟨3852, 1792, 5024000, true, true, .inPtr⟩),
  (1207, ⟨3852, 1792, 5024000, true, true, .inPtr⟩),
  (1210, ⟨3852, 1536, 5024000, true, true, .inPtr⟩),
  (1213, ⟨3852, 1536, 5024000, true, true, .inPtr⟩),
  (1219, ⟨3852, 1536, 5024000, true, true, .inPtr⟩),
  (1226, ⟨3853, 1536, 5024000, true, true, .inPtr⟩),
  (1230, ⟨3853, 1536, 5024000, true, true, .inPtr⟩),
  (1235, ⟨3852, 1536, 5024000, true, true, .inPtr⟩),
  (1240, ⟨3852, 1536, 5024000, true, true, .inPtr⟩),
  (1246, ⟨3852, 1536, 5024000, true, true, .inPtr⟩),
  (1251, ⟨3853, 1537, 5024000, true, true, .inPtr⟩),
  (1255, ⟨3853, 1537, 5024128, true, true, .inPtr⟩),
  (1258, ⟨3853, 1537, 5024128, true, true, .inPtr⟩),
  (1262, ⟨3853, 1537, 5024128, true, true, .inPtr⟩),
  (1268, ⟨3853, 1537, 5024128, true, true, .inPtr⟩),
  (1272, ⟨3855, 1537, 5024128, true, true, .inPtr⟩),
  (1275, ⟨3855, 1537, 5024128, true, true, .inPtr⟩),
  (1278, ⟨7951, 1537, 5024128, true, true, .inPtr⟩),
  (1285, ⟨7951, 5633, 5024128, true, true, .inPtr⟩),
  (1289, ⟨7951, 5633, 5024128, true, true, .inPtr⟩),
  (1294, ⟨7951, 5633, 5024128, true, true, .inPtr⟩),
  (1299, ⟨7951, 5633, 5024128, true, true, .inPtr⟩),
  (1302, ⟨7951, 5633, 5024128, true, true, .inPtr⟩),
  (1305, ⟨7950, 5632, 5024128, true, true, .inPtr⟩),
  (1309, ⟨16142, 13824, 5024128, true, true, .inPtr⟩),
  (1313, ⟨16142, 13824, 5024128, true, true, .inPtr⟩),
  (1316, ⟨16142, 13824, 5024128, true, true, .inPtr⟩),
  (1320, ⟨32526, 30208, 5024128, true, true, .inPtr⟩),
  (1323, ⟨65294, 62976, 5024128, true, true, .inPtr⟩),
  (1326, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1329, ⟨65294, 32256, 5024128, true, true, .inPtr⟩),
  (1332, ⟨65294, 32256, 5024128, true, true, .inPtr⟩),
  (1338, ⟨65294, 32256, 5024128, true, true, .inPtr⟩),
  (1341, ⟨65295, 32257, 5024128, true, true, .inPtr⟩),
  (1345, ⟨65295, 32256, 5024128, true, true, .inPtr⟩),
  (1349, ⟨65295, 32256, 5024128, true, true, .inPtr⟩),
  (1353, ⟨65294, 30208, 5024128, true, true, .inPtr⟩)
]
private def httpList_8 : List (Nat × AbsState) := [
  (1356, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1360, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1366, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1372, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1376, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1382, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1388, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1392, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1398, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1404, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1408, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1414, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1420, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1424, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1430, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1436, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1440, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1446, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1452, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1456, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1462, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1468, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1472, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1478, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1484, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1488, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1494, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1500, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1504, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1510, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1516, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1520, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1526, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1532, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1536, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1542, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1548, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1552, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1558, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1564, ⟨65294, 30208, 5024128, true, true, .inPtr⟩)
]
private def httpList_9 : List (Nat × AbsState) := [
  (1568, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1574, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1580, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1583, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1586, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1589, ⟨65295, 30209, 5024128, true, true, .inPtr⟩),
  (1593, ⟨65295, 30209, 5024132, true, true, .inPtr⟩),
  (1597, ⟨65295, 30209, 5024132, true, true, .inPtr⟩),
  (1600, ⟨65295, 30209, 5024132, true, true, .inPtr⟩),
  (1606, ⟨65295, 30209, 5024132, true, true, .inPtr⟩),
  (1608, ⟨65295, 30209, 5024132, true, true, .inPtr⟩),
  (1612, ⟨65295, 30209, 5024132, true, true, .inPtr⟩),
  (1615, ⟨65295, 30209, 5024132, true, true, .inPtr⟩),
  (1620, ⟨3853, 1537, 5024128, true, true, .inPtr⟩),
  (1625, ⟨3853, 1537, 5024128, true, true, .inPtr⟩),
  (1631, ⟨3853, 1537, 5024128, true, true, .inPtr⟩),
  (1638, ⟨3853, 1536, 5024128, true, true, .inPtr⟩),
  (1642, ⟨3853, 1536, 5024128, true, true, .inPtr⟩),
  (1646, ⟨3853, 1536, 5024000, true, true, .inPtr⟩),
  (1650, ⟨3853, 1536, 5024000, true, true, .inPtr⟩),
  (1657, ⟨3852, 1536, 5024000, true, true, .inPtr⟩),
  (1662, ⟨3852, 1536, 5024000, true, true, .inPtr⟩),
  (1668, ⟨3852, 1536, 5024000, true, true, .inPtr⟩),
  (1673, ⟨3853, 1537, 5024000, true, true, .inPtr⟩),
  (1677, ⟨3853, 1537, 5024128, true, true, .inPtr⟩),
  (1680, ⟨3853, 1537, 5024128, true, true, .inPtr⟩),
  (1684, ⟨3853, 1537, 5024128, true, true, .inPtr⟩),
  (1690, ⟨3853, 1537, 5024128, true, true, .inPtr⟩),
  (1694, ⟨3855, 1537, 5024128, true, true, .inPtr⟩),
  (1697, ⟨3855, 1537, 5024128, true, true, .inPtr⟩),
  (1700, ⟨7951, 1537, 5024128, true, true, .inPtr⟩),
  (1707, ⟨7951, 5633, 5024128, true, true, .inPtr⟩),
  (1711, ⟨7951, 5633, 5024128, true, true, .inPtr⟩),
  (1716, ⟨7951, 5633, 5024128, true, true, .inPtr⟩),
  (1721, ⟨7951, 5633, 5024128, true, true, .inPtr⟩),
  (1724, ⟨7951, 5633, 5024128, true, true, .inPtr⟩),
  (1727, ⟨7950, 5632, 5024128, true, true, .inPtr⟩),
  (1731, ⟨16142, 13824, 5024128, true, true, .inPtr⟩),
  (1735, ⟨16142, 13824, 5024128, true, true, .inPtr⟩),
  (1738, ⟨16142, 13824, 5024128, true, true, .inPtr⟩)
]
private def httpList_10 : List (Nat × AbsState) := [
  (1742, ⟨32526, 30208, 5024128, true, true, .inPtr⟩),
  (1745, ⟨65294, 62976, 5024128, true, true, .inPtr⟩),
  (1748, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1751, ⟨65294, 32256, 5024128, true, true, .inPtr⟩),
  (1754, ⟨65294, 32256, 5024128, true, true, .inPtr⟩),
  (1760, ⟨65294, 32256, 5024128, true, true, .inPtr⟩),
  (1763, ⟨65295, 32257, 5024128, true, true, .inPtr⟩),
  (1767, ⟨65295, 32256, 5024128, true, true, .inPtr⟩),
  (1771, ⟨65295, 32256, 5024128, true, true, .inPtr⟩),
  (1775, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1778, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1782, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1788, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1794, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1798, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1804, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1810, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1814, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1820, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1826, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1830, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1836, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1842, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1846, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1852, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1858, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1862, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1868, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1874, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1878, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1884, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1890, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1894, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1900, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1906, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1910, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1916, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1922, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1926, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1932, ⟨65294, 30208, 5024128, true, true, .inPtr⟩)
]
private def httpList_11 : List (Nat × AbsState) := [
  (1938, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1942, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1948, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1954, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1958, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1964, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1970, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1974, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1980, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1986, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1990, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (1996, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (2002, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (2006, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (2012, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (2018, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (2022, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (2028, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (2034, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (2038, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (2044, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (2050, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (2053, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (2056, ⟨65294, 30208, 5024128, true, true, .inPtr⟩),
  (2059, ⟨65295, 30209, 5024128, true, true, .inPtr⟩),
  (2063, ⟨65295, 30209, 5024132, true, true, .inPtr⟩),
  (2067, ⟨65295, 30209, 5024132, true, true, .inPtr⟩),
  (2070, ⟨65295, 30209, 5024132, true, true, .inPtr⟩),
  (2076, ⟨65295, 30209, 5024132, true, true, .inPtr⟩),
  (2078, ⟨65295, 30209, 5024132, true, true, .inPtr⟩),
  (2082, ⟨65295, 30209, 5024132, true, true, .inPtr⟩),
  (2085, ⟨65295, 30209, 5024132, true, true, .inPtr⟩),
  (2090, ⟨3853, 1537, 5024128, true, true, .inPtr⟩),
  (2095, ⟨3853, 1537, 5024128, true, true, .inPtr⟩),
  (2101, ⟨3853, 1537, 5024128, true, true, .inPtr⟩),
  (2108, ⟨3853, 1537, 5024128, true, true, .inPtr⟩),
  (2112, ⟨3853, 1537, 5024128, true, true, .inPtr⟩),
  (2119, ⟨3852, 1536, 5024000, true, true, .inPtr⟩),
  (2124, ⟨3853, 1025, 5024000, true, true, .inPtr⟩),
  (2131, ⟨3853, 1024, 5024000, true, true, .inPtr⟩)
]
private def httpList_12 : List (Nat × AbsState) := [
  (2135, ⟨3852, 1024, 5024000, true, true, .inPtr⟩),
  (2140, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (2147, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (2151, ⟨3852, 1024, 5024000, true, true, .inPtr⟩),
  (2155, ⟨3852, 1024, 5024000, true, true, .inPtr⟩),
  (2159, ⟨3852, 1024, 5024000, true, true, .inPtr⟩),
  (2163, ⟨3852, 1024, 5024000, true, true, .inPtr⟩),
  (2167, ⟨3852, 1024, 5024000, true, true, .inPtr⟩),
  (2171, ⟨3852, 1024, 5024000, true, true, .inPtr⟩),
  (2175, ⟨3852, 1024, 5024000, true, true, .inPtr⟩),
  (2177, ⟨3853, 1025, 5024000, true, true, .inPtr⟩),
  (2181, ⟨3853, 1025, 5024000, true, true, .inPtr⟩),
  (2183, ⟨3853, 1025, 5024000, true, true, .inPtr⟩),
  (2187, ⟨3853, 1025, 5028096, true, true, .inPtr⟩),
  (2192, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (2199, ⟨3853, 1540, 5024000, true, true, .inPtr⟩),
  (2203, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (2208, ⟨3852, 1540, 5024000, true, true, .inPtr⟩),
  (2215, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (2218, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (2224, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (2229, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (2233, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (2238, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (2242, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (2245, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (2251, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (2258, ⟨3853, 1540, 5024000, true, true, .inPtr⟩),
  (2262, ⟨3853, 1540, 5024000, true, true, .inPtr⟩),
  (2267, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (2272, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (2278, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (2283, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (2286, ⟨3852, 1540, 5024000, true, true, .inPtr⟩),
  (2290, ⟨3852, 1796, 5024000, true, true, .inPtr⟩),
  (2293, ⟨3852, 1796, 5024000, true, true, .inPtr⟩),
  (2299, ⟨3852, 1796, 5024000, true, true, .inPtr⟩),
  (2303, ⟨3852, 1284, 5024000, true, true, .inPtr⟩),
  (2307, ⟨3852, 1284, 5024000, true, true, .inPtr⟩),
  (2311, ⟨3852, 1284, 5024000, true, true, .inPtr⟩)
]
private def httpList_13 : List (Nat × AbsState) := [
  (2316, ⟨3852, 1284, 5024000, true, true, .inPtr⟩),
  (2322, ⟨3852, 1284, 5024000, true, true, .inPtr⟩),
  (2326, ⟨3853, 1284, 5024000, true, true, .inPtr⟩),
  (2330, ⟨3853, 1284, 5024000, true, true, .inPtr⟩),
  (2335, ⟨3852, 1284, 5024000, true, true, .inPtr⟩),
  (2340, ⟨3852, 1284, 5024000, true, true, .inPtr⟩),
  (2346, ⟨3852, 1284, 5024000, true, true, .inPtr⟩),
  (2350, ⟨3853, 1284, 5024000, true, true, .inPtr⟩),
  (2357, ⟨3852, 1284, 5024000, true, true, .inPtr⟩),
  (2362, ⟨3853, 1541, 5024000, true, true, .inPtr⟩),
  (2366, ⟨3853, 1540, 5024000, true, true, .inPtr⟩),
  (2370, ⟨3853, 1536, 5024000, true, true, .inPtr⟩),
  (2373, ⟨3853, 1536, 5024000, true, true, .inPtr⟩),
  (2379, ⟨3853, 1536, 5024000, true, true, .inPtr⟩),
  (2384, ⟨3853, 1536, 5024000, true, true, .inPtr⟩),
  (2387, ⟨3852, 1536, 5024000, true, true, .inPtr⟩),
  (2391, ⟨3852, 1792, 5024000, true, true, .inPtr⟩),
  (2394, ⟨3853, 1793, 5024000, true, true, .inPtr⟩),
  (2401, ⟨3853, 1797, 5024000, true, true, .inPtr⟩),
  (2404, ⟨3853, 1796, 5024000, true, true, .inPtr⟩),
  (2407, ⟨3853, 1284, 5024000, true, true, .inPtr⟩),
  (2410, ⟨3853, 1284, 5024000, true, true, .inPtr⟩),
  (2416, ⟨3853, 1284, 5024000, true, true, .inPtr⟩),
  (2423, ⟨3853, 1284, 5024000, true, true, .inPtr⟩),
  (2427, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (2432, ⟨3853, 1024, 5024000, true, true, .inPtr⟩),
  (2435, ⟨3852, 1024, 5024000, true, true, .inPtr⟩),
  (2439, ⟨3852, 1280, 5024000, true, true, .inPtr⟩),
  (2444, ⟨3852, 1280, 5024000, true, true, .inPtr⟩),
  (2447, ⟨3852, 1280, 5024000, true, true, .inPtr⟩),
  (2451, ⟨3852, 1792, 5024000, true, true, .inPtr⟩),
  (2454, ⟨3852, 1792, 5024000, true, true, .inPtr⟩),
  (2457, ⟨3852, 768, 5024000, true, true, .inPtr⟩),
  (2460, ⟨3852, 768, 5024000, true, true, .inPtr⟩),
  (2466, ⟨3852, 768, 5024000, true, true, .inPtr⟩),
  (2471, ⟨3853, 769, 5024000, true, true, .inPtr⟩),
  (2475, ⟨3853, 769, 5024000, true, true, .inPtr⟩),
  (2479, ⟨3853, 768, 5024000, true, true, .inPtr⟩),
  (2483, ⟨1804, 0, 4229120, true, true, .none⟩),
  (2487, ⟨1805, 0, 4229120, true, true, .none⟩)
]
private def httpList_14 : List (Nat × AbsState) := [
  (2490, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2494, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2499, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2504, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2510, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2518, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2524, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2529, ⟨1805, 1, 4229120, true, true, .none⟩),
  (2536, ⟨1805, 1, 4229120, true, true, .none⟩),
  (2539, ⟨1805, 1, 4229120, true, true, .none⟩),
  (2545, ⟨1805, 1, 4229120, true, true, .none⟩),
  (2552, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2559, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2564, ⟨1805, 1, 4229120, true, true, .none⟩),
  (2569, ⟨1805, 1, 4229120, true, true, .none⟩),
  (2576, ⟨1805, 1, 4229120, true, true, .none⟩),
  (2579, ⟨1805, 1, 4229120, true, true, .none⟩),
  (2582, ⟨1804, 0, 4229120, true, true, .none⟩),
  (2586, ⟨1804, 256, 4229120, true, true, .none⟩),
  (2591, ⟨1805, 257, 4229120, true, true, .none⟩),
  (2598, ⟨1805, 257, 4229120, true, true, .none⟩),
  (2601, ⟨1805, 257, 4229120, true, true, .none⟩),
  (2604, ⟨1804, 256, 4229120, true, true, .none⟩),
  (2608, ⟨1804, 768, 4229120, true, true, .none⟩),
  (2611, ⟨1804, 1792, 4229120, true, true, .none⟩),
  (2614, ⟨1804, 768, 4229120, true, true, .none⟩),
  (2617, ⟨1804, 768, 4229120, true, true, .none⟩),
  (2623, ⟨1804, 768, 4229120, true, true, .none⟩),
  (2630, ⟨1805, 768, 4229120, true, true, .none⟩),
  (2637, ⟨1805, 768, 4229120, true, true, .none⟩),
  (2642, ⟨1804, 768, 4229120, true, true, .none⟩),
  (2644, ⟨1805, 769, 4229120, true, true, .none⟩),
  (2651, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2656, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2661, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2667, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2674, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2681, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2686, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2693, ⟨1805, 0, 4229120, true, true, .none⟩)
]
private def httpList_15 : List (Nat × AbsState) := [
  (2700, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2705, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2709, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2716, ⟨1805, 0, 4229120, true, true, .none⟩),
  (2723, ⟨1805, 0, 4229120, true, true, .outPtr⟩),
  (2730, ⟨1805, 0, 4229120, true, true, .outPtr⟩),
  (2733, ⟨1805, 0, 4229120, true, true, .outPtr⟩),
  (2740, ⟨1805, 0, 4229120, true, true, .outPtr⟩),
  (2747, ⟨1805, 0, 4229120, true, true, .outPtr⟩),
  (2751, ⟨1805, 0, 4229120, true, true, .outPtr⟩),
  (2758, ⟨1805, 0, 4229120, true, true, .outPtr⟩),
  (2765, ⟨1805, 0, 4229120, true, true, .outPtr⟩),
  (2769, ⟨1805, 0, 4229120, true, true, .outPtr⟩),
  (2776, ⟨1805, 0, 4229120, true, true, .outPtr⟩),
  (2783, ⟨1805, 0, 4229120, true, true, .outPtr⟩),
  (2787, ⟨1805, 0, 4229120, true, true, .outPtr⟩),
  (2792, ⟨1804, 768, 0, true, true, .none⟩),
  (2799, ⟨1805, 768, 0, true, true, .none⟩),
  (2806, ⟨269, 0, 0, true, true, .none⟩)
]
private def httpRelocList : List (Nat × AbsState) := httpList_0 ++ httpList_1 ++ httpList_2 ++ httpList_3 ++ httpList_4 ++ httpList_5 ++ httpList_6 ++ httpList_7 ++ httpList_8 ++ httpList_9 ++ httpList_10 ++ httpList_11 ++ httpList_12 ++ httpList_13 ++ httpList_14 ++ httpList_15

/-! ============================================================================
    SECTION 3: Kernel-Checked Tree Verification & Soundness
    ============================================================================ -/

theorem dns_reloc_tree_verified : verifyParserRelocAll .dns dnsRelocTree = true := by
  decide +kernel

theorem http_reloc_tree_verified : verifyParserRelocAll .http httpRelocTree = true := by
  decide +kernel

def parserRelocTree : Parser → AbsTree
  | .http => httpRelocTree
  | .dns  => dnsRelocTree

theorem parser_reloc_tree_verified (p : Parser) :
    verifyParserRelocAll p (parserRelocTree p) = true := by
  cases p
  · exact http_reloc_tree_verified
  · exact dns_reloc_tree_verified

private theorem checkTreeInOrder_sound (cfg : ParserRelocCfg) (root : AbsTree) :
    ∀ (t : AbsTree) (curPc endPc : Nat) (code endCs : List UInt8),
      checkTreeInOrder cfg root t curPc (code.drop curPc) = some (endPc, endCs) →
      curPc ≤ endPc ∧ endCs = code.drop endPc ∧
      ∀ k v, lookupTree t k = some v → checkBodyInstr cfg root k (code.drop k) v = true
  | .leaf, curPc, endPc, code, endCs, h => by
      simp only [checkTreeInOrder, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨Nat.le_refl _, rfl, fun _ _ hl => by cases hl⟩
  | .node k v l r, curPc, endPc, code, endCs, h => by
      unfold checkTreeInOrder at h
      cases hl : checkTreeInOrder cfg root l curPc (code.drop curPc) with
      | none => rw [hl] at h; cases h
      | some p1 =>
          rcases p1 with ⟨pc1, cs1⟩
          rw [hl] at h; dsimp only at h
          have ihL := checkTreeInOrder_sound cfg root l curPc pc1 code cs1 hl
          rcases ihL with ⟨hLe1, hCs1, hAllL⟩
          split at h
          · rename_i hPc1K
            have hDropEq : cs1.drop (k - pc1) = code.drop k := by
              rw [hCs1, List.drop_drop, Nat.add_sub_of_le hPc1K]
            rw [hDropEq] at h
            split at h
            · rename_i hChkK
              have ihR := checkTreeInOrder_sound cfg root r k endPc code endCs h
              rcases ihR with ⟨hLe2, hCs2, hAllR⟩
              refine ⟨Nat.le_trans hLe1 (Nat.le_trans hPc1K hLe2), hCs2, ?_⟩
              intro q w hq
              unfold lookupTree at hq
              split at hq
              · exact hAllL q w hq
              · split at hq
                · exact hAllR q w hq
                · have hEq : q = k := by omega
                  cases hq; subst hEq; exact hChkK
            · cases h
          · cases h

/-! ============================================================================
    SECTION 4: BitVec, Memory & Bitmask Lemmas
    ============================================================================ -/

private theorem bv64_toNat_of_lt (n p : Nat) (h1 : n < 2 ^ p) (h2 : p ≤ 64) :
    (BitVec.ofNat 64 n).toNat = n :=
  Eq.trans (BitVec.toNat_ofNat n 64)
    (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)))

private theorem bv64_80008_toNat : (0x80008#64 : BitVec 64).toNat = 0x80008 :=
  bv64_toNat_of_lt 0x80008 20 (by omega) (by decide)

private theorem bv64_20000_toNat : (0x20000#64 : BitVec 64).toNat = 0x20000 :=
  bv64_toNat_of_lt 0x20000 20 (by omega) (by decide)

private theorem bv64_10000_toNat : (0x10000#64 : BitVec 64).toNat = 0x10000 :=
  bv64_toNat_of_lt 0x10000 20 (by omega) (by decide)

private theorem bv64_aaaa_toNat : (0xaaaaaaaaaaaaaaaa#64 : BitVec 64).toNat = 0xaaaaaaaaaaaaaaaa :=
  Eq.trans (BitVec.toNat_ofNat 0xaaaaaaaaaaaaaaaa 64) (Nat.mod_eq_of_lt (by omega))

private theorem bv64_add_nat_toNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem bv64_sub_nat_toNat {a : BitVec 64} {k : Nat} (h : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have ha := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have h1 : 2 ^ 64 - k + a.toNat = 2 ^ 64 + (a.toNat - k) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem writeMem64Le_outside_nat (m : Mem) (base v a : BitVec 64)
    (hnw : base.toNat + 8 ≤ 2 ^ 64)
    (hout : a.toNat < base.toNat ∨ base.toNat + 8 ≤ a.toNat) :
    writeMem64Le m base v a = m a := by
  apply writeMem64Le_outside
  intro k hk heq
  have hto := congrArg BitVec.toNat heq
  rw [bv64_add_nat_toNat (by omega)] at hto
  omega

private theorem readMem64Le_writeMem64Le_disj_nat (m : Mem) (a1 a2 v : BitVec 64)
    (hnw1 : a1.toNat + 8 ≤ 2 ^ 64) (hnw2 : a2.toNat + 8 ≤ 2 ^ 64)
    (hdisj : a1.toNat + 8 ≤ a2.toNat ∨ a2.toNat + 8 ≤ a1.toNat) :
    readMem64Le (writeMem64Le m a2 v) a1 = readMem64Le m a1 := by
  apply readMem64Le_congr
  intro k hk
  apply writeMem64Le_outside_nat m a2 v (a1 + BitVec.ofNat 64 k) hnw2
  rw [bv64_add_nat_toNat (by omega)]
  omega

private theorem inRange_of_nat_bounds {a base len : BitVec 64}
    (_hnw : base.toNat + len.toNat ≤ 2 ^ 64)
    (hlo : base.toNat ≤ a.toNat) (hhi : a.toNat < base.toNat + len.toNat) :
    inRange a (base, len) := by
  unfold inRange inRangeB BitVec.ult
  have ha := a.isLt
  rw [BitVec.toNat_sub]
  have h1 : 2 ^ 64 - base.toNat + a.toNat = 2 ^ 64 + (a.toNat - base.toNat) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  simp only [decide_eq_true_eq]; omega

private theorem memFramePreserved_writeMem64Le_in_range
    {m0 m1 : Mem} {ranges : List MemRange} {r : MemRange} {base v : BitVec 64}
    (hframe : memFramePreserved m0 m1 ranges)
    (hrMem : r ∈ ranges) (hrNW : r.1.toNat + r.2.toNat ≤ 2 ^ 64)
    (hlo : r.1.toNat ≤ base.toNat) (hhi : base.toNat + 8 ≤ r.1.toNat + r.2.toNat) :
    memFramePreserved m0 (writeMem64Le m1 base v) ranges := by
  intro a hOut
  have hnotR : ¬ inRange a r := hOut r hrMem
  have hOutBase : a.toNat < base.toNat ∨ base.toNat + 8 ≤ a.toNat := by
    by_cases hIn : a.toNat < base.toNat ∨ base.toNat + 8 ≤ a.toNat
    · exact hIn
    · exfalso
      have ⟨h1, h2⟩ : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + 8 := by omega
      exact hnotR (inRange_of_nat_bounds hrNW (by omega) (by omega))
  rw [writeMem64Le_outside_nat m1 base v a (by omega) hOutBase]
  exact hframe a hOut

private theorem inRangeSpanB_of_nat {a base : BitVec 64} {span len : Nat}
    (hSpanPos : 0 < span) (hSpanLe : span ≤ len) (hLenLt : len < 2 ^ 64)
    (_hNW : base.toNat + len ≤ 2 ^ 64)
    (hlo : base.toNat ≤ a.toNat) (hhi : a.toNat + span ≤ base.toNat + len) :
    inRangeSpanB a span (base, BitVec.ofNat 64 len) = true := by
  unfold inRangeSpanB
  have ha := a.isLt
  have hlenNat : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt]
  have hspanNat : (BitVec.ofNat 64 span).toNat = span := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub1 : (a - base).toNat = a.toNat - base.toNat := by
    rw [BitVec.toNat_sub]
    have h1 : 2 ^ 64 - base.toNat + a.toNat = 2 ^ 64 + (a.toNat - base.toNat) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hsub2 : (BitVec.ofNat 64 len - BitVec.ofNat 64 span).toNat = len - span := by
    rw [BitVec.toNat_sub, hlenNat, hspanNat]
    have h1 : 2 ^ 64 - span + len = 2 ^ 64 + (len - span) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, hlenNat, hspanNat, hsub1, hsub2]
  omega

private theorem canonical_input_readable_of_small {idx : BitVec 64} {inLen : Nat}
    (hSm : idx.toNat < 4096) (hLen : inLen ≤ 4097)
    (hRd : inAnyRangeSpanB (0x20000#64 + idx) 1 ((0x20000#64, BitVec.ofNat 64 inLen) :: writable) = true) :
    idx.toNat < inLen := by
  have hAdd : (0x20000#64 + idx).toNat = 0x20000 + idx.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change 0x20000 + idx.toNat < 2 ^ 64; omega)]; rfl
  unfold inAnyRangeSpanB writable at hRd
  simp only [Bool.or_false, Bool.or_eq_true] at hRd
  rcases hRd with hIn | hOut
  · unfold inRangeSpanB at hIn
    simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq] at hIn
    rcases hIn with ⟨h1, h2⟩
    have hLenNat : (BitVec.ofNat 64 inLen).toNat = inLen := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hSub1 : (0x20000#64 + idx - 0x20000#64 : BitVec 64) = idx := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [hSub1] at h2
    have hLenPos : 1 ≤ inLen := by rw [hLenNat] at h1; exact h1
    have hSubLen : (BitVec.ofNat 64 inLen - 1#64).toNat = inLen - 1 := by
      rw [BitVec.toNat_sub, hLenNat]
      have h1' : 2 ^ 64 - 1 + inLen = 2 ^ 64 + (inLen - 1) := by omega
      change (2 ^ 64 - 1 + inLen) % 2 ^ 64 = inLen - 1
      rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hSubLen] at h2; omega
  · exfalso
    dsimp only [inAnyRangeSpanB, inRangeSpanB] at hOut
    simp only [Bool.or_false, Bool.and_eq_true, BitVec.ule, decide_eq_true_eq] at hOut
    have hSub : (0x20000#64 + idx - 0x10000#64).toNat = 0x10000 + idx.toNat := by
      rw [BitVec.toNat_sub, hAdd]
      have h1 : 2 ^ 64 - 0x10000 + (0x20000 + idx.toNat) = 2 ^ 64 + (0x10000 + idx.toNat) := by omega
      change (2 ^ 64 - 0x10000 + (0x20000 + idx.toNat)) % 2 ^ 64 = 0x10000 + idx.toNat
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hSub] at hOut
    have h31 : (32#64 - 1#64 : BitVec 64).toNat = 31 := rfl
    rw [h31] at hOut
    omega

private theorem bit_and_subsum {a b i : Nat} (h : (a &&& b) = b)
    (hb : ((b >>> i) &&& 1) = 1) : ((a >>> i) &&& 1) = 1 := by
  have htb : ∀ n k, ((n >>> k) &&& 1 = 1) ↔ n.testBit k = true := by
    intro n k
    rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    simp
  rw [htb] at hb ⊢
  have hEq := congrArg (fun n => n.testBit i) h
  rw [Nat.testBit_and, hb, Bool.and_true] at hEq
  exact hEq

private theorem hasReg_setReg_eq (a : AbsState) (r : Gpr) (sm : Bool) (hSc : isScalarBodyReg r = true) :
    (a.setReg r sm).hasReg r = true := by
  unfold AbsState.setReg AbsState.hasReg
  simp only [hSc, Bool.true_and, beq_iff_eq]
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have htb : ((a.regMask ||| 1 <<< gprIdx r).testBit (gprIdx r)) = true := by
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    simp
  rw [Nat.testBit_eq_decide_div_mod_eq] at htb
  simpa using htb

private theorem hasReg_setReg_ne (a : AbsState) {r q : Gpr} (sm : Bool) (h : a.hasReg q = true) :
    (a.setReg r sm).hasReg q = true := by
  unfold AbsState.setReg
  unfold AbsState.hasReg at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
  refine ⟨h.1, ?_⟩
  have htb : ∀ n k, ((n >>> k) &&& 1 = 1) ↔ n.testBit k = true := by
    intro n k; rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]; simp
  rw [htb] at h ⊢
  rw [Nat.testBit_or, h.2, Bool.true_or]

private theorem isSmall_setReg_eq (a : AbsState) (r : Gpr) (sm : Bool) (hSc : isScalarBodyReg r = true) :
    (a.setReg r sm).isSmall r = sm := by
  have hlt : gprIdx r < 16 := by cases r <;> decide
  unfold AbsState.setReg AbsState.isSmall
  simp only [hSc, Bool.true_and]
  have htb : ∀ n k, (((n >>> k) &&& 1) == 1) = n.testBit k := by
    intro n k; rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    by_cases h : n / 2 ^ k % 2 = 1 <;> simp [h]
  rw [htb]
  cases sm
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_and]
    have hbit : (0xffff - (1 <<< gprIdx r)).testBit (gprIdx r) = false := by
      cases r <;> decide
    rw [hbit, Bool.and_false]
  · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.le_refl, Nat.sub_self,
      decide_true, Bool.true_and]
    have : (1 : Nat).testBit 0 = true := rfl
    rw [this, Bool.or_true]

private theorem isSmall_setReg_ne (a : AbsState) {r q : Gpr} (sm : Bool) (hne : q ≠ r)
    (h : (a.setReg r sm).isSmall q = true) : a.isSmall q = true := by
  unfold AbsState.setReg at h
  unfold AbsState.isSmall at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
  refine ⟨h.1, ?_⟩
  have htb : ∀ n k, ((n >>> k) &&& 1 = 1) ↔ n.testBit k = true := by
    intro n k; rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]; simp
  rw [htb] at h ⊢
  have hIdxNe : gprIdx q ≠ gprIdx r := by cases q <;> cases r <;> first | exact absurd rfl hne | decide
  cases sm
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2.1
  · simp only [↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h.2 with h1 | h2
    · exact h1
    · exfalso
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have : (1 : Nat).testBit (gprIdx q - gprIdx r) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpos : 0 < gprIdx q - gprIdx r := by omega
        have h2p : 2 ≤ 2 ^ (gprIdx q - gprIdx r) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hpos)
        rw [Nat.div_eq_of_lt (by omega)]; decide
      rw [this] at h2; cases h2.2

private theorem isSlotSmall_setSlotSmall_eq (a : AbsState) (off : Nat) (sm : Bool)
    (hoff : off / 8 < 32) :
    (a.setSlotSmall off sm).isSlotSmall off = sm := by
  unfold AbsState.setSlotSmall AbsState.isSlotSmall
  have htb : ∀ n k, (((n >>> k) &&& 1) == 1) = n.testBit k := by
    intro n k; rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    by_cases h : n / 2 ^ k % 2 = 1 <;> simp [h]
  rw [htb]
  cases sm
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_and]
    have hbit : (0xffffffff - (1 <<< (off / 8))).testBit (off / 8) = false := by
      generalize off / 8 = k at hoff
      have : k < 32 := hoff
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hdiv : (0xffffffff - 2 ^ k) / 2 ^ k = 2 ^ (32 - k) - 2 := by
        have h32 : 0xffffffff = 2 ^ 32 - 1 := rfl
        have hp : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hp1 : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        have hge2 : 2 ≤ 2 ^ (32 - k) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        have heq : 0xffffffff - 2 ^ k = (2 ^ k - 1) + 2 ^ k * (2 ^ (32 - k) - 2) := by
          have h2k2 : 2 ^ k * 2 ≤ 2 ^ 32 := by rw [hp]; exact Nat.mul_le_mul_left _ hge2
          rw [h32, Nat.mul_sub, ← hp]; omega
        rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
      have hev : (2 ^ (32 - k) - 2) % 2 = 0 := by
        have h32k : 2 ∣ 2 ^ (32 - k) := Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 (by omega))
        rcases h32k with ⟨m, hm⟩
        have hm1 : 1 ≤ m := by have := Nat.two_pow_pos (32 - k); omega
        rw [hm, show 2 * m - 2 = 2 * (m - 1) by omega, Nat.mul_mod_right]
      rw [hev]; decide
    rw [hbit, Bool.and_false]
  · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.le_refl, Nat.sub_self,
      decide_true, Bool.true_and]
    have : (1 : Nat).testBit 0 = true := rfl
    rw [this, Bool.or_true]

private theorem isSlotSmall_setSlotSmall_ne (a : AbsState) {off d : Nat} (sm : Bool)
    (hne : d / 8 ≠ off / 8) (h : (a.setSlotSmall off sm).isSlotSmall d = true) :
    a.isSlotSmall d = true := by
  unfold AbsState.setSlotSmall at h
  unfold AbsState.isSlotSmall at h ⊢
  simp only [beq_iff_eq] at h ⊢
  have htb : ∀ n k, ((n >>> k) &&& 1 = 1) ↔ n.testBit k = true := by
    intro n k; rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]; simp
  rw [htb] at h ⊢
  cases sm
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  · simp only [↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact h1
    · exfalso
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have hpos : 0 < d / 8 - off / 8 := by omega
      have h2p : 2 ≤ 2 ^ (d / 8 - off / 8) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hpos)
      have : (1 : Nat).testBit (d / 8 - off / 8) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; decide
      rw [this] at h2; cases h2.2

/-! ============================================================================
    SECTION 5: Step-by-Step Symbolic-Pointer Simulation (`BodySim`, `EpiSim`)
    ============================================================================ -/

/-- Exact body simulation invariant between canonical execution `sC` and arbitrary relocated
    `RelocatableLayout` execution `sR` (prior to the 4-word output-store block). -/
structure BodySim (lay : RelocatableLayout) (cfg : ParserRelocCfg) (input : List UInt8)
    (sC sR : RALinkedState) (abs : AbsState) : Prop where
  pc_eq     : sC.pc = sR.pc
  liveC     : sC.halted = false
  liveR     : sR.halted = false
  depthC    : sC.stackDepth = 48 + cfg.frameSize
  depthR    : sR.stackDepth = 48 + cfg.frameSize
  peakC     : sC.peakStack = 48 + cfg.frameSize
  peakR     : sR.peakStack = 48 + cfg.frameSize
  rbpC      : sC.regs .rbp = 0x80008#64 - 48#64
  rbpR      : sR.regs .rbp = lay.rsp0 - 48#64
  rspC      : sC.regs .rsp = 0x80008#64 - BitVec.ofNat 64 (48 + cfg.frameSize)
  rspR      : sR.regs .rsp = lay.rsp0 - BitVec.ofNat 64 (48 + cfg.frameSize)
  reg_eq    : ∀ r : Gpr, abs.hasReg r = true → sC.regs r = sR.regs r
  reg_small : ∀ r : Gpr, abs.isSmall r = true → (sC.regs r).toNat < 4096
  slot_sm   : ∀ d : Nat, validScalarSlot cfg d = true → abs.isSlotSmall d = true →
                (readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 d)).toNat < 4096
  flags_eq  : abs.flagsOk = true → sC.flags = sR.flags
  raxLo_eq  : abs.raxLoOk = true → (sC.regs .rax &&& 0xff#64) = (sR.regs .rax &&& 0xff#64)
  rdi_out   : abs.rdiTag = .outPtr → sC.regs .rdi = 0x10000#64 ∧ sR.regs .rdi = lay.outPtr
  rdi_in    : abs.rdiTag = .inPtr  → sC.regs .rdi = 0x20000#64 ∧ sR.regs .rdi = lay.inPtr
  saved_rbx : readMem64Le sR.mem (lay.rsp0 - 8#64)  = lay.initRegs .rbx
  saved_r12 : readMem64Le sR.mem (lay.rsp0 - 16#64) = lay.initRegs .r12
  saved_r13 : readMem64Le sR.mem (lay.rsp0 - 24#64) = lay.initRegs .r13
  saved_r14 : readMem64Le sR.mem (lay.rsp0 - 32#64) = lay.initRegs .r14
  saved_r15 : readMem64Le sR.mem (lay.rsp0 - 40#64) = lay.initRegs .r15
  saved_rbp : readMem64Le sR.mem (lay.rsp0 - 48#64) = lay.initRegs .rbp
  saved_ret : readMem64Le sR.mem lay.rsp0 = lay.retAddr
  slot_outC : readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.outSlot) = 0x10000#64
  slot_outR : readMem64Le sR.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 cfg.outSlot) = lay.outPtr
  slot_inC  : readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.inSlot) = 0x20000#64
  slot_inR  : readMem64Le sR.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 cfg.inSlot) = lay.inPtr
  slots_eq  : ∀ d : Nat, validScalarSlot cfg d = true →
                readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 d) =
                readMem64Le sR.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 d)
  input_eq  : ∀ i : Nat, i < input.length →
                sC.mem (0x20000#64 + BitVec.ofNat 64 i) = input.getD i 0 ∧
                sR.mem (lay.inPtr + BitVec.ofNat 64 i) = input.getD i 0
  out_clean : ∀ b : Nat, b < 32 →
                sC.mem (0x10000#64 + BitVec.ofNat 64 b) = 0xaa ∧
                sR.mem (lay.outPtr + BitVec.ofNat 64 b) = lay.mem0 (lay.outPtr + BitVec.ofNat 64 b)
  frame     : memFramePreserved lay.mem0 sR.mem (writableRangesOf lay (48 + cfg.frameSize))

private theorem bodySim_weaken {lay cfg input sC sR a b}
    (hSim : BodySim lay cfg input sC sR a) (hLe : absLe a b = true) :
    BodySim lay cfg input sC sR b := by
  unfold absLe at hLe
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hLe
  rcases hLe with ⟨⟨⟨⟨⟨hRM, hSM⟩, hSlM⟩, hFl⟩, hRax⟩, hRdi⟩
  refine
    { pc_eq := hSim.pc_eq, liveC := hSim.liveC, liveR := hSim.liveR
      depthC := hSim.depthC, depthR := hSim.depthR, peakC := hSim.peakC, peakR := hSim.peakR
      rbpC := hSim.rbpC, rbpR := hSim.rbpR, rspC := hSim.rspC, rspR := hSim.rspR
      reg_eq := fun r hr => by
        unfold AbsState.hasReg at hr; simp only [Bool.and_eq_true, beq_iff_eq] at hr
        apply hSim.reg_eq r
        unfold AbsState.hasReg; simp only [hr.1, Bool.true_and, beq_iff_eq]
        exact bit_and_subsum hRM hr.2
      reg_small := fun r hr => by
        unfold AbsState.isSmall at hr; simp only [Bool.and_eq_true, beq_iff_eq] at hr
        apply hSim.reg_small r
        unfold AbsState.isSmall; simp only [hr.1, Bool.true_and, beq_iff_eq]
        exact bit_and_subsum hSM hr.2
      slot_sm := fun d hd hs => by
        unfold AbsState.isSlotSmall at hs; simp only [beq_iff_eq] at hs
        apply hSim.slot_sm d hd
        unfold AbsState.isSlotSmall; simp only [beq_iff_eq]
        exact bit_and_subsum hSlM hs
      flags_eq := fun hf => hSim.flags_eq (by rcases hFl with h | h; { rw [hf] at h; cases h }; exact h)
      raxLo_eq := fun hr => hSim.raxLo_eq (by rcases hRax with h | h; { rw [hr] at h; cases h }; exact h)
      rdi_out := fun ho => hSim.rdi_out (by rcases hRdi with h | h; { rw [ho] at h; cases h }; rw [ho] at h; exact h)
      rdi_in  := fun hi => hSim.rdi_in  (by rcases hRdi with h | h; { rw [hi] at h; cases h }; rw [hi] at h; exact h)
      saved_rbx := hSim.saved_rbx, saved_r12 := hSim.saved_r12, saved_r13 := hSim.saved_r13
      saved_r14 := hSim.saved_r14, saved_r15 := hSim.saved_r15, saved_rbp := hSim.saved_rbp
      saved_ret := hSim.saved_ret, slot_outC := hSim.slot_outC, slot_outR := hSim.slot_outR
      slot_inC := hSim.slot_inC, slot_inR := hSim.slot_inR, slots_eq := hSim.slots_eq
      input_eq := hSim.input_eq, out_clean := hSim.out_clean, frame := hSim.frame }

/-- Epilogue simulation invariant at `pc = cfg.epiStart` (either before or after the 4-word
    output-store block). -/
structure EpiSim (lay : RelocatableLayout) (cfg : ParserRelocCfg)
    (sC sR : RALinkedState) (wroteOut : Bool) : Prop where
  pcC       : sC.pc = cfg.epiStart
  pcR       : sR.pc = cfg.epiStart
  liveC     : sC.halted = false
  liveR     : sR.halted = false
  depthC    : sC.stackDepth = 48 + cfg.frameSize
  depthR    : sR.stackDepth = 48 + cfg.frameSize
  peakC     : sC.peakStack = 48 + cfg.frameSize
  peakR     : sR.peakStack = 48 + cfg.frameSize
  rbpC      : sC.regs .rbp = 0x80008#64 - 48#64
  rbpR      : sR.regs .rbp = lay.rsp0 - 48#64
  rspC      : sC.regs .rsp = 0x80008#64 - BitVec.ofNat 64 (48 + cfg.frameSize)
  rspR      : sR.regs .rsp = lay.rsp0 - BitVec.ofNat 64 (48 + cfg.frameSize)
  saved_rbx : readMem64Le sR.mem (lay.rsp0 - 8#64)  = lay.initRegs .rbx
  saved_r12 : readMem64Le sR.mem (lay.rsp0 - 16#64) = lay.initRegs .r12
  saved_r13 : readMem64Le sR.mem (lay.rsp0 - 24#64) = lay.initRegs .r13
  saved_r14 : readMem64Le sR.mem (lay.rsp0 - 32#64) = lay.initRegs .r14
  saved_r15 : readMem64Le sR.mem (lay.rsp0 - 40#64) = lay.initRegs .r15
  saved_rbp : readMem64Le sR.mem (lay.rsp0 - 48#64) = lay.initRegs .rbp
  saved_ret : readMem64Le sR.mem lay.rsp0 = lay.retAddr
  ret_eq    : readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.retSlot) =
              readMem64Le sR.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 cfg.retSlot)
  out_rel   : if wroteOut then
                wordsAt sR.mem lay.outPtr = words sC.mem ∧
                readMem64Le sC.mem 0x10000#64 =
                  readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.retSlot)
              else
                ∀ b : Nat, b < 32 →
                  sC.mem (0x10000#64 + BitVec.ofNat 64 b) = 0xaa ∧
                  sR.mem (lay.outPtr + BitVec.ofNat 64 b) = lay.mem0 (lay.outPtr + BitVec.ofNat 64 b)
  frame     : memFramePreserved lay.mem0 sR.mem (writableRangesOf lay (48 + cfg.frameSize))

private theorem bodySim_to_epiSim_clean {lay cfg input sC sR abs}
    (hSim : BodySim lay cfg input sC sR abs)
    (hPc : sC.pc = cfg.epiStart) (hRetValid : validScalarSlot cfg cfg.retSlot = true) :
    EpiSim lay cfg sC sR false :=
  { pcC := hPc, pcR := hSim.pc_eq.symm.trans hPc, liveC := hSim.liveC, liveR := hSim.liveR
    depthC := hSim.depthC, depthR := hSim.depthR, peakC := hSim.peakC, peakR := hSim.peakR
    rbpC := hSim.rbpC, rbpR := hSim.rbpR, rspC := hSim.rspC, rspR := hSim.rspR
    saved_rbx := hSim.saved_rbx, saved_r12 := hSim.saved_r12, saved_r13 := hSim.saved_r13
    saved_r14 := hSim.saved_r14, saved_r15 := hSim.saved_r15, saved_rbp := hSim.saved_rbp
    saved_ret := hSim.saved_ret, ret_eq := hSim.slots_eq cfg.retSlot hRetValid
    out_rel := hSim.out_clean, frame := hSim.frame }

/-- Helper: updating a body scalar register preserves `BodySim` with `abs.setReg dst sm`. -/
private theorem bodySim_update_reg {lay cfg input sC sR abs}
    (hSim : BodySim lay cfg input sC sR abs)
    {dst : Gpr} (hSc : isScalarBodyReg dst = true)
    {v : BitVec 64} {sm : Bool} (hSm : sm = true → v.toNat < 4096)
    {pc' : Nat} {flC flR : X86Flags} {flOk' : Bool}
    (hFl : flOk' = true → flC = flR) :
    BodySim lay cfg input
      { sC with regs := updateReg sC.regs dst v, flags := flC, pc := pc' }
      { sR with regs := updateReg sR.regs dst v, flags := flR, pc := pc' }
      { (abs.setReg dst sm) with flagsOk := flOk' } := by
  have hNeRbp : Gpr.rbp ≠ dst := by cases dst <;> first | exact absurd hSc (by decide) | decide
  have hNeRsp : Gpr.rsp ≠ dst := by cases dst <;> first | exact absurd hSc (by decide) | decide
  have hNeRdi : Gpr.rdi ≠ dst := by cases dst <;> first | exact absurd hSc (by decide) | decide
  refine
    { pc_eq := rfl, liveC := hSim.liveC, liveR := hSim.liveR
      depthC := hSim.depthC, depthR := hSim.depthR, peakC := hSim.peakC, peakR := hSim.peakR
      rbpC := by simp [updateReg_ne _ _ hNeRbp, hSim.rbpC]
      rbpR := by simp [updateReg_ne _ _ hNeRbp, hSim.rbpR]
      rspC := by simp [updateReg_ne _ _ hNeRsp, hSim.rspC]
      rspR := by simp [updateReg_ne _ _ hNeRsp, hSim.rspR]
      reg_eq := fun r hr => by
        dsimp only
        by_cases heq : r = dst
        · subst heq; simp [updateReg_eq]
        · rw [updateReg_ne _ _ heq, updateReg_ne _ _ heq]
          apply hSim.reg_eq r
          unfold AbsState.setReg at hr
          unfold AbsState.hasReg at hr ⊢
          simp only [Bool.and_eq_true, beq_iff_eq] at hr ⊢
          refine ⟨hr.1, ?_⟩
          have htb : ∀ n k, ((n >>> k) &&& 1 = 1) ↔ n.testBit k = true := by
            intro n k; rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]; simp
          rw [htb] at hr ⊢
          rw [Nat.testBit_or, Bool.or_eq_true] at hr
          rcases hr.2 with h1 | h2
          · exact h1
          · exfalso
            have hIdxNe : gprIdx r ≠ gprIdx dst := by cases r <;> cases dst <;> first | exact absurd rfl heq | decide
            rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
            have hpos : 0 < gprIdx r - gprIdx dst := by omega
            have h2p : 2 ≤ 2 ^ (gprIdx r - gprIdx dst) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hpos)
            have : (1 : Nat).testBit (gprIdx r - gprIdx dst) = false := by
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; decide
            rw [this] at h2; cases h2.2
      reg_small := fun r hr => by
        dsimp only
        by_cases heq : r = dst
        · subst heq; simp only [updateReg_eq]
          have hsmT : sm = true := by rw [← isSmall_setReg_eq abs r sm hSc]; exact hr
          exact hSm hsmT
        · rw [updateReg_ne _ _ heq]
          exact hSim.reg_small r (isSmall_setReg_ne abs sm heq hr)
      slot_sm := hSim.slot_sm
      flags_eq := hFl
      raxLo_eq := fun hlo => by
        dsimp only
        by_cases heq : Gpr.rax = dst
        · subst heq; simp [updateReg_eq]
        · rw [updateReg_ne _ _ heq, updateReg_ne _ _ heq]
          have hlo' : abs.raxLoOk = true := by
            unfold AbsState.setReg at hlo
            simp only [show (dst == .rax) = false from beq_false_of_ne (Ne.symm heq), Bool.false_eq_true, ↓reduceIte] at hlo
            exact hlo
          exact hSim.raxLo_eq hlo'
      rdi_out := fun ho => by
        dsimp only; rw [updateReg_ne _ _ hNeRdi, updateReg_ne _ _ hNeRdi]; exact hSim.rdi_out ho
      rdi_in  := fun hi => by
        dsimp only; rw [updateReg_ne _ _ hNeRdi, updateReg_ne _ _ hNeRdi]; exact hSim.rdi_in hi
      saved_rbx := hSim.saved_rbx, saved_r12 := hSim.saved_r12, saved_r13 := hSim.saved_r13
      saved_r14 := hSim.saved_r14, saved_r15 := hSim.saved_r15, saved_rbp := hSim.saved_rbp
      saved_ret := hSim.saved_ret, slot_outC := hSim.slot_outC, slot_outR := hSim.slot_outR
      slot_inC := hSim.slot_inC, slot_inR := hSim.slot_inR, slots_eq := hSim.slots_eq
      input_eq := hSim.input_eq, out_clean := hSim.out_clean, frame := hSim.frame }

/-- Helper: storing a scalar value `v` into a valid local spill slot `d` preserves `BodySim`. -/
private theorem bodySim_store_spill {lay cfg input sC sR abs}
    (hLen : input.length ≤ 4097)
    (hPre : ValidRelocatablePre lay input.length (48 + cfg.frameSize) input)
    (hFrameLe : cfg.frameSize ≤ 208)
    (hOutBounds : 8 ≤ cfg.outSlot ∧ cfg.outSlot ≤ cfg.frameSize ∧ cfg.outSlot % 8 = 0)
    (hInBounds : 8 ≤ cfg.inSlot ∧ cfg.inSlot ≤ cfg.frameSize ∧ cfg.inSlot % 8 = 0)
    (hSim : BodySim lay cfg input sC sR abs)
    {d : Nat} (hd : validScalarSlot cfg d = true)
    {v : BitVec 64} {sm : Bool} (hSm : sm = true → v.toNat < 4096) {pc' : Nat} :
    BodySim lay cfg input
      { sC with mem := writeMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 d) v, pc := pc' }
      { sR with mem := writeMem64Le sR.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 d) v, pc := pc' }
      (abs.setSlotSmall d sm) := by
  have ⟨hdLo, hdHi, hdMod, hdNeOut, hdNeIn⟩ : 8 ≤ d ∧ d ≤ cfg.frameSize ∧ d % 8 = 0 ∧ d ≠ cfg.outSlot ∧ d ≠ cfg.inSlot := by
    unfold validScalarSlot at hd; simpa using hd
  have hRspGe := hPre.rspMin
  have hRspMax := hPre.rspMax
  have h80008 := bv64_80008_toNat
  have h20000 := bv64_20000_toNat
  have h10000 := bv64_10000_toNat
  have hAddrR : (lay.rsp0 - 48#64 - BitVec.ofNat 64 d).toNat = lay.rsp0.toNat - 48 - d := by
    rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by omega)]; omega),
        bv64_sub_nat_toNat (by omega)]
  have hAddrC : (0x80008#64 - 48#64 - BitVec.ofNat 64 d).toNat = 0x80008 - 48 - d := by
    rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]; omega),
        bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]
  have hSlotDisjR : ∀ k : Nat, 8 ≤ k → k ≤ 48 + cfg.frameSize → k % 8 = 0 → k ≠ 48 + d →
      readMem64Le (writeMem64Le sR.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 d) v) (lay.rsp0 - BitVec.ofNat 64 k) =
      readMem64Le sR.mem (lay.rsp0 - BitVec.ofNat 64 k) := by
    intro k hk1 hk2 hkMod hkNe
    apply readMem64Le_writeMem64Le_disj_nat
    · rw [bv64_sub_nat_toNat (by omega)]; omega
    · rw [hAddrR]; omega
    · rw [bv64_sub_nat_toNat (by omega), hAddrR]; omega
  have hSubR : ∀ k : Nat, k ≤ cfg.frameSize → lay.rsp0 - 48#64 - BitVec.ofNat 64 k = lay.rsp0 - BitVec.ofNat 64 (48 + k) := by
    intro k hk; apply BitVec.eq_of_toNat_eq
    rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by omega)]; omega),
        bv64_sub_nat_toNat (by omega), bv64_sub_nat_toNat (by omega)]; omega
  have hSubC : ∀ k : Nat, k ≤ 256 → 0x80008#64 - 48#64 - BitVec.ofNat 64 k = 0x80008#64 - BitVec.ofNat 64 (48 + k) := by
    intro k hk; apply BitVec.eq_of_toNat_eq
    rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]; omega),
        bv64_sub_nat_toNat (by rw [h80008]; omega), bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]; omega
  have hDisjC : ∀ k : Nat, k ≤ 256 → k ≠ d → k % 8 = 0 →
      readMem64Le (writeMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 d) v)
        (0x80008#64 - 48#64 - BitVec.ofNat 64 k) =
      readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 k) := by
    intro k hk hne hmod
    rw [hSubC k hk]
    apply readMem64Le_writeMem64Le_disj_nat
    · rw [bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]; omega
    · rw [hAddrC]; omega
    · rw [bv64_sub_nat_toNat (by rw [h80008]; omega), h80008, hAddrC]; omega
  refine
    { pc_eq := rfl, liveC := hSim.liveC, liveR := hSim.liveR
      depthC := hSim.depthC, depthR := hSim.depthR, peakC := hSim.peakC, peakR := hSim.peakR
      rbpC := hSim.rbpC, rbpR := hSim.rbpR, rspC := hSim.rspC, rspR := hSim.rspR
      reg_eq := hSim.reg_eq, reg_small := hSim.reg_small
      slot_sm := fun q hq hqs => by
        have ⟨hqLo, hqHi, hqMod, _, _⟩ : 8 ≤ q ∧ q ≤ cfg.frameSize ∧ q % 8 = 0 ∧ q ≠ cfg.outSlot ∧ q ≠ cfg.inSlot := by
          unfold validScalarSlot at hq; simpa using hq
        by_cases heq : q = d
        · subst heq; rw [readMem64Le_writeMem64Le_eq]
          have hsmT : sm = true := by
            rw [← isSlotSmall_setSlotSmall_eq abs q sm (by omega)]; exact hqs
          exact hSm hsmT
        · have hne8 : q / 8 ≠ d / 8 := by omega
          rw [hDisjC q (by omega) heq hqMod]
          exact hSim.slot_sm q hq (isSlotSmall_setSlotSmall_ne abs sm hne8 hqs)
      flags_eq := hSim.flags_eq, raxLo_eq := hSim.raxLo_eq
      rdi_out := hSim.rdi_out, rdi_in := hSim.rdi_in
      saved_rbx := (hSlotDisjR 8 (by decide) (by omega) (by decide) (by omega)).trans hSim.saved_rbx
      saved_r12 := (hSlotDisjR 16 (by decide) (by omega) (by decide) (by omega)).trans hSim.saved_r12
      saved_r13 := (hSlotDisjR 24 (by decide) (by omega) (by decide) (by omega)).trans hSim.saved_r13
      saved_r14 := (hSlotDisjR 32 (by decide) (by omega) (by decide) (by omega)).trans hSim.saved_r14
      saved_r15 := (hSlotDisjR 40 (by decide) (by omega) (by decide) (by omega)).trans hSim.saved_r15
      saved_rbp := (hSlotDisjR 48 (by decide) (by omega) (by decide) (by omega)).trans hSim.saved_rbp
      saved_ret := (readMem64Le_writeMem64Le_disj_nat _ _ _ _ (by omega) (by rw [hAddrR]; omega)
        (by rw [hAddrR]; omega)).trans hSim.saved_ret
      slot_outC := by
        rw [hDisjC cfg.outSlot (by omega) (Ne.symm hdNeOut) hOutBounds.2.2]
        exact hSim.slot_outC
      slot_outR := by
        rw [hSubR cfg.outSlot hOutBounds.2.1]
        exact (hSlotDisjR (48 + cfg.outSlot) (by omega) (by omega) (by omega) (by omega)).trans
          (by rw [← hSubR cfg.outSlot hOutBounds.2.1]; exact hSim.slot_outR)
      slot_inC := by
        rw [hDisjC cfg.inSlot (by omega) (Ne.symm hdNeIn) hInBounds.2.2]
        exact hSim.slot_inC
      slot_inR := by
        rw [hSubR cfg.inSlot hInBounds.2.1]
        exact (hSlotDisjR (48 + cfg.inSlot) (by omega) (by omega) (by omega) (by omega)).trans
          (by rw [← hSubR cfg.inSlot hInBounds.2.1]; exact hSim.slot_inR)
      slots_eq := fun q hq => by
        have ⟨hqLo, hqHi, hqMod, _, _⟩ : 8 ≤ q ∧ q ≤ cfg.frameSize ∧ q % 8 = 0 ∧ q ≠ cfg.outSlot ∧ q ≠ cfg.inSlot := by
          unfold validScalarSlot at hq; simpa using hq
        by_cases heq : q = d
        · subst heq; rw [readMem64Le_writeMem64Le_eq, readMem64Le_writeMem64Le_eq]
        · rw [hDisjC q (by omega) heq hqMod,
              hSubR q hqHi, hSlotDisjR (48 + q) (by omega) (by omega) (by omega) (by omega), ← hSubR q hqHi]
          exact hSim.slots_eq q hq
      input_eq := fun i hi => by
        have hInNW := hPre.inNoWrap
        have hInStk := hPre.inStackDisj
        have hLenEq := hPre.inLenEq
        have hLenB := hPre.inLenBound
        dsimp only; constructor
        · rw [writeMem64Le_outside_nat _ _ _ _ (by rw [hAddrC]; omega)
                (by rw [bv64_add_nat_toNat (by rw [h20000]; omega), h20000, hAddrC]; omega)]
          exact (hSim.input_eq i hi).1
        · rw [writeMem64Le_outside_nat _ _ _ _ (by rw [hAddrR]; omega)
                (by rw [bv64_add_nat_toNat (by omega), hAddrR]; omega)]
          exact (hSim.input_eq i hi).2
      out_clean := fun b hb => by
        have hOutNW := hPre.outNoWrap
        have hOutStk := hPre.outStackDisj
        dsimp only; constructor
        · rw [writeMem64Le_outside_nat _ _ _ _ (by rw [hAddrC]; omega)
                (by rw [bv64_add_nat_toNat (by rw [h10000]; omega), h10000, hAddrC]; omega)]
          exact (hSim.out_clean b hb).1
        · rw [writeMem64Le_outside_nat _ _ _ _ (by rw [hAddrR]; omega)
                (by rw [bv64_add_nat_toNat (by omega), hAddrR]; omega)]
          exact (hSim.out_clean b hb).2
      frame := by
        apply memFramePreserved_writeMem64Le_in_range hSim.frame
          (r := stackRangeOf lay (48 + cfg.frameSize)) (by simp [writableRangesOf])
        · simp only [stackRangeOf]
          rw [bv64_sub_nat_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        · simp only [stackRangeOf]
          rw [hAddrR, bv64_sub_nat_toNat (by omega)]; omega
        · simp only [stackRangeOf]
          rw [hAddrR, bv64_sub_nat_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega }

/-- Helper: updating `rdi` to `outPtr` or `inPtr` preserves `BodySim`. -/
private theorem bodySim_set_rdi {lay cfg input sC sR abs}
    (hSim : BodySim lay cfg input sC sR abs)
    {vC vR : BitVec 64} {tag : RdiTag} {pc' : Nat}
    (hOut : tag = .outPtr → vC = 0x10000#64 ∧ vR = lay.outPtr)
    (hIn  : tag = .inPtr  → vC = 0x20000#64 ∧ vR = lay.inPtr) :
    BodySim lay cfg input
      { sC with regs := updateReg sC.regs .rdi vC, pc := pc' }
      { sR with regs := updateReg sR.regs .rdi vR, pc := pc' }
      { abs with rdiTag := tag } := by
  have hNeSc : ∀ r : Gpr, isScalarBodyReg r = true → r ≠ .rdi := by
    intro r hr; cases r <;> first | exact absurd hr (by decide) | decide
  refine
    { pc_eq := rfl, liveC := hSim.liveC, liveR := hSim.liveR
      depthC := hSim.depthC, depthR := hSim.depthR, peakC := hSim.peakC, peakR := hSim.peakR
      rbpC := by simp [updateReg_ne _ _ (by decide : Gpr.rbp ≠ .rdi), hSim.rbpC]
      rbpR := by simp [updateReg_ne _ _ (by decide : Gpr.rbp ≠ .rdi), hSim.rbpR]
      rspC := by simp [updateReg_ne _ _ (by decide : Gpr.rsp ≠ .rdi), hSim.rspC]
      rspR := by simp [updateReg_ne _ _ (by decide : Gpr.rsp ≠ .rdi), hSim.rspR]
      reg_eq := fun r hr => by
        dsimp only
        have hSc : isScalarBodyReg r = true := (Bool.and_eq_true _ _ |>.mp hr).1
        rw [updateReg_ne _ _ (hNeSc r hSc), updateReg_ne _ _ (hNeSc r hSc)]
        exact hSim.reg_eq r hr
      reg_small := fun r hr => by
        dsimp only
        have hSc : isScalarBodyReg r = true := (Bool.and_eq_true _ _ |>.mp hr).1
        rw [updateReg_ne _ _ (hNeSc r hSc)]
        exact hSim.reg_small r hr
      slot_sm := hSim.slot_sm, flags_eq := hSim.flags_eq
      raxLo_eq := fun hlo => by
        dsimp only
        rw [updateReg_ne _ _ (by decide : Gpr.rax ≠ .rdi), updateReg_ne _ _ (by decide : Gpr.rax ≠ .rdi)]
        exact hSim.raxLo_eq hlo
      rdi_out := fun ho => by simp only [updateReg_eq]; exact hOut ho
      rdi_in  := fun hi => by simp only [updateReg_eq]; exact hIn hi
      saved_rbx := hSim.saved_rbx, saved_r12 := hSim.saved_r12, saved_r13 := hSim.saved_r13
      saved_r14 := hSim.saved_r14, saved_r15 := hSim.saved_r15, saved_rbp := hSim.saved_rbp
      saved_ret := hSim.saved_ret, slot_outC := hSim.slot_outC, slot_outR := hSim.slot_outR
      slot_inC := hSim.slot_inC, slot_inR := hSim.slot_inR, slots_eq := hSim.slots_eq
      input_eq := hSim.input_eq, out_clean := hSim.out_clean, frame := hSim.frame }

/-- Helper: updating only `flags` (and `pc`) preserves `BodySim`. -/
private theorem bodySim_set_flags {lay cfg input sC sR abs}
    (hSim : BodySim lay cfg input sC sR abs) {fl : X86Flags} {pc' : Nat} :
    BodySim lay cfg input
      { sC with flags := fl, pc := pc' }
      { sR with flags := fl, pc := pc' }
      { abs with flagsOk := true } :=
  { pc_eq := rfl, liveC := hSim.liveC, liveR := hSim.liveR
    depthC := hSim.depthC, depthR := hSim.depthR, peakC := hSim.peakC, peakR := hSim.peakR
    rbpC := hSim.rbpC, rbpR := hSim.rbpR, rspC := hSim.rspC, rspR := hSim.rspR
    reg_eq := hSim.reg_eq, reg_small := hSim.reg_small, slot_sm := hSim.slot_sm
    flags_eq := fun _ => rfl, raxLo_eq := hSim.raxLo_eq
    rdi_out := hSim.rdi_out, rdi_in := hSim.rdi_in
    saved_rbx := hSim.saved_rbx, saved_r12 := hSim.saved_r12, saved_r13 := hSim.saved_r13
    saved_r14 := hSim.saved_r14, saved_r15 := hSim.saved_r15, saved_rbp := hSim.saved_rbp
    saved_ret := hSim.saved_ret, slot_outC := hSim.slot_outC, slot_outR := hSim.slot_outR
    slot_inC := hSim.slot_inC, slot_inR := hSim.slot_inR, slots_eq := hSim.slots_eq
    input_eq := hSim.input_eq, out_clean := hSim.out_clean, frame := hSim.frame }

/-- Helper: `setccAl` preserves `BodySim` (clears `rax` full/small bits, sets `raxLoOk := true`). -/
private theorem bodySim_setccAl {lay cfg input sC sR abs}
    (hSim : BodySim lay cfg input sC sR abs) {bit : BitVec 64} (hBit : bit = 0#64 ∨ bit = 1#64) {pc' : Nat} :
    BodySim lay cfg input
      { sC with regs := updateReg sC.regs .rax ((sC.regs .rax &&& (~~~0xff#64)) ||| bit), pc := pc' }
      { sR with regs := updateReg sR.regs .rax ((sR.regs .rax &&& (~~~0xff#64)) ||| bit), pc := pc' }
      { abs with regMask := abs.regMask &&& (0xffff - 1),
                 smallMask := abs.smallMask &&& (0xffff - 1), raxLoOk := true } := by
  have hClearBit0 : ∀ n : Nat, (((n &&& (0xffff - 1)) >>> 0) &&& 1) = 0 := fun n => by
    have htb : ∀ m, ((m >>> 0) &&& 1 = 0) ↔ m.testBit 0 = false := by
      intro m; rw [Nat.shiftRight_zero, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]; simp
    rw [htb, Nat.testBit_and]
    have h0 : (0xffff - 1).testBit 0 = false := by decide
    rw [h0, Bool.and_false]
  have hNotRax : ∀ r : Gpr, ((((abs.regMask &&& (0xffff - 1)) >>> gprIdx r) &&& 1) == 1) = true → r ≠ .rax := by
    intro r h hr; subst hr; simp only [gprIdx, hClearBit0] at h; cases h
  have hNotRaxSm : ∀ r : Gpr, ((((abs.smallMask &&& (0xffff - 1)) >>> gprIdx r) &&& 1) == 1) = true → r ≠ .rax := by
    intro r h hr; subst hr; simp only [gprIdx, hClearBit0] at h; cases h
  have hAndDrop : ∀ m k, (((m &&& (0xffff - 1)) >>> k) &&& 1) = 1 → ((m >>> k) &&& 1) = 1 := by
    intro m k h
    have htb : ∀ n i, ((n >>> i) &&& 1 = 1) ↔ n.testBit i = true := by
      intro n i; rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]; simp
    rw [htb] at h ⊢; rw [Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hLoMask : ∀ x : BitVec 64, (((x &&& (~~~0xff#64)) ||| bit) &&& 0xff#64) = bit := by
    intro x
    rcases hBit with rfl | rfl <;> (
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
      by_cases h8 : i < 8
      · have hm : (0xff#64 : BitVec 64).getLsbD i = true := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        simp [hm]
      · have hm : (0xff#64 : BitVec 64).getLsbD i = false := by
          change (255 : Nat).testBit i = false
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have : 255 < 2 ^ i := Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
          rw [Nat.div_eq_of_lt this]; decide
        have hb : (0#64 : BitVec 64).getLsbD i = false ∧ (1#64 : BitVec 64).getLsbD i = false := by
          constructor
          · exact BitVec.getLsbD_zero
          · change (1 : Nat).testBit i = false; rw [Nat.testBit_eq_decide_div_mod_eq]
            have : 1 < 2 ^ i := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 8) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
            rw [Nat.div_eq_of_lt this]; decide
        simp [hm, hb.1, hb.2])
  refine
    { pc_eq := rfl, liveC := hSim.liveC, liveR := hSim.liveR
      depthC := hSim.depthC, depthR := hSim.depthR, peakC := hSim.peakC, peakR := hSim.peakR
      rbpC := by simp [updateReg_ne _ _ (by decide : Gpr.rbp ≠ .rax), hSim.rbpC]
      rbpR := by simp [updateReg_ne _ _ (by decide : Gpr.rbp ≠ .rax), hSim.rbpR]
      rspC := by simp [updateReg_ne _ _ (by decide : Gpr.rsp ≠ .rax), hSim.rspC]
      rspR := by simp [updateReg_ne _ _ (by decide : Gpr.rsp ≠ .rax), hSim.rspR]
      reg_eq := fun r hr => by
        dsimp only
        unfold AbsState.hasReg at hr; simp only [Bool.and_eq_true] at hr
        have hne := hNotRax r hr.2
        rw [updateReg_ne _ _ hne, updateReg_ne _ _ hne]
        apply hSim.reg_eq r
        unfold AbsState.hasReg; simp only [hr.1, Bool.true_and, beq_iff_eq]
        exact hAndDrop _ _ (beq_iff_eq.mp hr.2)
      reg_small := fun r hr => by
        dsimp only
        unfold AbsState.isSmall at hr; simp only [Bool.and_eq_true] at hr
        have hne := hNotRaxSm r hr.2
        rw [updateReg_ne _ _ hne]
        apply hSim.reg_small r
        unfold AbsState.isSmall; simp only [hr.1, Bool.true_and, beq_iff_eq]
        exact hAndDrop _ _ (beq_iff_eq.mp hr.2)
      slot_sm := hSim.slot_sm, flags_eq := hSim.flags_eq
      raxLo_eq := fun _ => by simp only [updateReg_eq, hLoMask]
      rdi_out := fun ho => by
        dsimp only
        rw [updateReg_ne _ _ (by decide : Gpr.rdi ≠ .rax), updateReg_ne _ _ (by decide : Gpr.rdi ≠ .rax)]
        exact hSim.rdi_out ho
      rdi_in  := fun hi => by
        dsimp only
        rw [updateReg_ne _ _ (by decide : Gpr.rdi ≠ .rax), updateReg_ne _ _ (by decide : Gpr.rdi ≠ .rax)]
        exact hSim.rdi_in hi
      saved_rbx := hSim.saved_rbx, saved_r12 := hSim.saved_r12, saved_r13 := hSim.saved_r13
      saved_r14 := hSim.saved_r14, saved_r15 := hSim.saved_r15, saved_rbp := hSim.saved_rbp
      saved_ret := hSim.saved_ret, slot_outC := hSim.slot_outC, slot_outR := hSim.slot_outR
      slot_inC := hSim.slot_inC, slot_inR := hSim.slot_inR, slots_eq := hSim.slots_eq
      input_eq := hSim.input_eq, out_clean := hSim.out_clean, frame := hSim.frame }

private theorem bv64_band_lt_4096 (x y : BitVec 64) (h : y.toNat < 4096) :
    (x &&& y).toNat < 4096 := by
  have htb : ∀ i, 12 ≤ i → (x &&& y).toNat.testBit i = false := by
    intro i hi
    change (x &&& y).getLsbD i = false
    rw [BitVec.getLsbD_and]
    have hy : y.getLsbD i = false := by
      change y.toNat.testBit i = false
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : y.toNat < 2 ^ i := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
      rw [Nat.div_eq_of_lt this]; decide
    rw [hy, Bool.and_false]
  have hmod : (x &&& y).toNat % 2 ^ 12 = (x &&& y).toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 12
    · simp [hi]
    · simp only [hi, decide_false, Bool.false_and]
      exact (htb i (by omega)).symm
  rw [← hmod]; exact Nat.mod_lt _ (by decide)

private theorem bv64_u8_zext_lt (b : UInt8) : (b.toBitVec.zeroExtend 64).toNat < 4096 := by
  have := b.toNat_lt
  change (BitVec.setWidth 64 b.toBitVec).toNat < 4096
  rw [BitVec.toNat_setWidth]
  change b.toNat % 2 ^ 64 < 4096
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private def isOutMid (cfg : ParserRelocCfg) (pc : Nat) : Bool :=
  decide (pc > cfg.outBlockStart) && decide (pc < cfg.outBlockStart + 72) &&
    ((cfg.outBlockStart == 1098 && decide (pc ≤ 1145)) ||
     (cfg.outBlockStart == 2716 && decide (pc ≤ 2787)))

private def checkNoEnterOutMid (cfg : ParserRelocCfg) (code : List UInt8) : AbsTree → Bool
  | .leaf => true
  | .node pc _ l r =>
      let okHere : Bool :=
        if pc == cfg.epiStart || pc == cfg.outBlockStart || isOutMid cfg pc then true
        else
          match decodeLinkedPrefix (code.drop pc) with
          | some (inst, len) =>
              let nextPc := pc + len
              match inst with
              | .base (.jccRel32 _ rel32) =>
                  match applyRel32 nextPc rel32 with
                  | none => false
                  | some tgt => !isOutMid cfg nextPc && !isOutMid cfg tgt
              | .base (.jmpRel32 rel32) =>
                  match applyRel32 nextPc rel32 with
                  | none => false
                  | some tgt => !isOutMid cfg tgt
              | _ => !isOutMid cfg nextPc
          | none =>
              match decodeExtPrefix (code.drop pc) with
              | none => false
              | some ei =>
                  let len := match ei with
                    | .cmpRbp8 _ _ l | .cmpRbp32_8 _ _ l | .cmpRbp32_32 _ _ l
                    | .loadU8Sib _ _ _ l | .loadU8RdiDisp _ _ l | .storeRdi _ l => l
                  !isOutMid cfg (pc + len)
      okHere && checkNoEnterOutMid cfg code l && checkNoEnterOutMid cfg code r

private theorem checkNoEnterOutMid_sound (cfg : ParserRelocCfg) (code : List UInt8) :
    ∀ t pc v, checkNoEnterOutMid cfg code t = true → lookupTree t pc = some v →
      pc ≠ cfg.epiStart → pc ≠ cfg.outBlockStart → isOutMid cfg pc = false →
      match decodeLinkedPrefix (code.drop pc) with
      | some (inst, len) =>
          match inst with
          | .base (.jccRel32 _ rel32) =>
              match applyRel32 (pc + len) rel32 with
              | none => False
              | some tgt => isOutMid cfg (pc + len) = false ∧ isOutMid cfg tgt = false
          | .base (.jmpRel32 rel32) =>
              match applyRel32 (pc + len) rel32 with
              | none => False
              | some tgt => isOutMid cfg tgt = false
          | _ => isOutMid cfg (pc + len) = false
      | none =>
          match decodeExtPrefix (code.drop pc) with
          | none => False
          | some ei =>
              let len := match ei with
                | .cmpRbp8 _ _ l | .cmpRbp32_8 _ _ l | .cmpRbp32_32 _ _ l
                | .loadU8Sib _ _ _ l | .loadU8RdiDisp _ _ l | .storeRdi _ l => l
              isOutMid cfg (pc + len) = false
  | .leaf, _, _, _, hlk, _, _, _ => by cases hlk
  | .node nk nv l r, pc, v, hok, hlk, hne1, hne2, hmid => by
      unfold checkNoEnterOutMid at hok
      simp only [Bool.and_eq_true] at hok
      unfold lookupTree at hlk
      split at hlk
      · exact checkNoEnterOutMid_sound cfg code l pc v hok.1.2 hlk hne1 hne2 hmid
      · split at hlk
        · exact checkNoEnterOutMid_sound cfg code r pc v hok.2 hlk hne1 hne2 hmid
        · have heq : pc = nk := by omega
          subst heq
          have hh := hok.1.1
          simp only [beq_false_of_ne hne1, beq_false_of_ne hne2, hmid, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hh
          cases hd : decodeLinkedPrefix (code.drop pc) with
          | some pair =>
              rcases pair with ⟨inst, len⟩
              simp only [hd] at hh ⊢
              cases inst with
              | base b =>
                  cases b with
                  | jccRel32 _ rel32 =>
                      cases hr : applyRel32 (pc + len) rel32 with
                      | none => simp only [hr] at hh; cases hh
                      | some tgt =>
                          simp only [hr, Bool.and_eq_true, Bool.not_eq_true'] at hh
                          dsimp only; rw [hr]; exact hh
                  | jmpRel32 rel32 =>
                      cases hr : applyRel32 (pc + len) rel32 with
                      | none => simp only [hr] at hh; cases hh
                      | some tgt =>
                          simp only [hr, Bool.not_eq_true'] at hh
                          dsimp only; rw [hr]; exact hh
                  | _ => simp only [Bool.not_eq_true'] at hh; exact hh
              | _ => simp only [Bool.not_eq_true'] at hh; exact hh
          | none =>
              simp only [hd] at hh ⊢
              cases he : decodeExtPrefix (code.drop pc) with
              | none => simp only [he] at hh; cases hh
              | some ei => simp only [he, Bool.not_eq_true'] at hh; exact hh

private theorem parser_no_enter_outMid (p : Parser) :
    checkNoEnterOutMid (parserRelocCfg p) p.code (parserRelocTree p) = true := by
  cases p <;> decide +kernel

private theorem step_preserves_not_outMid (p : Parser) (op : BitVec 64) (input : List UInt8)
    {sC sC' : RALinkedState} {abs : AbsState}
    (hlk : lookupTree (parserRelocTree p) sC.pc = some abs)
    (hne1 : sC.pc ≠ (parserRelocCfg p).epiStart)
    (hne2 : sC.pc ≠ (parserRelocCfg p).outBlockStart)
    (hmid : isOutMid (parserRelocCfg p) sC.pc = false)
    (hStep : step p (entry op input).readable sC = some sC') :
    isOutMid (parserRelocCfg p) sC'.pc = false := by
  have hS := checkNoEnterOutMid_sound (parserRelocCfg p) p.code (parserRelocTree p) sC.pc abs
    (parser_no_enter_outMid p) hlk hne1 hne2 hmid
  unfold step decodeLinkedAt at hStep
  cases hd : decodeLinkedPrefix (p.code.drop sC.pc) with
  | some pair =>
      rcases pair with ⟨inst, len⟩
      simp only [hd] at hS hStep
      unfold stepRANonCall at hStep
      cases inst with
      | base b =>
          cases b with
          | jccRel32 cc rel32 =>
              dsimp only at hStep hS
              split at hStep
              · cases hr : applyRel32 (sC.pc + len) rel32 with
                | none => simp only [hr] at hStep; cases hStep
                | some tgt =>
                    simp only [hr] at hS
                    simp only [hr, Option.some.injEq] at hStep; subst hStep; exact hS.2
              · simp only [Option.some.injEq] at hStep; subst hStep
                cases hr : applyRel32 (sC.pc + len) rel32 with
                | none => simp only [hr] at hS
                | some tgt => simp only [hr] at hS; exact hS.1
          | jmpRel32 rel32 =>
              dsimp only at hStep hS
              cases hr : applyRel32 (sC.pc + len) rel32 with
              | none => simp only [hr] at hStep; cases hStep
              | some tgt =>
                  simp only [hr] at hS
                  simp only [hr, Option.some.injEq] at hStep; subst hStep; exact hS
          | ret =>
              dsimp only at hStep hS; simp only [Option.some.injEq] at hStep; subst hStep; exact hS
          | _ =>
              dsimp only at hStep hS
              (try split at hStep) <;> (try split at hStep) <;> (try split at hStep) <;>
                (cases hStep <;> exact hS)
      | _ =>
          dsimp only at hStep hS
          (try split at hStep) <;> (try split at hStep) <;> (try split at hStep) <;>
            (cases hStep <;> exact hS)
  | none =>
      simp only [hd] at hS hStep
      rw [← extensionReloc_canonical_eq] at hStep
      unfold extensionReloc at hStep
      cases he : decodeExtPrefix (p.code.drop sC.pc) with
      | none => simp only [he] at hStep; cases hStep
      | some ei =>
          simp only [he] at hS hStep
          unfold stepExtReloc at hStep
          cases ei <;> (
            dsimp only [stepRANonCall] at hStep hS
            (try split at hStep) <;> (try split at hStep) <;> (try split at hStep) <;>
              (cases hStep <;> exact hS))

private theorem readMem64Le_congr2 {m1 m2 : Mem} {a1 a2 : BitVec 64}
    (h : ∀ k : Nat, k < 8 → m1 (a1 + BitVec.ofNat 64 k) = m2 (a2 + BitVec.ofNat 64 k)) :
    readMem64Le m1 a1 = readMem64Le m2 a2 := by
  unfold readMem64Le; dsimp only
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-- **Core Single-Step Body Simulation Theorem**:
    Every single non-epilogue, non-outBlock instruction executed by `NobleFullParserExecution.step`
    simulates 1-to-1 into direct symbolic-pointer `stepReloc` under ANY `ValidRelocatablePre`! -/
private theorem body_step_sim
    (p : Parser) (op : BitVec 64) (input : List UInt8) (hLen : input.length ≤ 4097)
    (lay : RelocatableLayout)
    (hPre : ValidRelocatablePre lay input.length (48 + (parserRelocCfg p).frameSize) input)
    {sC sC' sR : RALinkedState} {abs : AbsState}
    (hSim : BodySim lay (parserRelocCfg p) input sC sR abs)
    (hNotEpi : sC.pc ≠ (parserRelocCfg p).epiStart)
    (hNotOut : sC.pc ≠ (parserRelocCfg p).outBlockStart)
    (hNotOutMid : isOutMid (parserRelocCfg p) sC.pc = false)
    (hChk : checkBodyInstr (parserRelocCfg p) (parserRelocTree p) sC.pc (p.code.drop sC.pc) abs = true)
    (hStepC : step p (entry op input).readable sC = some sC') :
    ∃ sR' abs',
      stepReloc p (relocReadable lay input.length) (relocWritable lay) sR = some sR' ∧
      lookupTree (parserRelocTree p) sC'.pc = some abs' ∧
      BodySim lay (parserRelocCfg p) input sC' sR' abs' := by
  let cfg := parserRelocCfg p
  let tree := parserRelocTree p
  have hFrameLe : cfg.frameSize ≤ 208 := by cases p <;> decide
  have hOutBounds : 8 ≤ cfg.outSlot ∧ cfg.outSlot ≤ cfg.frameSize ∧ cfg.outSlot % 8 = 0 := by cases p <;> decide
  have hInBounds : 8 ≤ cfg.inSlot ∧ cfg.inSlot ≤ cfg.frameSize ∧ cfg.inSlot % 8 = 0 := by cases p <;> decide
  have hRspGe : 48 + cfg.frameSize ≤ lay.rsp0.toNat := hPre.rspMin
  have hRspMax := hPre.rspMax
  have hInNW := hPre.inNoWrap
  have hLenEq := hPre.inLenEq
  have hChk' := hChk
  unfold checkBodyInstr at hChk'
  have hNe1 : (sC.pc == cfg.epiStart) = false := beq_false_of_ne hNotEpi
  have hNe2 : (sC.pc == cfg.outBlockStart) = false := beq_false_of_ne hNotOut
  have hNe3 := hNotOutMid
  unfold isOutMid at hNe3
  dsimp only [cfg] at hNe1 hNe2
  rw [hNe1, hNe2, hNe3] at hChk'
  simp only [Bool.false_eq_true, ↓reduceIte] at hChk'
  unfold step at hStepC
  unfold stepReloc
  rw [← hSim.pc_eq]
  unfold decodeLinkedAt at hStepC ⊢
  cases hDec : decodeLinkedPrefix (p.code.drop sC.pc) with
  | some pair =>
      rcases pair with ⟨inst, len⟩
      rw [hDec] at hChk' hStepC
      dsimp only at hChk' hStepC ⊢
      have hTarget : ∀ tgt st, checkTarget tree tgt st = true →
          ∃ a', lookupTree tree tgt = some a' ∧ absLe st a' = true := by
        intro tgt st ht; unfold checkTarget at ht
        cases hl : lookupTree tree tgt with
        | none => rw [hl] at ht; cases ht
        | some a' => rw [hl] at ht; exact ⟨a', rfl, ht⟩
      cases inst with
      | loadMemSub w dst base idx =>
          cases w with
          | u16 | u32 => cases hChk'
          | u8 =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hChk'
              rcases hChk' with ⟨⟨⟨⟨⟨hSc, rfl⟩, hRdiTag⟩, hHasIdx⟩, hSmIdx⟩, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              have hDstNeRsp : (dst == .rsp) = false := by cases dst <;> first | exact absurd hSc (by decide) | rfl
              have ⟨hRdiC, hRdiR⟩ := hSim.rdi_in hRdiTag
              have hIdxEq := hSim.reg_eq idx hHasIdx
              have hIdxSm := hSim.reg_small idx hSmIdx
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              dsimp only [SubWidth.toLoadWidth, X86_64CallLinkSem.LoadWidth.byteWidth] at hStepC ⊢
              rw [hRdiC] at hStepC
              cases hRdC : inAnyRangeSpanB (0x20000#64 + sC.regs idx) 1 (entry op input).readable with
              | false => simp only [hRdC, Bool.false_eq_true, ↓reduceIte] at hStepC; cases hStepC
              | true =>
                  simp only [hRdC, hDstNeRsp, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at hStepC
                  subst hStepC
                  have hIdxLt : (sC.regs idx).toNat < input.length :=
                    canonical_input_readable_of_small hIdxSm hLen hRdC
                  have hRdR : inAnyRangeSpanB (sR.regs .rdi + sR.regs idx) 1 (relocReadable lay input.length) = true := by
                    rw [hRdiR, ← hIdxEq]
                    unfold relocReadable inAnyRangeSpanB inRangeOf
                    have h1 : inRangeSpanB (lay.inPtr + sC.regs idx) 1 (lay.inPtr, BitVec.ofNat 64 input.length) = true := by
                      apply inRangeSpanB_of_nat (by decide) (by omega) (by omega) (by omega)
                      · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
                      · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
                    simp only [List.any, h1, Bool.true_or]
                  simp only [hRdR, hDstNeRsp, ↓reduceIte, Bool.false_eq_true]
                  have hReadEq : X86_64CallLinkSem.readLoadWidth sC.mem (0x20000#64 + sC.regs idx) .u8 =
                      X86_64CallLinkSem.readLoadWidth sR.mem (sR.regs .rdi + sR.regs idx) .u8 := by
                    unfold X86_64CallLinkSem.readLoadWidth NobleMemSem.readU8Bv
                    have hOf : BitVec.ofNat 64 (sC.regs idx).toNat = sC.regs idx :=
                      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sC.regs idx).isLt])
                    have hIn := hSim.input_eq (sC.regs idx).toNat hIdxLt
                    rw [hOf] at hIn
                    rw [hRdiR, ← hIdxEq, hIn.1, hIn.2]
                  have hReadSm : (X86_64CallLinkSem.readLoadWidth sC.mem (0x20000#64 + sC.regs idx) .u8).toNat < 4096 := by
                    unfold X86_64CallLinkSem.readLoadWidth NobleMemSem.readU8Bv
                    exact bv64_u8_zext_lt _
                  rw [← hReadEq]
                  refine ⟨_, a', rfl, ha', bodySim_weaken ?_ hLe⟩
                  exact bodySim_update_reg (sm := true) hSim hSc (fun _ => hReadSm) hSim.flags_eq
      | loadSpillNeg128 dst =>
          simp only [Bool.and_eq_true] at hChk'
          rcases hChk' with ⟨⟨hSc, hV⟩, hTgt⟩
          obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
          have hDstNeRsp : (dst == .rsp) = false := by cases dst <;> first | exact absurd hSc (by decide) | rfl
          unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
          rw [hDstNeRsp] at hStepC ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStepC ⊢
          subst hStepC
          rw [hSim.rbpC, hSim.rbpR, ← hSim.slots_eq 128 hV]
          refine ⟨_, a', rfl, ha', bodySim_weaken ?_ hLe⟩
          exact bodySim_update_reg hSim hSc (fun hsm => hSim.slot_sm 128 hV hsm) hSim.flags_eq
      | storeSpillNeg128 src =>
          simp only [Bool.and_eq_true] at hChk'
          rcases hChk' with ⟨⟨hV, hHas⟩, hTgt⟩
          obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
          unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
          simp only [Option.some.injEq] at hStepC; subst hStepC
          rw [hSim.rbpC, hSim.rbpR, ← hSim.reg_eq src hHas]
          refine ⟨_, a', rfl, ha', bodySim_weaken ?_ hLe⟩
          exact bodySim_store_spill hLen hPre hFrameLe hOutBounds hInBounds hSim hV (fun hsm => hSim.reg_small src hsm)
      | loadSpill32 dst d =>
          unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
          by_cases hRdi : dst = .rdi
          · subst hRdi
            simp only [beq_self_eq_true, ↓reduceIte] at hChk'
            simp only [show (Gpr.rdi == .rsp) = false from rfl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStepC ⊢
            subst hStepC
            by_cases hOut : d = (parserRelocCfg p).outSlot
            · subst hOut; simp only [beq_self_eq_true, ↓reduceIte] at hChk'
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hChk'
              rw [hSim.rbpC, hSim.rbpR, hSim.slot_outC, hSim.slot_outR]
              exact ⟨_, a', rfl, ha', bodySim_weaken (bodySim_set_rdi hSim (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h)) hLe⟩
            · simp only [beq_false_of_ne hOut, Bool.false_eq_true, ↓reduceIte] at hChk'
              by_cases hIn : d = (parserRelocCfg p).inSlot
              · subst hIn; simp only [beq_self_eq_true, ↓reduceIte] at hChk'
                obtain ⟨a', ha', hLe⟩ := hTarget _ _ hChk'
                rw [hSim.rbpC, hSim.rbpR, hSim.slot_inC, hSim.slot_inR]
                exact ⟨_, a', rfl, ha', bodySim_weaken (bodySim_set_rdi hSim (fun h => by cases h) (fun _ => ⟨rfl, rfl⟩)) hLe⟩
              · simp only [beq_false_of_ne hIn, Bool.false_eq_true, ↓reduceIte] at hChk'
          · simp only [beq_false_of_ne hRdi, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hChk'
            rcases hChk' with ⟨⟨hSc, hV⟩, hTgt⟩
            obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
            have hDstNeRsp : (dst == .rsp) = false := by cases dst <;> first | exact absurd hSc (by decide) | rfl
            rw [hDstNeRsp] at hStepC ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStepC ⊢
            subst hStepC
            rw [hSim.rbpC, hSim.rbpR, ← hSim.slots_eq d hV]
            refine ⟨_, a', rfl, ha', bodySim_weaken ?_ hLe⟩
            exact bodySim_update_reg hSim hSc (fun hsm => hSim.slot_sm d hV hsm) hSim.flags_eq
      | storeSpill32 d src =>
          simp only [Bool.and_eq_true] at hChk'
          rcases hChk' with ⟨⟨hV, hHas⟩, hTgt⟩
          obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
          unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
          simp only [Option.some.injEq] at hStepC; subst hStepC
          rw [hSim.rbpC, hSim.rbpR, ← hSim.reg_eq src hHas]
          refine ⟨_, a', rfl, ha', bodySim_weaken ?_ hLe⟩
          exact bodySim_store_spill hLen hPre hFrameLe hOutBounds hInBounds hSim hV (fun hsm => hSim.reg_small src hsm)
      | callRel32 _ | storeMemSub _ _ _ _ | bswap16Reg _ | bswap32Reg _ | bswap64Reg _ => cases hChk'
      | base b =>
          cases b with
          | movRR dst src =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨⟨hSc, hHas⟩, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              have hDstNeRsp : (dst == .rsp) = false := by cases dst <;> first | exact absurd hSc (by decide) | rfl
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              rw [hDstNeRsp] at hStepC ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStepC ⊢
              subst hStepC; rw [← hSim.reg_eq src hHas]
              exact ⟨_, a', rfl, ha', bodySim_weaken (bodySim_update_reg hSim hSc (fun hsm => hSim.reg_small src hsm) hSim.flags_eq) hLe⟩
          | movImm32Z dst imm =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨hSc, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              have hDstNeRsp : (dst == .rsp) = false := by cases dst <;> first | exact absurd hSc (by decide) | rfl
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              rw [hDstNeRsp] at hStepC ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStepC ⊢
              subst hStepC
              refine ⟨_, a', rfl, ha', bodySim_weaken ?_ hLe⟩
              exact bodySim_update_reg (sm := decide (imm.toNat < 4096)) hSim hSc (fun hsm => by
                simp only [decide_eq_true_eq] at hsm
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hsm) hSim.flags_eq
          | movImm32S dst imm =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨hSc, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              have hDstNeRsp : (dst == .rsp) = false := by cases dst <;> first | exact absurd hSc (by decide) | rfl
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              rw [hDstNeRsp] at hStepC ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStepC ⊢
              subst hStepC
              refine ⟨_, a', rfl, ha', bodySim_weaken ?_ hLe⟩
              exact bodySim_update_reg hSim hSc (fun hsm => by
                simp only [decide_eq_true_eq] at hsm
                have hNonNeg : imm.msb = false := by
                  rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
                rw [BitVec.signExtend_eq_setWidth_of_msb_false hNonNeg, BitVec.toNat_setWidth,
                    Nat.mod_eq_of_lt (by omega)]; exact hsm) hSim.flags_eq
          | xorSelf32 dst =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨hSc, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              have hDstNeRsp : (dst == .rsp) = false := by cases dst <;> first | exact absurd hSc (by decide) | rfl
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              rw [hDstNeRsp] at hStepC ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStepC ⊢
              subst hStepC
              exact ⟨_, a', rfl, ha', bodySim_weaken (bodySim_update_reg hSim hSc (fun _ => by decide) (fun _ => rfl)) hLe⟩
          | aluRR op dst src =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨⟨⟨hSc, hHas1⟩, hHas2⟩, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              have hDstNeRsp : (dst == .rsp) = false := by cases dst <;> first | exact absurd hSc (by decide) | rfl
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              rw [hDstNeRsp] at hStepC ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStepC ⊢
              subst hStepC; rw [← hSim.reg_eq dst hHas1, ← hSim.reg_eq src hHas2]
              exact ⟨_, a', rfl, ha', bodySim_weaken (bodySim_update_reg (sm := false) hSim hSc (fun h => by cases h) hSim.flags_eq) hLe⟩
          | aluRI8 op dst imm8 =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨⟨hSc, hHas⟩, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              have hDstNeRsp : (dst == .rsp) = false := by cases dst <;> first | exact absurd hSc (by decide) | rfl
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              rw [hDstNeRsp] at hStepC ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStepC ⊢
              subst hStepC; rw [← hSim.reg_eq dst hHas]
              refine ⟨_, a', rfl, ha', bodySim_weaken ?_ hLe⟩
              exact bodySim_update_reg hSim hSc (fun hsm => by
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsm
                rcases hsm with ⟨rfl, hlt⟩
                unfold evalAluOp
                apply bv64_band_lt_4096
                have hNonNeg : imm8.msb = false := by rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
                rw [BitVec.signExtend_eq_setWidth_of_msb_false hNonNeg, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega) hSim.flags_eq
          | aluRI32 op dst imm32 =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨⟨hSc, hHas⟩, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              have hDstNeRsp : (dst == .rsp) = false := by cases dst <;> first | exact absurd hSc (by decide) | rfl
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              rw [hDstNeRsp] at hStepC ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStepC ⊢
              subst hStepC; rw [← hSim.reg_eq dst hHas]
              refine ⟨_, a', rfl, ha', bodySim_weaken ?_ hLe⟩
              exact bodySim_update_reg hSim hSc (fun hsm => by
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsm
                rcases hsm with ⟨rfl, hlt⟩
                unfold evalAluOp
                apply bv64_band_lt_4096
                have hNonNeg : imm32.msb = false := by rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
                rw [BitVec.signExtend_eq_setWidth_of_msb_false hNonNeg, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hlt) hSim.flags_eq
          | shiftImm8 op dst sh =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨⟨hSc, hHas⟩, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              have hDstNeRsp : (dst == .rsp) = false := by cases dst <;> first | exact absurd hSc (by decide) | rfl
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              rw [hDstNeRsp] at hStepC ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStepC ⊢
              subst hStepC; rw [← hSim.reg_eq dst hHas]
              exact ⟨_, a', rfl, ha', bodySim_weaken (bodySim_update_reg (sm := false) hSim hSc (fun h => by cases h) hSim.flags_eq) hLe⟩
          | incReg dst =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨⟨hSc, hHas⟩, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              have hDstNeRsp : (dst == .rsp) = false := by cases dst <;> first | exact absurd hSc (by decide) | rfl
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              rw [hDstNeRsp] at hStepC ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStepC ⊢
              subst hStepC; rw [← hSim.reg_eq dst hHas]
              exact ⟨_, a', rfl, ha', bodySim_weaken (bodySim_update_reg (sm := false) hSim hSc (fun h => by cases h) hSim.flags_eq) hLe⟩
          | cmpRR lhs rhs =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨⟨h1, h2⟩, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              simp only [Option.some.injEq] at hStepC; subst hStepC
              rw [← hSim.reg_eq lhs h1, ← hSim.reg_eq rhs h2]
              exact ⟨_, a', rfl, ha', bodySim_weaken (bodySim_set_flags hSim) hLe⟩
          | cmpRI8 lhs imm8 =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨h1, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              simp only [Option.some.injEq] at hStepC; subst hStepC
              rw [← hSim.reg_eq lhs h1]
              exact ⟨_, a', rfl, ha', bodySim_weaken (bodySim_set_flags hSim) hLe⟩
          | cmpRI32 lhs imm32 =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨h1, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              simp only [Option.some.injEq] at hStepC; subst hStepC
              rw [← hSim.reg_eq lhs h1]
              exact ⟨_, a', rfl, ha', bodySim_weaken (bodySim_set_flags hSim) hLe⟩
          | testSelf r =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨h1, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              simp only [Option.some.injEq] at hStepC; subst hStepC
              rw [← hSim.reg_eq r h1]
              exact ⟨_, a', rfl, ha', bodySim_weaken (bodySim_set_flags hSim) hLe⟩
          | setccAl cc =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨hFl, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              simp only [Option.some.injEq] at hStepC; subst hStepC
              have hBitEq : (if evalCond cc sR.flags = true then 1#64 else 0#64) =
                  (if evalCond cc sC.flags = true then 1#64 else 0#64) := by rw [hSim.flags_eq hFl]
              rw [hBitEq]
              refine ⟨_, a', rfl, ha', bodySim_weaken ?_ hLe⟩
              exact bodySim_setccAl hSim (bit := if evalCond cc sC.flags = true then 1#64 else 0#64)
                (by cases evalCond cc sC.flags <;> simp)
          | movzxAl dst =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨⟨hSc, hLo⟩, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              have hDstNeRsp : (dst == .rsp) = false := by cases dst <;> first | exact absurd hSc (by decide) | rfl
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              rw [hDstNeRsp] at hStepC ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStepC ⊢
              subst hStepC; rw [← hSim.raxLo_eq hLo]
              refine ⟨_, a', rfl, ha', bodySim_weaken ?_ hLe⟩
              exact bodySim_update_reg (sm := true) (v := sC.regs .rax &&& 0xff#64) hSim hSc
                (fun _ => bv64_band_lt_4096 _ 0xff#64 (by decide)) hSim.flags_eq
          | loadSpill dst d8 =>
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              by_cases hRdi : dst = .rdi
              · subst hRdi
                simp only [beq_self_eq_true, ↓reduceIte] at hChk'
                simp only [show (Gpr.rdi == .rsp) = false from rfl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStepC ⊢
                subst hStepC
                by_cases hOut : d8.toNat = (parserRelocCfg p).outSlot
                · rw [hOut] at hChk' ⊢; simp only [beq_self_eq_true, ↓reduceIte] at hChk'
                  obtain ⟨a', ha', hLe⟩ := hTarget _ _ hChk'
                  rw [hSim.rbpC, hSim.rbpR, hSim.slot_outC, hSim.slot_outR]
                  exact ⟨_, a', rfl, ha', bodySim_weaken (bodySim_set_rdi hSim (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h)) hLe⟩
                · simp only [beq_false_of_ne hOut, Bool.false_eq_true, ↓reduceIte] at hChk'
                  by_cases hIn : d8.toNat = (parserRelocCfg p).inSlot
                  · rw [hIn] at hChk' ⊢; simp only [beq_self_eq_true, ↓reduceIte] at hChk'
                    obtain ⟨a', ha', hLe⟩ := hTarget _ _ hChk'
                    rw [hSim.rbpC, hSim.rbpR, hSim.slot_inC, hSim.slot_inR]
                    exact ⟨_, a', rfl, ha', bodySim_weaken (bodySim_set_rdi hSim (fun h => by cases h) (fun _ => ⟨rfl, rfl⟩)) hLe⟩
                  · simp only [beq_false_of_ne hIn, Bool.false_eq_true, ↓reduceIte] at hChk'
              · simp only [beq_false_of_ne hRdi, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hChk'
                rcases hChk' with ⟨⟨hSc, hV⟩, hTgt⟩
                obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
                have hDstNeRsp : (dst == .rsp) = false := by cases dst <;> first | exact absurd hSc (by decide) | rfl
                rw [hDstNeRsp] at hStepC ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStepC ⊢
                subst hStepC
                rw [hSim.rbpC, hSim.rbpR, ← hSim.slots_eq d8.toNat hV]
                refine ⟨_, a', rfl, ha', bodySim_weaken ?_ hLe⟩
                exact bodySim_update_reg hSim hSc (fun hsm => hSim.slot_sm d8.toNat hV hsm) hSim.flags_eq
          | storeSpill d8 src =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨⟨hV, hHas⟩, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
              simp only [Option.some.injEq] at hStepC; subst hStepC
              rw [hSim.rbpC, hSim.rbpR, ← hSim.reg_eq src hHas]
              refine ⟨_, a', rfl, ha', bodySim_weaken ?_ hLe⟩
              exact bodySim_store_spill hLen hPre hFrameLe hOutBounds hInBounds hSim hV (fun hsm => hSim.reg_small src hsm)
          | jccRel32 cc rel32 =>
              simp only [Bool.and_eq_true] at hChk'
              rcases hChk' with ⟨hFl, hApp⟩
              cases hRel : applyRel32 (sC.pc + len) rel32 with
              | none => rw [hRel] at hApp; cases hApp
              | some tgt =>
                  rw [hRel] at hApp; simp only [Bool.and_eq_true] at hApp
                  rcases hApp with ⟨hT1, hT2⟩
                  unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
                  rw [← hSim.flags_eq hFl]
                  cases hc : evalCond cc sC.flags with
                  | true =>
                      simp only [hc, hRel, ↓reduceIte, Option.some.injEq] at hStepC; subst hStepC
                      simp only [hRel, ↓reduceIte]
                      obtain ⟨a', ha', hLe⟩ := hTarget _ _ hT2
                      exact ⟨_, a', rfl, ha', bodySim_weaken { hSim with pc_eq := rfl, flags_eq := fun _ => rfl } hLe⟩
                  | false =>
                      simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStepC; subst hStepC
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      obtain ⟨a', ha', hLe⟩ := hTarget _ _ hT1
                      exact ⟨_, a', rfl, ha', bodySim_weaken { hSim with pc_eq := rfl, flags_eq := fun _ => rfl } hLe⟩
          | jmpRel32 rel32 =>
              cases hRel : applyRel32 (sC.pc + len) rel32 with
              | none => simp only [hRel] at hChk'; cases hChk'
              | some tgt =>
                  simp only [hRel] at hChk'
                  obtain ⟨a', ha', hLe⟩ := hTarget _ _ hChk'
                  unfold stepRANonCall at hStepC ⊢; dsimp only at hStepC ⊢
                  simp only [hRel, Option.some.injEq] at hStepC ⊢; subst hStepC
                  exact ⟨_, a', rfl, ha', bodySim_weaken { hSim with pc_eq := rfl } hLe⟩
          | pushReg _ | popReg _ | movImm64 _ _ | imulRR _ _ | shiftCl _ _
          | loadMemIdx _ _ _ | storeMemIdx _ _ _ | ret => cases hChk'
  | none =>
      rw [hDec] at hChk' hStepC
      dsimp only at hChk' hStepC ⊢
      rw [← extensionReloc_canonical_eq] at hStepC
      unfold extensionReloc at hStepC ⊢
      cases hExt : decodeExtPrefix (p.code.drop sC.pc) with
      | none => rw [hExt] at hChk'; cases hChk'
      | some ei =>
          rw [hExt] at hChk' hStepC
          dsimp only at hChk' hStepC ⊢
          have hTarget : ∀ tgt st, checkTarget tree tgt st = true →
              ∃ a', lookupTree tree tgt = some a' ∧ absLe st a' = true := by
            intro tgt st ht; unfold checkTarget at ht
            cases hl : lookupTree tree tgt with
            | none => rw [hl] at ht; cases ht
            | some a' => rw [hl] at ht; exact ⟨a', rfl, ht⟩
          have hCmpHelper : ∀ (disp imm : BitVec 64) (len : Nat),
              validScalarSlot cfg (0#64 - disp).toNat = true →
              checkTarget tree (sC.pc + len) { abs with flagsOk := true } = true →
              (let addr := sC.regs .rbp + disp
               if inAnyRangeSpanB addr 8 [(sC.regs .rsp, BitVec.ofNat 64 sC.stackDepth)] then
                 some { sC with flags := flagsOfSub (readMem64Le sC.mem addr) imm, pc := sC.pc + len }
               else none) = some sC' →
              ∃ sR' abs',
                (let addr := sR.regs .rbp + disp
                 if inAnyRangeSpanB addr 8 [(sR.regs .rsp, BitVec.ofNat 64 sR.stackDepth)] then
                   some { sR with flags := flagsOfSub (readMem64Le sR.mem addr) imm, pc := sC.pc + len }
                 else none) = some sR' ∧
                lookupTree tree sC'.pc = some abs' ∧
                BodySim lay cfg input sC' sR' abs' := by
            intro disp imm len hV hTgt hS
            obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
            have ⟨hdLo, hdHi, _, _, _⟩ : 8 ≤ (0#64 - disp).toNat ∧ (0#64 - disp).toNat ≤ cfg.frameSize ∧
                (0#64 - disp).toNat % 8 = 0 ∧ (0#64 - disp).toNat ≠ cfg.outSlot ∧ (0#64 - disp).toNat ≠ cfg.inSlot := by
              unfold validScalarSlot at hV; simpa using hV
            have hDispEq : ∀ base : BitVec 64, base + disp = base - BitVec.ofNat 64 (0#64 - disp).toNat := by
              intro base
              have hof : BitVec.ofNat 64 (0#64 - disp).toNat = 0#64 - disp :=
                BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (0#64 - disp).isLt])
              rw [hof, BitVec.zero_sub, BitVec.sub_neg]
            have hInR : inAnyRangeSpanB (sR.regs .rbp + disp) 8 [(sR.regs .rsp, BitVec.ofNat 64 sR.stackDepth)] = true := by
              rw [hSim.rbpR, hSim.rspR, hSim.depthR, hDispEq]
              have hOffR : (lay.rsp0 - 48#64 - BitVec.ofNat 64 (0#64 - disp).toNat).toNat = lay.rsp0.toNat - 48 - (0#64 - disp).toNat := by
                rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by omega)]; omega),
                    bv64_sub_nat_toNat (by omega)]
              have hRspNat : (lay.rsp0 - BitVec.ofNat 64 (48 + cfg.frameSize)).toNat = lay.rsp0.toNat - (48 + cfg.frameSize) :=
                bv64_sub_nat_toNat (by omega)
              have h1 : inRangeSpanB (lay.rsp0 - 48#64 - BitVec.ofNat 64 (0#64 - disp).toNat) 8
                  (lay.rsp0 - BitVec.ofNat 64 (48 + cfg.frameSize), BitVec.ofNat 64 (48 + cfg.frameSize)) = true := by
                apply inRangeSpanB_of_nat (by decide) (by omega) (by omega)
                  (by rw [hRspNat]; omega) (by rw [hOffR, hRspNat]; omega) (by rw [hOffR, hRspNat]; omega)
              change inRangeSpanB _ _ _ || false = true; rw [h1]; rfl
            dsimp only at hS ⊢
            split at hS
            · simp only [Option.some.injEq] at hS; subst hS
              rw [hInR]; simp only [↓reduceIte]
              rw [hSim.rbpC, hSim.rbpR, hDispEq, hDispEq, ← hSim.slots_eq (0#64 - disp).toNat hV]
              exact ⟨_, a', rfl, ha', bodySim_weaken (bodySim_set_flags hSim) hLe⟩
            · cases hS
          cases ei with
          | cmpRbp8 d v len =>
              simp only [Bool.and_eq_true] at hChk'
              unfold stepExtReloc at hStepC ⊢; dsimp only at hStepC ⊢; rw [← hSim.pc_eq]
              exact hCmpHelper (sx8 d) (sx8 v) len hChk'.1 hChk'.2 hStepC
          | cmpRbp32_8 disp v len =>
              simp only [Bool.and_eq_true] at hChk'
              unfold stepExtReloc at hStepC ⊢; dsimp only at hStepC ⊢; rw [← hSim.pc_eq]
              exact hCmpHelper (disp.signExtend 64) (sx8 v) len hChk'.1 hChk'.2 hStepC
          | cmpRbp32_32 disp imm len =>
              simp only [Bool.and_eq_true] at hChk'
              unfold stepExtReloc at hStepC ⊢; dsimp only at hStepC ⊢; rw [← hSim.pc_eq]
              exact hCmpHelper (disp.signExtend 64) (imm.signExtend 64) len hChk'.1 hChk'.2 hStepC
          | loadU8Sib dst base idx len =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hChk'
              rcases hChk' with ⟨⟨⟨⟨⟨hSc, rfl⟩, hRdiTag⟩, hHasIdx⟩, hSmIdx⟩, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              have hDstNeRsp : (dst == .rsp) = false := by cases dst <;> first | exact absurd hSc (by decide) | rfl
              have ⟨hRdiC, hRdiR⟩ := hSim.rdi_in hRdiTag
              have hIdxEq := hSim.reg_eq idx hHasIdx
              have hIdxSm := hSim.reg_small idx hSmIdx
              unfold stepExtReloc stepRANonCall at hStepC ⊢
              dsimp only [SubWidth.toLoadWidth, X86_64CallLinkSem.LoadWidth.byteWidth] at hStepC ⊢
              rw [hRdiC] at hStepC; rw [← hSim.pc_eq]
              cases hRdC : inAnyRangeSpanB (0x20000#64 + sC.regs idx) 1 (entry op input).readable with
              | false => simp only [hRdC, Bool.false_eq_true, ↓reduceIte] at hStepC; cases hStepC
              | true =>
                  simp only [hRdC, hDstNeRsp, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at hStepC
                  subst hStepC
                  have hIdxLt : (sC.regs idx).toNat < input.length :=
                    canonical_input_readable_of_small hIdxSm hLen hRdC
                  have hRdR : inAnyRangeSpanB (sR.regs .rdi + sR.regs idx) 1 (relocReadable lay input.length) = true := by
                    rw [hRdiR, ← hIdxEq]
                    unfold relocReadable inAnyRangeSpanB inRangeOf
                    have h1 : inRangeSpanB (lay.inPtr + sC.regs idx) 1 (lay.inPtr, BitVec.ofNat 64 input.length) = true := by
                      apply inRangeSpanB_of_nat (by decide) (by omega) (by omega) (by omega)
                      · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
                      · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
                    simp only [List.any, h1, Bool.true_or]
                  simp only [hRdR, hDstNeRsp, ↓reduceIte, Bool.false_eq_true]
                  have hReadEq : X86_64CallLinkSem.readLoadWidth sC.mem (0x20000#64 + sC.regs idx) .u8 =
                      X86_64CallLinkSem.readLoadWidth sR.mem (sR.regs .rdi + sR.regs idx) .u8 := by
                    unfold X86_64CallLinkSem.readLoadWidth NobleMemSem.readU8Bv
                    have hOf : BitVec.ofNat 64 (sC.regs idx).toNat = sC.regs idx :=
                      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sC.regs idx).isLt])
                    have hIn := hSim.input_eq (sC.regs idx).toNat hIdxLt
                    rw [hOf] at hIn
                    rw [hRdiR, ← hIdxEq, hIn.1, hIn.2]
                  have hReadSm : (X86_64CallLinkSem.readLoadWidth sC.mem (0x20000#64 + sC.regs idx) .u8).toNat < 4096 := by
                    unfold X86_64CallLinkSem.readLoadWidth NobleMemSem.readU8Bv
                    exact bv64_u8_zext_lt _
                  rw [← hReadEq]
                  refine ⟨_, a', rfl, ha', bodySim_weaken ?_ hLe⟩
                  exact bodySim_update_reg (sm := true) hSim hSc (fun _ => hReadSm) hSim.flags_eq
          | loadU8RdiDisp dst d len =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hChk'
              rcases hChk' with ⟨⟨⟨hSc, hRdiTag⟩, hdLt⟩, hTgt⟩
              obtain ⟨a', ha', hLe⟩ := hTarget _ _ hTgt
              have ⟨hRdiC, hRdiR⟩ := hSim.rdi_in hRdiTag
              have hSxEq : sx8 d = BitVec.ofNat 64 d.toNat := by
                unfold sx8
                have hnn : d.toBitVec.msb = false := by
                  rw [BitVec.msb_eq_decide]; exact decide_eq_false (by change ¬(d.toNat ≥ 128); omega)
                rw [BitVec.signExtend_eq_setWidth_of_msb_false hnn]
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 64),
                    Nat.mod_eq_of_lt (by change d.toNat < 2 ^ 64; omega)]; rfl
              have hSxSm : (sx8 d).toNat < 4096 := by
                rw [hSxEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              unfold stepExtReloc at hStepC ⊢; dsimp only at hStepC ⊢
              rw [hRdiC] at hStepC; rw [← hSim.pc_eq]
              cases hRdC : inAnyRangeSpanB (0x20000#64 + sx8 d) 1 (entry op input).readable with
              | false => simp only [hRdC, Bool.false_eq_true, ↓reduceIte] at hStepC; cases hStepC
              | true =>
                  simp only [hRdC, ↓reduceIte, Option.some.injEq] at hStepC; subst hStepC
                  have hDLtLen : d.toNat < input.length := by
                    have h := canonical_input_readable_of_small hSxSm hLen hRdC
                    rw [hSxEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; exact h
                  have hRdR : inAnyRangeSpanB (sR.regs .rdi + sx8 d) 1 (relocReadable lay input.length) = true := by
                    rw [hRdiR, hSxEq]
                    unfold relocReadable inAnyRangeSpanB inRangeOf
                    have h1 : inRangeSpanB (lay.inPtr + BitVec.ofNat 64 d.toNat) 1 (lay.inPtr, BitVec.ofNat 64 input.length) = true := by
                      apply inRangeSpanB_of_nat (by decide) (by omega) (by omega) (by omega)
                      · rw [bv64_add_nat_toNat (by omega)]; omega
                      · rw [bv64_add_nat_toNat (by omega)]; omega
                    simp only [List.any, h1, Bool.true_or]
                  simp only [hRdR, ↓reduceIte]
                  have hIn := hSim.input_eq d.toNat hDLtLen
                  rw [hRdiR, hSxEq, hIn.1, hIn.2]
                  refine ⟨_, a', rfl, ha', bodySim_weaken ?_ hLe⟩
                  exact bodySim_update_reg (sm := true) (v := (input.getD d.toNat 0).toBitVec.zeroExtend 64) hSim hSc (fun _ => bv64_u8_zext_lt _) hSim.flags_eq
          | storeRdi _ _ => cases hChk'

/-! ============================================================================
    SECTION 6: Prologue, Output-Block, Epilogue & Full Multi-Step Simulation
    ============================================================================ -/

/-- Reflexive-transitive multi-step relation for `stepReloc` (arbitrary intermediate states). -/
private inductive ExecRelocSteps (p : Parser) (rr wr : List MemRange) :
    Nat → RALinkedState → RALinkedState → Prop where
  | nil {s : RALinkedState} : ExecRelocSteps p rr wr 0 s s
  | cons {s t u : RALinkedState} {n : Nat} :
      s.halted = false → stepReloc p rr wr s = some t →
      ExecRelocSteps p rr wr n t u → ExecRelocSteps p rr wr (n + 1) s u

private theorem execRelocSteps_append_execReloc {p rr wr n1 n2 s1 s2 s3}
    (h1 : ExecRelocSteps p rr wr n1 s1 s2) (h2 : ExecReloc p rr wr n2 s2 s3) :
    ExecReloc p rr wr (n1 + n2) s1 s3 := by
  induction h1 with
  | nil => simpa using h2
  | cons hl hs _ ih =>
      rw [Nat.add_right_comm]
      exact .cons hl hs (ih h2)

private theorem step_of_decodeLinked {p rr s inst len}
    (hDec : decodeLinkedPrefix (p.code.drop s.pc) = some (inst, len)) :
    step p rr s = stepRANonCall rr writable inst s (s.pc + len) := by
  unfold step decodeLinkedAt; rw [hDec]

private theorem stepReloc_of_decodeLinked {p rr wr s inst len}
    (hDec : decodeLinkedPrefix (p.code.drop s.pc) = some (inst, len)) :
    stepReloc p rr wr s = stepRANonCall rr wr inst s (s.pc + len) := by
  unfold stepReloc decodeLinkedAt; rw [hDec]

private theorem step_of_decodeExt {p rr s ei}
    (hNone : decodeLinkedPrefix (p.code.drop s.pc) = none)
    (hExt : decodeExtPrefix (p.code.drop s.pc) = some ei) :
    step p rr s = stepExtReloc rr writable ei s := by
  rw [← stepReloc_canonical_eq]
  unfold stepReloc decodeLinkedAt extensionReloc; rw [hNone, hExt]

private theorem stepReloc_of_decodeExt {p rr wr s ei}
    (hNone : decodeLinkedPrefix (p.code.drop s.pc) = none)
    (hExt : decodeExtPrefix (p.code.drop s.pc) = some ei) :
    stepReloc p rr wr s = stepExtReloc rr wr ei s := by
  unfold stepReloc decodeLinkedAt extensionReloc; rw [hNone, hExt]

private theorem checkLinkedSeqLen_cons {cs pc inst rest endPc}
    (h : checkLinkedSeqLen cs pc (inst :: rest) = some endPc) :
    ∃ len, decodeLinkedPrefix cs = some (inst, len) ∧
      checkLinkedSeqLen (cs.drop len) (pc + len) rest = some endPc := by
  unfold checkLinkedSeqLen at h
  cases hd : decodeLinkedPrefix cs with
  | none => rw [hd] at h; cases h
  | some pair =>
      rcases pair with ⟨dInst, len⟩
      rw [hd] at h; dsimp only at h
      split at h
      · rename_i heq
        exact ⟨len, congrArg (fun x => some (x, len)) (beq_iff_eq.mp heq), h⟩
      · cases h

private theorem checkLinkedSeq_cons {cs inst rest}
    (h : checkLinkedSeq cs (inst :: rest) = true) :
    ∃ len, decodeLinkedPrefix cs = some (inst, len) ∧
      checkLinkedSeq (cs.drop len) rest = true := by
  unfold checkLinkedSeq at h
  cases hd : decodeLinkedPrefix cs with
  | none => rw [hd] at h; cases h
  | some pair =>
      rcases pair with ⟨dInst, len⟩
      rw [hd] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨len, congrArg (fun x => some (x, len)) h.1, h.2⟩

private theorem exec_cons_inv {p rr n s sFin} (hl : s.halted = false)
    (hEx : Exec p rr n s sFin) :
    ∃ n' s', n = n' + 1 ∧ step p rr s = some s' ∧ Exec p rr n' s' sFin := by
  cases hEx with
  | ret hh => rw [hl] at hh; cases hh
  | cons _ hs hRest => exact ⟨_, _, rfl, hs, hRest⟩

private theorem stepRANonCall_loadSpillInst (rr wr : List MemRange) (dst : Gpr) (off : Nat)
    (hDst : dst ≠ .rsp) (hOff : off < 256) (s : RALinkedState) (next : Nat) :
    stepRANonCall rr wr (loadSpillInst dst off) s next =
      some { s with regs := updateReg s.regs dst (readMem64Le s.mem (s.regs .rbp - BitVec.ofNat 64 off)), pc := next } := by
  have hNe : (dst == .rsp) = false := beq_false_of_ne hDst
  unfold loadSpillInst
  split
  · unfold stepRANonCall; dsimp only; rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hOf : (UInt8.ofNat off).toNat = off := by
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 256)]
    rw [hOf]
  · unfold stepRANonCall; dsimp only; rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem stepRANonCall_storeSpillInst (rr wr : List MemRange) (off : Nat) (src : Gpr)
    (hOff : off < 256) (s : RALinkedState) (next : Nat) :
    stepRANonCall rr wr (storeSpillInst off src) s next =
      some { s with mem := writeMem64Le s.mem (s.regs .rbp - BitVec.ofNat 64 off) (s.regs src), pc := next } := by
  unfold storeSpillInst
  split
  · unfold stepRANonCall; dsimp only
    have hOf : (UInt8.ofNat off).toNat = off := by
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 256)]
    rw [hOf]
  · unfold stepRANonCall; rfl

private theorem stepRANonCall_subRspInst (rr wr : List MemRange) (frameSize : Nat)
    (hFs : frameSize ≤ 256) (s : RALinkedState) (next : Nat) :
    stepRANonCall rr wr (subRspInst frameSize) s next =
      some { s with
        regs := updateReg s.regs .rsp (s.regs .rsp - BitVec.ofNat 64 frameSize)
        stackDepth := s.stackDepth + frameSize
        peakStack := max s.peakStack (s.stackDepth + frameSize)
        pc := next } := by
  have hSx8 : frameSize < 128 → (BitVec.ofNat 8 frameSize).signExtend 64 = BitVec.ofNat 64 frameSize := by
    intro hlt
    have hmsb : (BitVec.ofNat 8 frameSize).msb = false := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hSx32 : (BitVec.ofNat 32 frameSize).signExtend 64 = BitVec.ofNat 64 frameSize := by
    have hmsb : (BitVec.ofNat 32 frameSize).msb = false := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hSub : evalAluOp .sub (s.regs .rsp) (BitVec.ofNat 64 frameSize) = s.regs .rsp - BitVec.ofNat 64 frameSize := rfl
  unfold subRspInst
  split
  · rename_i hlt; unfold stepRANonCall; dsimp only
    have h8 : (BitVec.ofNat 8 frameSize).toNat = frameSize := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [beq_self_eq_true, ↓reduceIte, hSx8 hlt, hSub, h8, hlt, decide_true, Bool.and_self]
  · unfold stepRANonCall; dsimp only
    have h32 : (BitVec.ofNat 32 frameSize).toNat = frameSize := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [beq_self_eq_true, ↓reduceIte, hSx32, hSub, h32, show frameSize < 2 ^ 31 by omega, decide_true, Bool.and_self]

private theorem stepRANonCall_addRspInst (rr wr : List MemRange) (frameSize : Nat)
    (hFs : frameSize ≤ 256) (s : RALinkedState) (next : Nat)
    (hDepth : frameSize ≤ s.stackDepth) :
    stepRANonCall rr wr (addRspInst frameSize) s next =
      some { s with
        regs := updateReg s.regs .rsp (s.regs .rsp + BitVec.ofNat 64 frameSize)
        stackDepth := s.stackDepth - frameSize
        pc := next } := by
  have hSx8 : frameSize < 128 → (BitVec.ofNat 8 frameSize).signExtend 64 = BitVec.ofNat 64 frameSize := by
    intro hlt
    have hmsb : (BitVec.ofNat 8 frameSize).msb = false := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hSx32 : (BitVec.ofNat 32 frameSize).signExtend 64 = BitVec.ofNat 64 frameSize := by
    have hmsb : (BitVec.ofNat 32 frameSize).msb = false := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hAdd : evalAluOp .add (s.regs .rsp) (BitVec.ofNat 64 frameSize) = s.regs .rsp + BitVec.ofNat 64 frameSize := rfl
  unfold addRspInst
  split
  · rename_i hlt; unfold stepRANonCall; dsimp only
    have h8 : (BitVec.ofNat 8 frameSize).toNat = frameSize := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hNeSub : (AluOp.add == AluOp.sub) = false := rfl
    simp only [beq_self_eq_true, hNeSub, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hSx8 hlt, hAdd, h8, hlt, hDepth, decide_true, Bool.and_self]
  · unfold stepRANonCall; dsimp only
    have h32 : (BitVec.ofNat 32 frameSize).toNat = frameSize := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hNeSub : (AluOp.add == AluOp.sub) = false := rfl
    simp only [beq_self_eq_true, hNeSub, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hSx32, hAdd, h32,
      show frameSize < 2 ^ 31 by omega, hDepth, decide_true, Bool.and_self]

/-- Opaque-state invariant across the 6 prologue pushes (zero nested `writeMem64Le` terms!). -/
private structure PushInv (lay : RelocatableLayout) (cfg : ParserRelocCfg) (input : List UInt8)
    (k : Nat) (sC sR : RALinkedState) : Prop where
  pc_eq    : sC.pc = sR.pc
  liveC    : sC.halted = false
  liveR    : sR.halted = false
  depthC   : sC.stackDepth = 8 * k
  depthR   : sR.stackDepth = 8 * k
  peakC    : sC.peakStack = 8 * k
  peakR    : sR.peakStack = 8 * k
  rspC     : sC.regs .rsp = 0x80008#64 - BitVec.ofNat 64 (8 * k)
  rspR     : sR.regs .rsp = lay.rsp0 - BitVec.ofNat 64 (8 * k)
  rdiC     : sC.regs .rdi = 0x10000#64
  rdiR     : sR.regs .rdi = lay.outPtr
  rsiC     : sC.regs .rsi = 0x20000#64
  rsiR     : sR.regs .rsi = lay.inPtr
  rdx_eq   : sC.regs .rdx = sR.regs .rdx
  rcx_eq   : sC.regs .rcx = sR.regs .rcx
  r12R     : sR.regs .r12 = lay.initRegs .r12
  r13R     : sR.regs .r13 = lay.initRegs .r13
  r14R     : sR.regs .r14 = lay.initRegs .r14
  r15R     : sR.regs .r15 = lay.initRegs .r15
  rbpR     : sR.regs .rbp = lay.initRegs .rbp
  saved    : ∀ j : Nat, 1 ≤ j → j ≤ k →
               readMem64Le sR.mem (lay.rsp0 - BitVec.ofNat 64 (8 * j)) =
                 match j with
                 | 1 => lay.initRegs .rbx
                 | 2 => lay.initRegs .r12
                 | 3 => lay.initRegs .r13
                 | 4 => lay.initRegs .r14
                 | 5 => lay.initRegs .r15
                 | _ => lay.initRegs .rbp
  saved_ret : readMem64Le sR.mem lay.rsp0 = lay.retAddr
  frame_eq : ∀ d : Nat, 8 ≤ d → d ≤ cfg.frameSize → d % 8 = 0 →
               readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 d) =
               readMem64Le sR.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 d)
  input_eq : ∀ i : Nat, i < input.length →
               sC.mem (0x20000#64 + BitVec.ofNat 64 i) = input.getD i 0 ∧
               sR.mem (lay.inPtr + BitVec.ofNat 64 i) = input.getD i 0
  out_clean : ∀ b : Nat, b < 32 →
                sC.mem (0x10000#64 + BitVec.ofNat 64 b) = 0xaa ∧
                sR.mem (lay.outPtr + BitVec.ofNat 64 b) = lay.mem0 (lay.outPtr + BitVec.ofNat 64 b)
  frame    : memFramePreserved lay.mem0 sR.mem (writableRangesOf lay (48 + cfg.frameSize))

private theorem pushInv_step {lay cfg input k sC sR p op r len}
    (hLen : input.length ≤ 4097)
    (hPre : ValidRelocatablePre lay input.length (48 + cfg.frameSize) input)
    (hFrameLe : cfg.frameSize ≤ 256) (hK : k < 6)
    (hInv : PushInv lay cfg input k sC sR)
    (hDec : decodeLinkedPrefix (p.code.drop sC.pc) = some (.base (.pushReg r), len))
    (hVal : sR.regs r = match k + 1 with
      | 1 => lay.initRegs .rbx | 2 => lay.initRegs .r12 | 3 => lay.initRegs .r13
      | 4 => lay.initRegs .r14 | 5 => lay.initRegs .r15 | _ => lay.initRegs .rbp) :
    ∃ sC' sR',
      step p (entry op input).readable sC = some sC' ∧
      stepReloc p (relocReadable lay input.length) (relocWritable lay) sR = some sR' ∧
      sC'.pc = sC.pc + len ∧
      PushInv lay cfg input (k + 1) sC' sR' := by
  have hRspGe := hPre.rspMin
  have hRspMax := hPre.rspMax
  have hInNW := hPre.inNoWrap
  have hInStk := hPre.inStackDisj
  have hOutNW := hPre.outNoWrap
  have hOutStk := hPre.outStackDisj
  have hLenEq := hPre.inLenEq
  have hDecR : decodeLinkedPrefix (p.code.drop sR.pc) = some (.base (.pushReg r), len) := by
    rw [← hInv.pc_eq]; exact hDec
  have hStepC := step_of_decodeLinked (rr := (entry op input).readable) hDec
  have hStepR := stepReloc_of_decodeLinked (rr := relocReadable lay input.length) (wr := relocWritable lay) hDecR
  unfold stepRANonCall at hStepC hStepR
  have h80008 := bv64_80008_toNat
  have h20000 := bv64_20000_toNat
  have h10000 := bv64_10000_toNat
  have hSubC : 0x80008#64 - BitVec.ofNat 64 (8 * k) - 8#64 = 0x80008#64 - BitVec.ofNat 64 (8 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]; omega),
        bv64_sub_nat_toNat (by rw [h80008]; omega), bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]; omega
  have hSubR : lay.rsp0 - BitVec.ofNat 64 (8 * k) - 8#64 = lay.rsp0 - BitVec.ofNat 64 (8 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by omega)]; omega),
        bv64_sub_nat_toNat (by omega), bv64_sub_nat_toNat (by omega)]; omega
  have hAddrC : (0x80008#64 - BitVec.ofNat 64 (8 * (k + 1))).toNat = 0x80008 - 8 * (k + 1) := by
    rw [bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]
  have hAddrR : (lay.rsp0 - BitVec.ofNat 64 (8 * (k + 1))).toNat = lay.rsp0.toNat - 8 * (k + 1) := by
    rw [bv64_sub_nat_toNat (by omega)]
  refine ⟨_, _, hStepC, hStepR, rfl, ?_⟩
  refine
    { pc_eq := by simp [hInv.pc_eq]
      liveC := hInv.liveC, liveR := hInv.liveR
      depthC := by simp [hInv.depthC]; omega
      depthR := by simp [hInv.depthR]; omega
      peakC := by simp [hInv.peakC, hInv.depthC]; omega
      peakR := by simp [hInv.peakR, hInv.depthR]; omega
      rspC := by simp [updateReg_eq, hInv.rspC, hSubC]
      rspR := by simp [updateReg_eq, hInv.rspR, hSubR]
      rdiC := by dsimp only; rw [updateReg_ne _ _ (by decide : Gpr.rdi ≠ .rsp)]; exact hInv.rdiC
      rdiR := by dsimp only; rw [updateReg_ne _ _ (by decide : Gpr.rdi ≠ .rsp)]; exact hInv.rdiR
      rsiC := by dsimp only; rw [updateReg_ne _ _ (by decide : Gpr.rsi ≠ .rsp)]; exact hInv.rsiC
      rsiR := by dsimp only; rw [updateReg_ne _ _ (by decide : Gpr.rsi ≠ .rsp)]; exact hInv.rsiR
      rdx_eq := by dsimp only; rw [updateReg_ne _ _ (by decide : Gpr.rdx ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rdx ≠ .rsp)]; exact hInv.rdx_eq
      rcx_eq := by dsimp only; rw [updateReg_ne _ _ (by decide : Gpr.rcx ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rcx ≠ .rsp)]; exact hInv.rcx_eq
      r12R := by dsimp only; rw [updateReg_ne _ _ (by decide : Gpr.r12 ≠ .rsp)]; exact hInv.r12R
      r13R := by dsimp only; rw [updateReg_ne _ _ (by decide : Gpr.r13 ≠ .rsp)]; exact hInv.r13R
      r14R := by dsimp only; rw [updateReg_ne _ _ (by decide : Gpr.r14 ≠ .rsp)]; exact hInv.r14R
      r15R := by dsimp only; rw [updateReg_ne _ _ (by decide : Gpr.r15 ≠ .rsp)]; exact hInv.r15R
      rbpR := by dsimp only; rw [updateReg_ne _ _ (by decide : Gpr.rbp ≠ .rsp)]; exact hInv.rbpR
      saved := fun j hj1 hj2 => by
        dsimp only; rw [hInv.rspR, hSubR]
        by_cases heq : j = k + 1
        · subst heq; rw [readMem64Le_writeMem64Le_eq]; exact hVal
        · rw [readMem64Le_writeMem64Le_disj_nat _ _ _ _
                (by rw [bv64_sub_nat_toNat (by omega)]; omega)
                (by rw [hAddrR]; omega)
                (by rw [bv64_sub_nat_toNat (by omega), hAddrR]; omega)]
          exact hInv.saved j hj1 (by omega)
      saved_ret := by
        dsimp only; rw [hInv.rspR, hSubR]
        rw [readMem64Le_writeMem64Le_disj_nat _ _ _ _ (by omega) (by rw [hAddrR]; omega) (by rw [hAddrR]; omega)]
        exact hInv.saved_ret
      frame_eq := fun d hd1 hd2 hdMod => by
        dsimp only; rw [hInv.rspC, hSubC, hInv.rspR, hSubR]
        have hDC : (0x80008#64 - 48#64 - BitVec.ofNat 64 d).toNat = 0x80008 - 48 - d := by
          rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]; omega), bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]
        have hDR : (lay.rsp0 - 48#64 - BitVec.ofNat 64 d).toNat = lay.rsp0.toNat - 48 - d := by
          rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by omega)]; omega), bv64_sub_nat_toNat (by omega)]
        rw [readMem64Le_writeMem64Le_disj_nat _ _ _ _ (by rw [hDC]; omega) (by rw [hAddrC]; omega) (by rw [hDC, hAddrC]; omega),
            readMem64Le_writeMem64Le_disj_nat _ _ _ _ (by rw [hDR]; omega) (by rw [hAddrR]; omega) (by rw [hDR, hAddrR]; omega)]
        exact hInv.frame_eq d hd1 hd2 hdMod
      input_eq := fun i hi => by
        dsimp only; rw [hInv.rspC, hSubC, hInv.rspR, hSubR]
        constructor
        · rw [writeMem64Le_outside_nat _ _ _ _ (by rw [hAddrC]; omega)
                (by rw [bv64_add_nat_toNat (by rw [h20000]; omega), h20000, hAddrC]; omega)]
          exact (hInv.input_eq i hi).1
        · rw [writeMem64Le_outside_nat _ _ _ _ (by rw [hAddrR]; omega)
                (by rw [bv64_add_nat_toNat (by omega), hAddrR]; omega)]
          exact (hInv.input_eq i hi).2
      out_clean := fun b hb => by
        dsimp only; rw [hInv.rspC, hSubC, hInv.rspR, hSubR]
        constructor
        · rw [writeMem64Le_outside_nat _ _ _ _ (by rw [hAddrC]; omega)
                (by rw [bv64_add_nat_toNat (by rw [h10000]; omega), h10000, hAddrC]; omega)]
          exact (hInv.out_clean b hb).1
        · rw [writeMem64Le_outside_nat _ _ _ _ (by rw [hAddrR]; omega)
                (by rw [bv64_add_nat_toNat (by omega), hAddrR]; omega)]
          exact (hInv.out_clean b hb).2
      frame := by
        dsimp only; rw [hInv.rspR, hSubR]
        have h48f : (lay.rsp0 - BitVec.ofNat 64 (48 + cfg.frameSize)).toNat = lay.rsp0.toNat - (48 + cfg.frameSize) :=
          bv64_sub_nat_toNat (by omega)
        have hLen56 : (BitVec.ofNat 64 (48 + cfg.frameSize + 8)).toNat = 48 + cfg.frameSize + 8 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        apply memFramePreserved_writeMem64Le_in_range hInv.frame
          (r := stackRangeOf lay (48 + cfg.frameSize)) (by simp [writableRangesOf])
        · simp only [stackRangeOf]; rw [h48f, hLen56]; omega
        · simp only [stackRangeOf]; rw [h48f, hAddrR]; omega
        · simp only [stackRangeOf]; rw [h48f, hLen56, hAddrR]; omega }

/-- The 10-instruction System V prologue simulation. -/
private theorem prologue_sim {p : Parser} {lay : RelocatableLayout} {op : BitVec 64}
    {input : List UInt8} {n : Nat} {sCFin : RALinkedState}
    (hPre : ValidRelocatablePre lay input.length (48 + (parserRelocCfg p).frameSize) input)
    (hLen : input.length ≤ 4097)
    (hProl : checkLinkedSeqLen p.code 0 (prologueInsts (parserRelocCfg p)) = some (parserRelocCfg p).bodyStart)
    (hOutB : 8 ≤ (parserRelocCfg p).outSlot ∧ (parserRelocCfg p).outSlot ≤ (parserRelocCfg p).frameSize ∧ (parserRelocCfg p).outSlot % 8 = 0)
    (hInB : 8 ≤ (parserRelocCfg p).inSlot ∧ (parserRelocCfg p).inSlot ≤ (parserRelocCfg p).frameSize ∧ (parserRelocCfg p).inSlot % 8 = 0)
    (hNe : (parserRelocCfg p).outSlot ≠ (parserRelocCfg p).inSlot)
    (hEx : Exec p (entry op input).readable n
      (mkInitialRAState (entry op input) (48 + (parserRelocCfg p).frameSize)
        (fun a => lay.mem0 (a - 0x80008#64 + lay.rsp0))) sCFin) :
    ∃ n' sC' sR',
      n = 10 + n' ∧
      sC'.pc = (parserRelocCfg p).bodyStart ∧
      Exec p (entry op input).readable n' sC' sCFin ∧
      ExecRelocSteps p (relocReadable lay input.length) (relocWritable lay) 10
        (mkRelocInitState lay op input.length) sR' ∧
      BodySim lay (parserRelocCfg p) input sC' sR' initBodyAbs := by
  let cfg := parserRelocCfg p
  have hFrameLe : cfg.frameSize ≤ 208 := by cases p <;> decide
  have hRspGe : 48 + cfg.frameSize ≤ lay.rsp0.toNat := hPre.rspMin
  have hRspMax := hPre.rspMax
  have hInNW := hPre.inNoWrap
  have hInStk := hPre.inStackDisj
  have hOutNW := hPre.outNoWrap
  have hOutStk := hPre.outStackDisj
  have hLenEq := hPre.inLenEq
  obtain ⟨l1, hd1, hP⟩ := checkLinkedSeqLen_cons hProl
  obtain ⟨l2, hd2, hP⟩ := checkLinkedSeqLen_cons hP
  obtain ⟨l3, hd3, hP⟩ := checkLinkedSeqLen_cons hP
  obtain ⟨l4, hd4, hP⟩ := checkLinkedSeqLen_cons hP
  obtain ⟨l5, hd5, hP⟩ := checkLinkedSeqLen_cons hP
  obtain ⟨l6, hd6, hP⟩ := checkLinkedSeqLen_cons hP
  obtain ⟨l7, hd7, hP⟩ := checkLinkedSeqLen_cons hP
  obtain ⟨l8, hd8, hP⟩ := checkLinkedSeqLen_cons hP
  obtain ⟨l9, hd9, hP⟩ := checkLinkedSeqLen_cons hP
  obtain ⟨l10, hd10, hEnd⟩ := checkLinkedSeqLen_cons hP
  simp only [checkLinkedSeqLen, Option.some.injEq] at hEnd
  simp only [List.drop_drop] at hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10
  let stackC : Mem := fun a => lay.mem0 (a - 0x80008#64 + lay.rsp0)
  let sC0 := mkInitialRAState (entry op input) (48 + cfg.frameSize) stackC
  let sR0 := mkRelocInitState lay op input.length
  have h80008 := bv64_80008_toNat
  have h20000 := bv64_20000_toNat
  have h10000 := bv64_10000_toNat
  have hInv0 : PushInv lay cfg input 0 sC0 sR0 := by
    refine
      { pc_eq := rfl, liveC := rfl, liveR := rfl, depthC := rfl, depthR := rfl, peakC := rfl, peakR := rfl
        rspC := rfl
        rspR := by simp [sR0, mkRelocInitState]
        rdiC := rfl, rdiR := rfl, rsiC := rfl, rsiR := rfl, rdx_eq := rfl, rcx_eq := rfl
        r12R := rfl, r13R := rfl, r14R := rfl, r15R := rfl, rbpR := rfl
        saved := fun _ hj1 hj2 => by omega
        saved_ret := by
          change readMem64Le lay.mem0 lay.rsp0 = lay.retAddr
          rw [readMem64Le_eq_readU64]; exact hPre.retAddrStored
        frame_eq := fun d hd1 hd2 _ => by
          apply readMem64Le_congr2; intro j hj
          have hAddrNat : (0x80008#64 - 48#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 j).toNat = 0x80008 - 48 - d + j := by
            rw [bv64_add_nat_toNat (by rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]; omega), bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]; omega),
                bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]; omega), bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]
          have hInStkC : X86_64RegAllocLinkedSem.inStackRegionB 0x80008#64 (48 + cfg.frameSize)
              (0x80008#64 - 48#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 j) = true := by
            unfold X86_64RegAllocLinkedSem.inStackRegionB X86_64RegAllocLinkedSem.inAddrRangeB BitVec.ult
            have hBase : (0x80008#64 - BitVec.ofNat 64 (48 + cfg.frameSize)).toNat = 0x80008 - (48 + cfg.frameSize) := by
              rw [bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]
            have hSub : ((0x80008#64 - 48#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 j) -
                (0x80008#64 - BitVec.ofNat 64 (48 + cfg.frameSize))).toNat = cfg.frameSize - d + j := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hAddrNat, hBase]; omega), hAddrNat, hBase]; omega
            rw [hSub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact decide_eq_true (by omega)
          have hShift : (0x80008#64 - 48#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 j) - 0x80008#64 + lay.rsp0 =
              lay.rsp0 - 48#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 j := by
            apply BitVec.eq_of_toNat_eq
            have h2 : (lay.rsp0 - 48#64 - BitVec.ofNat 64 d + BitVec.ofNat 64 j).toNat = lay.rsp0.toNat - 48 - d + j := by
              rw [bv64_add_nat_toNat (by rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by omega)]; omega), bv64_sub_nat_toNat (by omega)]; omega),
                  bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by omega)]; omega), bv64_sub_nat_toNat (by omega)]
            rw [h2, BitVec.toNat_add, BitVec.toNat_sub, hAddrNat, h80008]
            have hmod1 : (2 ^ 64 - 0x80008 + (0x80008 - 48 - d + j)) % 2 ^ 64 = 2 ^ 64 - (48 + d - j) := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [hmod1]
            have hmod2 : 2 ^ 64 - (48 + d - j) + lay.rsp0.toNat = 2 ^ 64 + (lay.rsp0.toNat - 48 - d + j) := by omega
            rw [hmod2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          dsimp only [sC0, sR0, mkInitialRAState, mkRelocInitState, entry, X86_64RegAllocLinkedSem.mkUnifiedMem]
          rw [hInStkC]; simp only [↓reduceIte]
          rw [writeMem64Le_outside_nat _ _ _ _ (by rw [h80008]; omega) (by rw [hAddrNat, h80008]; omega)]
          simp only [stackC, hShift]
        input_eq := fun i hi => by
          have hInC : X86_64RegAllocLinkedSem.inStackRegionB 0x80008#64 (48 + cfg.frameSize)
              (0x20000#64 + BitVec.ofNat 64 i) = false := by
            unfold X86_64RegAllocLinkedSem.inStackRegionB X86_64RegAllocLinkedSem.inAddrRangeB BitVec.ult
            have hBase : (0x80008#64 - BitVec.ofNat 64 (48 + cfg.frameSize)).toNat = 0x80008 - (48 + cfg.frameSize) := by
              rw [bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]
            have hAdd : (0x20000#64 + BitVec.ofNat 64 i).toNat = 0x20000 + i := by
              rw [bv64_add_nat_toNat (by rw [h20000]; omega), h20000]
            rw [BitVec.toNat_sub, hAdd, hBase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rw [Nat.mod_eq_of_lt (by omega)]
            exact decide_eq_false (by omega)
          constructor
          · dsimp only [sC0, mkInitialRAState, entry, X86_64RegAllocLinkedSem.mkUnifiedMem]
            rw [hInC]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_comm (0x20000#64), BitVec.add_sub_cancel,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), List.getD]
            simp [hi]
          · exact hPre.inputResident i hi
        out_clean := fun b hb => by
          have hOutC : X86_64RegAllocLinkedSem.inStackRegionB 0x80008#64 (48 + cfg.frameSize)
              (0x10000#64 + BitVec.ofNat 64 b) = false := by
            unfold X86_64RegAllocLinkedSem.inStackRegionB X86_64RegAllocLinkedSem.inAddrRangeB BitVec.ult
            have hBase : (0x80008#64 - BitVec.ofNat 64 (48 + cfg.frameSize)).toNat = 0x80008 - (48 + cfg.frameSize) := by
              rw [bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]
            have hAdd : (0x10000#64 + BitVec.ofNat 64 b).toNat = 0x10000 + b := by
              rw [bv64_add_nat_toNat (by rw [h10000]; omega), h10000]
            rw [BitVec.toNat_sub, hAdd, hBase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rw [Nat.mod_eq_of_lt (by omega)]
            exact decide_eq_false (by omega)
          constructor
          · dsimp only [sC0, mkInitialRAState, entry, X86_64RegAllocLinkedSem.mkUnifiedMem]
            rw [hOutC]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hSub : (0x10000#64 + BitVec.ofNat 64 b - 0x20000#64).toNat ≥ input.length := by
              rw [BitVec.toNat_sub, bv64_add_nat_toNat (by rw [h10000]; omega), h10000, h20000]
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [List.getD, List.getElem?_eq_none hSub]; rfl
          · rfl
        frame := fun _ _ => rfl }
  -- Steps 1..6: 6 pushes
  have hFrame256 : cfg.frameSize ≤ 256 := by omega
  obtain ⟨sC1, sR1, hsC1, hsR1, hpc1, hInv1⟩ := pushInv_step hLen hPre hFrame256 (by decide) hInv0 (by simpa [sC0, mkInitialRAState] using hd1) rfl
  obtain ⟨n1, t1, rfl, ht1, hEx1⟩ := exec_cons_inv hInv0.liveC hEx
  rw [hsC1] at ht1; cases ht1
  obtain ⟨sC2, sR2, hsC2, hsR2, hpc2, hInv2⟩ := pushInv_step hLen hPre hFrame256 (by decide) hInv1 (by rw [hpc1]; simpa [sC0, mkInitialRAState] using hd2) hInv1.r12R
  obtain ⟨n2, t2, rfl, ht2, hEx2⟩ := exec_cons_inv hInv1.liveC hEx1
  rw [hsC2] at ht2; cases ht2
  obtain ⟨sC3, sR3, hsC3, hsR3, hpc3, hInv3⟩ := pushInv_step hLen hPre hFrame256 (by decide) hInv2 (by rw [hpc2, hpc1]; simpa [sC0, mkInitialRAState, Nat.add_assoc] using hd3) hInv2.r13R
  obtain ⟨n3, t3, rfl, ht3, hEx3⟩ := exec_cons_inv hInv2.liveC hEx2
  rw [hsC3] at ht3; cases ht3
  obtain ⟨sC4, sR4, hsC4, hsR4, hpc4, hInv4⟩ := pushInv_step hLen hPre hFrame256 (by decide) hInv3 (by rw [hpc3, hpc2, hpc1]; simpa [sC0, mkInitialRAState, Nat.add_assoc] using hd4) hInv3.r14R
  obtain ⟨n4, t4, rfl, ht4, hEx4⟩ := exec_cons_inv hInv3.liveC hEx3
  rw [hsC4] at ht4; cases ht4
  obtain ⟨sC5, sR5, hsC5, hsR5, hpc5, hInv5⟩ := pushInv_step hLen hPre hFrame256 (by decide) hInv4 (by rw [hpc4, hpc3, hpc2, hpc1]; simpa [sC0, mkInitialRAState, Nat.add_assoc] using hd5) hInv4.r15R
  obtain ⟨n5, t5, rfl, ht5, hEx5⟩ := exec_cons_inv hInv4.liveC hEx4
  rw [hsC5] at ht5; cases ht5
  obtain ⟨sC6, sR6, hsC6, hsR6, hpc6, hInv6⟩ := pushInv_step hLen hPre hFrame256 (by decide) hInv5 (by rw [hpc5, hpc4, hpc3, hpc2, hpc1]; simpa [sC0, mkInitialRAState, Nat.add_assoc] using hd6) hInv5.rbpR
  obtain ⟨n6, t6, rfl, ht6, hEx6⟩ := exec_cons_inv hInv5.liveC hEx5
  rw [hsC6] at ht6; cases ht6
  -- Step 7: `mov rbp, rsp`
  have hDec7C : decodeLinkedPrefix (p.code.drop sC6.pc) = some (.base (.movRR .rbp .rsp), l7) := by
    rw [hpc6, hpc5, hpc4, hpc3, hpc2, hpc1]; simpa [sC0, mkInitialRAState, Nat.add_assoc] using hd7
  have hDec7R : decodeLinkedPrefix (p.code.drop sR6.pc) = some (.base (.movRR .rbp .rsp), l7) := by
    rw [← hInv6.pc_eq]; exact hDec7C
  obtain ⟨n7, sC7, rfl, hsC7, hEx7⟩ := exec_cons_inv hInv6.liveC hEx6
  rw [step_of_decodeLinked hDec7C] at hsC7; unfold stepRANonCall at hsC7; dsimp only at hsC7
  simp only [show (Gpr.rbp == .rsp) = false from rfl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsC7
  subst hsC7
  have hsR7 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR6 =
      some { sR6 with regs := updateReg sR6.regs .rbp (sR6.regs .rsp), pc := sR6.pc + l7 } := by
    rw [stepReloc_of_decodeLinked hDec7R]; unfold stepRANonCall; rfl
  let sR7 := { sR6 with regs := updateReg sR6.regs .rbp (sR6.regs .rsp), pc := sR6.pc + l7 }
  -- Step 8: `sub rsp, frameSize`
  have hDec8C : decodeLinkedPrefix (p.code.drop (sC6.pc + l7)) = some (subRspInst cfg.frameSize, l8) := by
    rw [hpc6, hpc5, hpc4, hpc3, hpc2, hpc1]; simpa [sC0, mkInitialRAState, Nat.add_assoc] using hd8
  have hDec8R : decodeLinkedPrefix (p.code.drop sR7.pc) = some (subRspInst cfg.frameSize, l8) := by
    dsimp only [sR7]; rw [← hInv6.pc_eq]; exact hDec8C
  obtain ⟨n8, sC8, rfl, hsC8, hEx8⟩ := exec_cons_inv (by exact hInv6.liveC) hEx7
  rw [step_of_decodeLinked hDec8C, stepRANonCall_subRspInst _ _ _ hFrame256] at hsC8
  simp only [Option.some.injEq] at hsC8; subst hsC8
  have hsR8 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR7 =
      some { sR7 with
        regs := updateReg sR7.regs .rsp (sR7.regs .rsp - BitVec.ofNat 64 cfg.frameSize)
        stackDepth := sR7.stackDepth + cfg.frameSize
        peakStack := max sR7.peakStack (sR7.stackDepth + cfg.frameSize)
        pc := sR7.pc + l8 } := by
    rw [stepReloc_of_decodeLinked hDec8R, stepRANonCall_subRspInst _ _ _ hFrame256]
  let sR8 := { sR7 with
    regs := updateReg sR7.regs .rsp (sR7.regs .rsp - BitVec.ofNat 64 cfg.frameSize)
    stackDepth := sR7.stackDepth + cfg.frameSize
    peakStack := max sR7.peakStack (sR7.stackDepth + cfg.frameSize)
    pc := sR7.pc + l8 }
  have hOutLt256 : cfg.outSlot < 256 := by have := hOutB.2.1; dsimp only [cfg] at hFrameLe ⊢; omega
  have hInLt256  : cfg.inSlot < 256  := by have := hInB.2.1; dsimp only [cfg] at hFrameLe ⊢; omega
  have hOutLeFr  : cfg.outSlot ≤ cfg.frameSize := hOutB.2.1
  have hInLeFr   : cfg.inSlot ≤ cfg.frameSize  := hInB.2.1
  have hOutGe8   : 8 ≤ cfg.outSlot := hOutB.1
  have hInGe8    : 8 ≤ cfg.inSlot  := hInB.1
  -- Step 9: `storeSpill outSlot rdi`
  have hDec9C : decodeLinkedPrefix (p.code.drop (sC6.pc + l7 + l8)) = some (storeSpillInst cfg.outSlot .rdi, l9) := by
    rw [hpc6, hpc5, hpc4, hpc3, hpc2, hpc1]; simpa [sC0, mkInitialRAState, Nat.add_assoc] using hd9
  have hDec9R : decodeLinkedPrefix (p.code.drop sR8.pc) = some (storeSpillInst cfg.outSlot .rdi, l9) := by
    dsimp only [sR8, sR7]; rw [← hInv6.pc_eq]; exact hDec9C
  obtain ⟨n9, sC9, rfl, hsC9, hEx9⟩ := exec_cons_inv (by exact hInv6.liveC) hEx8
  rw [step_of_decodeLinked hDec9C, stepRANonCall_storeSpillInst _ _ _ _ hOutLt256] at hsC9
  simp only [Option.some.injEq] at hsC9; subst hsC9
  have hsR9 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR8 =
      some { sR8 with mem := writeMem64Le sR8.mem (sR8.regs .rbp - BitVec.ofNat 64 cfg.outSlot) (sR8.regs .rdi), pc := sR8.pc + l9 } := by
    rw [stepReloc_of_decodeLinked hDec9R, stepRANonCall_storeSpillInst _ _ _ _ hOutLt256]
  let sR9 := { sR8 with mem := writeMem64Le sR8.mem (sR8.regs .rbp - BitVec.ofNat 64 cfg.outSlot) (sR8.regs .rdi), pc := sR8.pc + l9 }
  -- Step 10: `storeSpill inSlot rsi`
  have hDec10C : decodeLinkedPrefix (p.code.drop (sC6.pc + l7 + l8 + l9)) = some (storeSpillInst cfg.inSlot .rsi, l10) := by
    rw [hpc6, hpc5, hpc4, hpc3, hpc2, hpc1]; simpa [sC0, mkInitialRAState, Nat.add_assoc] using hd10
  have hDec10R : decodeLinkedPrefix (p.code.drop sR9.pc) = some (storeSpillInst cfg.inSlot .rsi, l10) := by
    dsimp only [sR9, sR8, sR7]; rw [← hInv6.pc_eq]; exact hDec10C
  obtain ⟨n10, sC10, rfl, hsC10, hEx10⟩ := exec_cons_inv (by exact hInv6.liveC) hEx9
  rw [step_of_decodeLinked hDec10C, stepRANonCall_storeSpillInst _ _ _ _ hInLt256] at hsC10
  simp only [Option.some.injEq] at hsC10; subst hsC10
  have hsR10 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR9 =
      some { sR9 with mem := writeMem64Le sR9.mem (sR9.regs .rbp - BitVec.ofNat 64 cfg.inSlot) (sR9.regs .rsi), pc := sR9.pc + l10 } := by
    rw [stepReloc_of_decodeLinked hDec10R, stepRANonCall_storeSpillInst _ _ _ _ hInLt256]
  let sR10 := { sR9 with mem := writeMem64Le sR9.mem (sR9.regs .rbp - BitVec.ofNat 64 cfg.inSlot) (sR9.regs .rsi), pc := sR9.pc + l10 }
  -- Arithmetic helpers for `BodySim` at `sC10, sR10`
  have hRbpC8 : sC6.regs .rsp = 0x80008#64 - 48#64 := hInv6.rspC
  have hRbpR8 : sR6.regs .rsp = lay.rsp0 - 48#64 := hInv6.rspR
  have hRspC8 : (0x80008#64 - 48#64) - BitVec.ofNat 64 cfg.frameSize = 0x80008#64 - BitVec.ofNat 64 (48 + cfg.frameSize) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by decide), h80008]; omega),
        bv64_sub_nat_toNat (by decide), bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]; omega
  have hRspR8 : (lay.rsp0 - 48#64) - BitVec.ofNat 64 cfg.frameSize = lay.rsp0 - BitVec.ofNat 64 (48 + cfg.frameSize) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by omega)]; omega),
        bv64_sub_nat_toNat (by omega), bv64_sub_nat_toNat (by omega)]; omega
  have hOutCNat : (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.outSlot).toNat = 0x80008 - 48 - cfg.outSlot := by
    rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by decide), h80008]; omega), bv64_sub_nat_toNat (by decide), h80008]
  have hOutRNat : (lay.rsp0 - 48#64 - BitVec.ofNat 64 cfg.outSlot).toNat = lay.rsp0.toNat - 48 - cfg.outSlot := by
    rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by omega)]; omega), bv64_sub_nat_toNat (by omega)]
  have hInCNat : (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.inSlot).toNat = 0x80008 - 48 - cfg.inSlot := by
    rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by decide), h80008]; omega), bv64_sub_nat_toNat (by decide), h80008]
  have hInRNat : (lay.rsp0 - 48#64 - BitVec.ofNat 64 cfg.inSlot).toNat = lay.rsp0.toNat - 48 - cfg.inSlot := by
    rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by omega)]; omega), bv64_sub_nat_toNat (by omega)]
  have hRbpEqC : updateReg (updateReg sC6.regs .rbp (sC6.regs .rsp)) .rsp (sC6.regs .rsp - BitVec.ofNat 64 cfg.frameSize) .rbp =
      0x80008#64 - 48#64 := by
    rw [updateReg_ne _ _ (by decide : Gpr.rbp ≠ .rsp), updateReg_eq, hRbpC8]
  have hRbpEqR : sR8.regs .rbp = lay.rsp0 - 48#64 := by
    dsimp only [sR8, sR7]; rw [updateReg_ne _ _ (by decide : Gpr.rbp ≠ .rsp), updateReg_eq, hRbpR8]
  have hRdiEqC : updateReg (updateReg sC6.regs .rbp (sC6.regs .rsp)) .rsp (sC6.regs .rsp - BitVec.ofNat 64 cfg.frameSize) .rdi = 0x10000#64 := by
    rw [updateReg_ne _ _ (by decide : Gpr.rdi ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rdi ≠ .rbp), hInv6.rdiC]
  have hRdiEqR : sR8.regs .rdi = lay.outPtr := by
    dsimp only [sR8, sR7]
    rw [updateReg_ne _ _ (by decide : Gpr.rdi ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rdi ≠ .rbp), hInv6.rdiR]
  have hRsiEqC : updateReg (updateReg sC6.regs .rbp (sC6.regs .rsp)) .rsp (sC6.regs .rsp - BitVec.ofNat 64 cfg.frameSize) .rsi = 0x20000#64 := by
    rw [updateReg_ne _ _ (by decide : Gpr.rsi ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rsi ≠ .rbp), hInv6.rsiC]
  have hRsiEqR : sR9.regs .rsi = lay.inPtr := by
    dsimp only [sR9, sR8, sR7]
    rw [updateReg_ne _ _ (by decide : Gpr.rsi ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rsi ≠ .rbp), hInv6.rsiR]
  have hSavedDisj : ∀ k : Nat, 1 ≤ k → k ≤ 6 →
      readMem64Le sR10.mem (lay.rsp0 - BitVec.ofNat 64 (8 * k)) =
      readMem64Le sR6.mem (lay.rsp0 - BitVec.ofNat 64 (8 * k)) := by
    intro k hk1 hk2
    dsimp only [sR10, sR9]; rw [hRbpEqR]
    rw [readMem64Le_writeMem64Le_disj_nat _ _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega) (by rw [hInRNat]; omega)
          (by rw [bv64_sub_nat_toNat (by omega), hInRNat]; omega),
        readMem64Le_writeMem64Le_disj_nat _ _ _ _ (by rw [bv64_sub_nat_toNat (by omega)]; omega) (by rw [hOutRNat]; omega)
          (by rw [bv64_sub_nat_toNat (by omega), hOutRNat]; omega)]
  have hPcEnd : sC6.pc + l7 + l8 + l9 + l10 = cfg.bodyStart := by
    rw [hpc6, hpc5, hpc4, hpc3, hpc2, hpc1]
    have h0 : sC0.pc = 0 := rfl
    rw [h0] at *; omega
  have hSteps10 : ExecRelocSteps p (relocReadable lay input.length) (relocWritable lay) 10 sR0 sR10 :=
    .cons hInv0.liveR hsR1 (.cons hInv1.liveR hsR2 (.cons hInv2.liveR hsR3 (.cons hInv3.liveR hsR4
      (.cons hInv4.liveR hsR5 (.cons hInv5.liveR hsR6 (.cons hInv6.liveR hsR7 (.cons hInv6.liveR hsR8
        (.cons hInv6.liveR hsR9 (.cons hInv6.liveR hsR10 .nil)))))))))
  let sC10' : RALinkedState :=
    { regs := updateReg (updateReg sC6.regs .rbp (sC6.regs .rsp)) .rsp (sC6.regs .rsp - BitVec.ofNat 64 cfg.frameSize)
      flags := sC6.flags
      mem := writeMem64Le (writeMem64Le sC6.mem
               (updateReg (updateReg sC6.regs .rbp (sC6.regs .rsp)) .rsp (sC6.regs .rsp - BitVec.ofNat 64 cfg.frameSize) .rbp - BitVec.ofNat 64 cfg.outSlot)
               (updateReg (updateReg sC6.regs .rbp (sC6.regs .rsp)) .rsp (sC6.regs .rsp - BitVec.ofNat 64 cfg.frameSize) .rdi))
               (updateReg (updateReg sC6.regs .rbp (sC6.regs .rsp)) .rsp (sC6.regs .rsp - BitVec.ofNat 64 cfg.frameSize) .rbp - BitVec.ofNat 64 cfg.inSlot)
               (updateReg (updateReg sC6.regs .rbp (sC6.regs .rsp)) .rsp (sC6.regs .rsp - BitVec.ofNat 64 cfg.frameSize) .rsi)
      pc := sC6.pc + l7 + l8 + l9 + l10
      halted := sC6.halted, retPc := sC6.retPc
      stackDepth := sC6.stackDepth + cfg.frameSize
      peakStack := max sC6.peakStack (sC6.stackDepth + cfg.frameSize)
      callCount := sC6.callCount }
  have hBody : BodySim lay cfg input sC10' sR10 initBodyAbs := by
    have hOutBC : 8 ≤ cfg.outSlot ∧ cfg.outSlot ≤ cfg.frameSize ∧ cfg.outSlot % 8 = 0 := hOutB
    have hInBC  : 8 ≤ cfg.inSlot  ∧ cfg.inSlot  ≤ cfg.frameSize ∧ cfg.inSlot  % 8 = 0 := hInB
    have hNeC   : cfg.outSlot ≠ cfg.inSlot := hNe
    have hInStkC : lay.inPtr.toNat + input.length ≤ lay.rsp0.toNat - (48 + cfg.frameSize) ∨
                   lay.rsp0.toNat + 8 ≤ lay.inPtr.toNat := hInStk
    have hOutStkC : lay.outPtr.toNat + 32 ≤ lay.rsp0.toNat - (48 + cfg.frameSize) ∨
                    lay.rsp0.toNat + 8 ≤ lay.outPtr.toNat := hOutStk
    have hSlotSep : cfg.outSlot + 8 ≤ cfg.inSlot ∨ cfg.inSlot + 8 ≤ cfg.outSlot := by omega
    refine
      { pc_eq := by dsimp only [sC10', sR10, sR9, sR8, sR7]; rw [hInv6.pc_eq]
        liveC := hInv6.liveC, liveR := hInv6.liveR
        depthC := by dsimp only [sC10']; rw [hInv6.depthC]
        depthR := by dsimp only [sR10, sR9, sR8, sR7]; rw [hInv6.depthR]
        peakC := by dsimp only [sC10']; rw [hInv6.peakC, hInv6.depthC]; omega
        peakR := by dsimp only [sR10, sR9, sR8, sR7]; rw [hInv6.peakR, hInv6.depthR]; omega
        rbpC := hRbpEqC, rbpR := hRbpEqR
        rspC := by dsimp only [sC10']; rw [updateReg_eq, hInv6.rspC, hRspC8]
        rspR := by dsimp only [sR10, sR9, sR8, sR7]; rw [updateReg_eq, updateReg_ne _ _ (by decide : Gpr.rsp ≠ .rbp), hInv6.rspR, hRspR8]
        reg_eq := fun r hr => by
          have h12 : r = .rcx ∨ r = .rdx := by
            cases r <;> first | exact Or.inl rfl | exact Or.inr rfl | (simp [AbsState.hasReg, initBodyAbs, gprIdx, isScalarBodyReg] at hr)
          rcases h12 with rfl | rfl
          · dsimp only [sC10', sR10, sR9, sR8, sR7]
            rw [updateReg_ne _ _ (by decide : Gpr.rcx ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rcx ≠ .rbp),
                updateReg_ne _ _ (by decide : Gpr.rcx ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rcx ≠ .rbp)]
            exact hInv6.rcx_eq
          · dsimp only [sC10', sR10, sR9, sR8, sR7]
            rw [updateReg_ne _ _ (by decide : Gpr.rdx ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rdx ≠ .rbp),
                updateReg_ne _ _ (by decide : Gpr.rdx ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rdx ≠ .rbp)]
            exact hInv6.rdx_eq
        reg_small := fun r hr => by cases r <;> simp [AbsState.isSmall, initBodyAbs, gprIdx, isScalarBodyReg] at hr
        slot_sm := fun d _ hs => by simp [AbsState.isSlotSmall, initBodyAbs] at hs
        flags_eq := fun hf => by cases hf
        raxLo_eq := fun hr => by cases hr
        rdi_out := fun h => by cases h
        rdi_in := fun h => by cases h
        saved_rbx := (hSavedDisj 1 (by decide) (by decide)).trans (hInv6.saved 1 (by decide) (by decide))
        saved_r12 := (hSavedDisj 2 (by decide) (by decide)).trans (hInv6.saved 2 (by decide) (by decide))
        saved_r13 := (hSavedDisj 3 (by decide) (by decide)).trans (hInv6.saved 3 (by decide) (by decide))
        saved_r14 := (hSavedDisj 4 (by decide) (by decide)).trans (hInv6.saved 4 (by decide) (by decide))
        saved_r15 := (hSavedDisj 5 (by decide) (by decide)).trans (hInv6.saved 5 (by decide) (by decide))
        saved_rbp := (hSavedDisj 6 (by decide) (by decide)).trans (hInv6.saved 6 (by decide) (by decide))
        saved_ret := by
          dsimp only [sR10, sR9]; rw [hRbpEqR]
          rw [readMem64Le_writeMem64Le_disj_nat _ _ _ _ (by omega) (by rw [hInRNat]; omega) (by rw [hInRNat]; omega),
              readMem64Le_writeMem64Le_disj_nat _ _ _ _ (by omega) (by rw [hOutRNat]; omega) (by rw [hOutRNat]; omega)]
          exact hInv6.saved_ret
        slot_outC := by
          dsimp only [sC10']; rw [hRbpEqC, hRdiEqC]
          rw [readMem64Le_writeMem64Le_disj_nat _ _ _ _ (by rw [hOutCNat]; omega) (by rw [hInCNat]; omega) (by rw [hOutCNat, hInCNat]; omega),
              readMem64Le_writeMem64Le_eq]
        slot_outR := by
          dsimp only [sR10, sR9]; rw [hRbpEqR, hRdiEqR]
          rw [readMem64Le_writeMem64Le_disj_nat _ _ _ _ (by rw [hOutRNat]; omega) (by rw [hInRNat]; omega) (by rw [hOutRNat, hInRNat]; omega),
              readMem64Le_writeMem64Le_eq]
        slot_inC := by
          dsimp only [sC10']; rw [hRbpEqC, hRsiEqC]; exact readMem64Le_writeMem64Le_eq _ _ _
        slot_inR := by
          dsimp only [sR10, sR9]; rw [hRbpEqR, hRsiEqR]; exact readMem64Le_writeMem64Le_eq _ _ _
        slots_eq := fun d hd => by
          have ⟨hd1, hd2, hdMod, hdNeOut, hdNeIn⟩ : 8 ≤ d ∧ d ≤ cfg.frameSize ∧ d % 8 = 0 ∧ d ≠ cfg.outSlot ∧ d ≠ cfg.inSlot := by
            unfold validScalarSlot at hd; simpa using hd
          have hDC : (0x80008#64 - 48#64 - BitVec.ofNat 64 d).toNat = 0x80008 - 48 - d := by
            rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]; omega),
                bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]
          have hDR : (lay.rsp0 - 48#64 - BitVec.ofNat 64 d).toNat = lay.rsp0.toNat - 48 - d := by
            rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by omega)]; omega), bv64_sub_nat_toNat (by omega)]
          dsimp only [sC10', sR10, sR9]; rw [hRbpEqC, hRbpEqR]
          rw [readMem64Le_writeMem64Le_disj_nat _ _ _ _ (by rw [hDC]; omega) (by rw [hInCNat]; omega) (by rw [hDC, hInCNat]; omega),
              readMem64Le_writeMem64Le_disj_nat _ _ _ _ (by rw [hDC]; omega) (by rw [hOutCNat]; omega) (by rw [hDC, hOutCNat]; omega),
              readMem64Le_writeMem64Le_disj_nat _ _ _ _ (by rw [hDR]; omega) (by rw [hInRNat]; omega) (by rw [hDR, hInRNat]; omega),
              readMem64Le_writeMem64Le_disj_nat _ _ _ _ (by rw [hDR]; omega) (by rw [hOutRNat]; omega) (by rw [hDR, hOutRNat]; omega)]
          exact hInv6.frame_eq d hd1 hd2 hdMod
        input_eq := fun i hi => by
          dsimp only [sC10', sR10, sR9]; rw [hRbpEqC, hRbpEqR]
          constructor
          · rw [writeMem64Le_outside_nat _ _ _ _ (by rw [hInCNat]; omega)
                  (by rw [bv64_add_nat_toNat (by rw [h20000]; omega), h20000, hInCNat]; omega),
                writeMem64Le_outside_nat _ _ _ _ (by rw [hOutCNat]; omega)
                  (by rw [bv64_add_nat_toNat (by rw [h20000]; omega), h20000, hOutCNat]; omega)]
            exact (hInv6.input_eq i hi).1
          · rw [writeMem64Le_outside_nat _ _ _ _ (by rw [hInRNat]; omega)
                  (by rw [bv64_add_nat_toNat (by omega), hInRNat]; omega),
                writeMem64Le_outside_nat _ _ _ _ (by rw [hOutRNat]; omega)
                  (by rw [bv64_add_nat_toNat (by omega), hOutRNat]; omega)]
            exact (hInv6.input_eq i hi).2
        out_clean := fun b hb => by
          dsimp only [sC10', sR10, sR9]; rw [hRbpEqC, hRbpEqR]
          constructor
          · rw [writeMem64Le_outside_nat _ _ _ _ (by rw [hInCNat]; omega)
                  (by rw [bv64_add_nat_toNat (by rw [h10000]; omega), h10000, hInCNat]; omega),
                writeMem64Le_outside_nat _ _ _ _ (by rw [hOutCNat]; omega)
                  (by rw [bv64_add_nat_toNat (by rw [h10000]; omega), h10000, hOutCNat]; omega)]
            exact (hInv6.out_clean b hb).1
          · rw [writeMem64Le_outside_nat _ _ _ _ (by rw [hInRNat]; omega)
                  (by rw [bv64_add_nat_toNat (by omega), hInRNat]; omega),
                writeMem64Le_outside_nat _ _ _ _ (by rw [hOutRNat]; omega)
                  (by rw [bv64_add_nat_toNat (by omega), hOutRNat]; omega)]
            exact (hInv6.out_clean b hb).2
        frame := by
          dsimp only [sR10, sR9]; rw [hRbpEqR]
          have h48f : (lay.rsp0 - BitVec.ofNat 64 (48 + cfg.frameSize)).toNat = lay.rsp0.toNat - (48 + cfg.frameSize) :=
            bv64_sub_nat_toNat (by omega)
          have hLen56 : (BitVec.ofNat 64 (48 + cfg.frameSize + 8)).toNat = 48 + cfg.frameSize + 8 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hFr9 : memFramePreserved lay.mem0 (writeMem64Le sR6.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 cfg.outSlot) (sR8.regs .rdi))
              (writableRangesOf lay (48 + cfg.frameSize)) := by
            apply memFramePreserved_writeMem64Le_in_range hInv6.frame
              (r := stackRangeOf lay (48 + cfg.frameSize)) (by simp only [writableRangesOf, List.mem_cons]; exact Or.inr (Or.inl rfl))
            · simp only [stackRangeOf]; rw [h48f, hLen56]; omega
            · simp only [stackRangeOf]; rw [h48f, hOutRNat]; omega
            · simp only [stackRangeOf]; rw [h48f, hLen56, hOutRNat]; omega
          apply memFramePreserved_writeMem64Le_in_range hFr9
            (r := stackRangeOf lay (48 + cfg.frameSize)) (by simp only [writableRangesOf, List.mem_cons]; exact Or.inr (Or.inl trivial))
          · simp only [stackRangeOf]; rw [h48f, hLen56]; omega
          · simp only [stackRangeOf]; rw [h48f, hInRNat]; omega
          · simp only [stackRangeOf]; rw [h48f, hLen56, hInRNat]; omega }
  exact ⟨n10, _, sR10, by omega, hPcEnd, hEx10, hSteps10, hBody⟩

/-- Helper: one 3-instruction output word store (`loadSpill rdi outSlot; loadSpill rax slot; storeRdi disp`). -/
private theorem outWord_step {p lay op input sC sR slot disp n sCFin}
    (hPre : ValidRelocatablePre lay input.length (48 + (parserRelocCfg p).frameSize) input)
    (hFrameLe : (parserRelocCfg p).frameSize ≤ 256)
    (hSlotV : validScalarSlot (parserRelocCfg p) slot = true)
    (hOutB : 8 ≤ (parserRelocCfg p).outSlot ∧ (parserRelocCfg p).outSlot ≤ (parserRelocCfg p).frameSize ∧ (parserRelocCfg p).outSlot % 8 = 0)
    (hDisp : disp = 0#64 ∨ disp = 8#64 ∨ disp = 16#64 ∨ disp = 24#64)
    (hPcEq : sC.pc = sR.pc) (hLiveC : sC.halted = false) (hLiveR : sR.halted = false)
    (hRbpC : sC.regs .rbp = 0x80008#64 - 48#64) (hRbpR : sR.regs .rbp = lay.rsp0 - 48#64)
    (hOutC : readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 (parserRelocCfg p).outSlot) = 0x10000#64)
    (hOutR : readMem64Le sR.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 (parserRelocCfg p).outSlot) = lay.outPtr)
    (hValEq : readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 slot) =
              readMem64Le sR.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 slot))
    {pc1 len3}
    (hSeq : checkLinkedSeqLen (p.code.drop sC.pc) sC.pc
      [loadSpillInst .rdi (parserRelocCfg p).outSlot, loadSpillInst .rax slot] = some pc1)
    (hExtNone : decodeLinkedPrefix (p.code.drop pc1) = none)
    (hExtStore : decodeExtPrefix (p.code.drop pc1) = some (.storeRdi disp len3))
    (hEx : Exec p (entry op input).readable n sC sCFin) :
    ∃ n' sC' sR',
      n = 3 + n' ∧
      sC'.pc = pc1 + len3 ∧ sR'.pc = pc1 + len3 ∧
      sC'.halted = false ∧ sR'.halted = false ∧
      sC'.stackDepth = sC.stackDepth ∧ sR'.stackDepth = sR.stackDepth ∧
      sC'.peakStack = sC.peakStack ∧ sR'.peakStack = sR.peakStack ∧
      sC'.regs .rbp = sC.regs .rbp ∧ sR'.regs .rbp = sR.regs .rbp ∧
      sC'.regs .rsp = sC.regs .rsp ∧ sR'.regs .rsp = sR.regs .rsp ∧
      sC'.mem = writeMem64Le sC.mem (0x10000#64 + disp) (readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 slot)) ∧
      sR'.mem = writeMem64Le sR.mem (lay.outPtr + disp) (readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 slot)) ∧
      Exec p (entry op input).readable n' sC' sCFin ∧
      ExecRelocSteps p (relocReadable lay input.length) (relocWritable lay) 3 sR sR' := by
  let cfg := parserRelocCfg p
  have hOutNW := hPre.outNoWrap
  have hFrame208 : (parserRelocCfg p).frameSize ≤ 208 := by cases p <;> decide
  have hOutLt256 : (parserRelocCfg p).outSlot < 256 := by have := hOutB.2.1; omega
  have ⟨hsLo, hsHi, _, _, _⟩ : 8 ≤ slot ∧ slot ≤ (parserRelocCfg p).frameSize ∧ slot % 8 = 0 ∧ slot ≠ (parserRelocCfg p).outSlot ∧ slot ≠ (parserRelocCfg p).inSlot := by
    unfold validScalarSlot at hSlotV; simpa using hSlotV
  have hSlotLt256 : slot < 256 := by omega
  obtain ⟨l1, hd1, hSeq⟩ := checkLinkedSeqLen_cons hSeq
  obtain ⟨l2, hd2, hEnd⟩ := checkLinkedSeqLen_cons hSeq
  simp only [checkLinkedSeqLen, Option.some.injEq] at hEnd
  simp only [List.drop_drop] at hd2
  -- Step 1: `loadSpill rdi outSlot`
  obtain ⟨n1, sC1, rfl, hsC1, hEx1⟩ := exec_cons_inv hLiveC hEx
  rw [step_of_decodeLinked hd1, stepRANonCall_loadSpillInst _ _ _ _ (by decide) hOutLt256] at hsC1
  simp only [Option.some.injEq] at hsC1; subst hsC1
  have hsR1 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR =
      some { sR with regs := updateReg sR.regs .rdi (readMem64Le sR.mem (sR.regs .rbp - BitVec.ofNat 64 (parserRelocCfg p).outSlot)), pc := sR.pc + l1 } := by
    rw [stepReloc_of_decodeLinked (by rw [← hPcEq]; exact hd1), stepRANonCall_loadSpillInst _ _ _ _ (by decide) hOutLt256]
  let sR1 := { sR with regs := updateReg sR.regs .rdi (readMem64Le sR.mem (sR.regs .rbp - BitVec.ofNat 64 (parserRelocCfg p).outSlot)), pc := sR.pc + l1 }
  -- Step 2: `loadSpill rax slot`
  obtain ⟨n2, sC2, rfl, hsC2, hEx2⟩ := exec_cons_inv (by exact hLiveC) hEx1
  rw [step_of_decodeLinked hd2, stepRANonCall_loadSpillInst _ _ _ _ (by decide) hSlotLt256] at hsC2
  simp only [Option.some.injEq] at hsC2; subst hsC2
  have hsR2 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR1 =
      some { sR1 with regs := updateReg sR1.regs .rax (readMem64Le sR1.mem (sR1.regs .rbp - BitVec.ofNat 64 slot)), pc := sR1.pc + l2 } := by
    rw [stepReloc_of_decodeLinked (by dsimp only [sR1]; rw [← hPcEq]; exact hd2), stepRANonCall_loadSpillInst _ _ _ _ (by decide) hSlotLt256]
  let sR2 := { sR1 with regs := updateReg sR1.regs .rax (readMem64Le sR1.mem (sR1.regs .rbp - BitVec.ofNat 64 slot)), pc := sR1.pc + l2 }
  -- Step 3: `storeRdi disp`
  have hDispNat : disp.toNat ≤ 24 := by rcases hDisp with rfl | rfl | rfl | rfl <;> decide
  have hInWrC : inAnyRangeSpanB (0x10000#64 + disp) 8 writable = true := by
    rcases hDisp with rfl | rfl | rfl | rfl <;> decide
  have hInWrR : inAnyRangeSpanB (lay.outPtr + disp) 8 (relocWritable lay) = true := by
    unfold relocWritable inAnyRangeSpanB outRangeOf
    have h1 : inRangeSpanB (lay.outPtr + disp) 8 (lay.outPtr, 32#64) = true := by
      apply inRangeSpanB_of_nat (by decide) (by decide) (by decide) (by omega)
      · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
    change inRangeSpanB _ _ _ || false = true
    rw [h1]; rfl
  have hRdi2C : updateReg (updateReg sC.regs .rdi (readMem64Le sC.mem (sC.regs .rbp - BitVec.ofNat 64 cfg.outSlot))) .rax
      (readMem64Le sC.mem (updateReg sC.regs .rdi (readMem64Le sC.mem (sC.regs .rbp - BitVec.ofNat 64 cfg.outSlot)) .rbp - BitVec.ofNat 64 slot)) .rdi = 0x10000#64 := by
    rw [updateReg_ne _ _ (by decide : Gpr.rdi ≠ .rax), updateReg_eq, hRbpC, hOutC]
  have hRdi2R : sR2.regs .rdi = lay.outPtr := by
    dsimp only [sR2, sR1]; rw [updateReg_ne _ _ (by decide : Gpr.rdi ≠ .rax), updateReg_eq, hRbpR, hOutR]
  have hRax2C : updateReg (updateReg sC.regs .rdi (readMem64Le sC.mem (sC.regs .rbp - BitVec.ofNat 64 cfg.outSlot))) .rax
      (readMem64Le sC.mem (updateReg sC.regs .rdi (readMem64Le sC.mem (sC.regs .rbp - BitVec.ofNat 64 cfg.outSlot)) .rbp - BitVec.ofNat 64 slot)) .rax =
      readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 slot) := by
    rw [updateReg_eq, updateReg_ne _ _ (by decide : Gpr.rbp ≠ .rdi), hRbpC]
  have hRax2R : sR2.regs .rax = readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 slot) := by
    dsimp only [sR2, sR1]; rw [updateReg_eq, updateReg_ne _ _ (by decide : Gpr.rbp ≠ .rdi), hRbpR, ← hValEq]
  obtain ⟨n3, sC3, rfl, hsC3, hEx3⟩ := exec_cons_inv (by exact hLiveC) hEx2
  rw [step_of_decodeExt (by dsimp only; rw [hEnd]; exact hExtNone) (by dsimp only; rw [hEnd]; exact hExtStore)] at hsC3
  unfold stepExtReloc at hsC3; dsimp only at hsC3
  rw [hRdi2C, hInWrC, hRax2C] at hsC3; simp only [↓reduceIte, Option.some.injEq] at hsC3; subst hsC3
  have hsR3 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR2 =
      some { sR2 with mem := writeMem64Le sR.mem (lay.outPtr + disp) (readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 slot)), pc := pc1 + len3 } := by
    rw [stepReloc_of_decodeExt (by dsimp only [sR2, sR1]; rw [← hPcEq, hEnd]; exact hExtNone)
                               (by dsimp only [sR2, sR1]; rw [← hPcEq, hEnd]; exact hExtStore)]
    unfold stepExtReloc; dsimp only [sR2, sR1]
    rw [show sR.pc + l1 + l2 = pc1 by rw [← hPcEq]; exact hEnd]
    change (if inAnyRangeSpanB (sR2.regs .rdi + disp) 8 (relocWritable lay) = true then
      some { sR2 with mem := writeMem64Le sR2.mem (sR2.regs .rdi + disp) (sR2.regs .rax), pc := pc1 + len3 } else none) = _
    rw [hRdi2R, hInWrR, hRax2R]; rfl
  let sC3' : RALinkedState :=
    { regs := updateReg (updateReg sC.regs .rdi (readMem64Le sC.mem (sC.regs .rbp - BitVec.ofNat 64 (parserRelocCfg p).outSlot))) .rax
                (readMem64Le sC.mem (updateReg sC.regs .rdi (readMem64Le sC.mem (sC.regs .rbp - BitVec.ofNat 64 (parserRelocCfg p).outSlot)) .rbp - BitVec.ofNat 64 slot))
      flags := sC.flags
      mem := writeMem64Le sC.mem (0x10000#64 + disp) (readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 slot))
      pc := sC.pc + l1 + l2 + len3
      halted := sC.halted, retPc := sC.retPc, stackDepth := sC.stackDepth, peakStack := sC.peakStack, callCount := sC.callCount }
  let sR3' : RALinkedState :=
    { sR2 with mem := writeMem64Le sR.mem (lay.outPtr + disp) (readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 slot)), pc := pc1 + len3 }
  refine ⟨n3, sC3', sR3', by omega, by dsimp only [sC3']; rw [hEnd], rfl, hLiveC, hLiveR, rfl, rfl, rfl, rfl,
    by dsimp only [sC3']; rw [updateReg_ne _ _ (by decide : Gpr.rbp ≠ .rax), updateReg_ne _ _ (by decide : Gpr.rbp ≠ .rdi)],
    by dsimp only [sR3', sR2, sR1]; rw [updateReg_ne _ _ (by decide : Gpr.rbp ≠ .rax), updateReg_ne _ _ (by decide : Gpr.rbp ≠ .rdi)],
    by dsimp only [sC3']; rw [updateReg_ne _ _ (by decide : Gpr.rsp ≠ .rax), updateReg_ne _ _ (by decide : Gpr.rsp ≠ .rdi)],
    by dsimp only [sR3', sR2, sR1]; rw [updateReg_ne _ _ (by decide : Gpr.rsp ≠ .rax), updateReg_ne _ _ (by decide : Gpr.rsp ≠ .rdi)],
    rfl, rfl, hEx3, .cons hLiveR hsR1 (.cons hLiveR hsR2 (.cons hLiveR hsR3 .nil))⟩

/-- The 13-instruction straight-line output-store block simulation (`outBlockStart` → `epiStart`). -/
private theorem outBlock_sim {p lay op input sC sR abs n sCFin}
    (hPre : ValidRelocatablePre lay input.length (48 + (parserRelocCfg p).frameSize) input)
    (hChkOut : checkOutBlock p.code (parserRelocCfg p) = true)
    (hRetV : validScalarSlot (parserRelocCfg p) (parserRelocCfg p).retSlot = true)
    (hW1V  : validScalarSlot (parserRelocCfg p) (parserRelocCfg p).w1Slot = true)
    (hW2V  : validScalarSlot (parserRelocCfg p) (parserRelocCfg p).w2Slot = true)
    (hW3V  : validScalarSlot (parserRelocCfg p) (parserRelocCfg p).w3Slot = true)
    (hOutB : 8 ≤ (parserRelocCfg p).outSlot ∧ (parserRelocCfg p).outSlot ≤ (parserRelocCfg p).frameSize ∧ (parserRelocCfg p).outSlot % 8 = 0)
    (hPc : sC.pc = (parserRelocCfg p).outBlockStart)
    (hSim : BodySim lay (parserRelocCfg p) input sC sR abs)
    (hEx : Exec p (entry op input).readable n sC sCFin) :
    ∃ n' sC' sR',
      n = 13 + n' ∧
      Exec p (entry op input).readable n' sC' sCFin ∧
      ExecRelocSteps p (relocReadable lay input.length) (relocWritable lay) 13 sR sR' ∧
      EpiSim lay (parserRelocCfg p) sC' sR' true := by
  let cfg := parserRelocCfg p
  have hFrameLe : cfg.frameSize ≤ 208 := by cases p <;> decide
  have hRspGe : 48 + cfg.frameSize ≤ lay.rsp0.toNat := hPre.rspMin
  have hRspMax := hPre.rspMax
  have hOutNW := hPre.outNoWrap
  have hOutStk := hPre.outStackDisj
  -- Unpack `checkOutBlock`
  unfold checkOutBlock at hChkOut
  change (match checkLinkedSeqLen (p.code.drop (parserRelocCfg p).outBlockStart) (parserRelocCfg p).outBlockStart
      [loadSpillInst .rdi (parserRelocCfg p).outSlot, loadSpillInst .rax (parserRelocCfg p).retSlot] with
    | none => false
    | some pc1 => _) = true at hChkOut
  cases hS1 : checkLinkedSeqLen (p.code.drop (parserRelocCfg p).outBlockStart) (parserRelocCfg p).outBlockStart
      [loadSpillInst .rdi (parserRelocCfg p).outSlot, loadSpillInst .rax (parserRelocCfg p).retSlot] with
  | none => rw [hS1] at hChkOut; cases hChkOut
  | some pc1 =>
      rw [hS1] at hChkOut; dsimp only at hChkOut
      cases hD1 : decodeLinkedPrefix (p.code.drop pc1) with
      | some _ => rw [hD1] at hChkOut; cases hChkOut
      | none =>
          rw [hD1] at hChkOut
          cases hE1 : decodeExtPrefix (p.code.drop pc1) with
          | none => rw [hE1] at hChkOut; cases hChkOut
          | some ei1 =>
              rw [hE1] at hChkOut; cases ei1 with
              | storeRdi disp1 len1 =>
                  by_cases hd0 : disp1 = 0#64
                  · subst hd0; simp only at hChkOut
                    cases hS2 : checkLinkedSeqLen (p.code.drop (pc1 + len1)) (pc1 + len1)
                        [loadSpillInst .rdi cfg.outSlot, loadSpillInst .rax cfg.w1Slot] with
                    | none => rw [hS2] at hChkOut; cases hChkOut
                    | some pc3 =>
                        rw [hS2] at hChkOut; dsimp only at hChkOut
                        cases hD2 : decodeLinkedPrefix (p.code.drop pc3) with
                        | some _ => rw [hD2] at hChkOut; cases hChkOut
                        | none =>
                            rw [hD2] at hChkOut
                            cases hE2 : decodeExtPrefix (p.code.drop pc3) with
                            | none => rw [hE2] at hChkOut; cases hChkOut
                            | some ei2 =>
                                rw [hE2] at hChkOut; cases ei2 with
                                | storeRdi disp2 len2 =>
                                    by_cases hd8 : disp2 = 8#64
                                    · subst hd8; simp only at hChkOut
                                      cases hS3 : checkLinkedSeqLen (p.code.drop (pc3 + len2)) (pc3 + len2)
                                          [loadSpillInst .rdi cfg.outSlot, loadSpillInst .rax cfg.w2Slot] with
                                      | none => rw [hS3] at hChkOut; cases hChkOut
                                      | some pc5 =>
                                          rw [hS3] at hChkOut; dsimp only at hChkOut
                                          cases hD3 : decodeLinkedPrefix (p.code.drop pc5) with
                                          | some _ => rw [hD3] at hChkOut; cases hChkOut
                                          | none =>
                                              rw [hD3] at hChkOut
                                              cases hE3 : decodeExtPrefix (p.code.drop pc5) with
                                              | none => rw [hE3] at hChkOut; cases hChkOut
                                              | some ei3 =>
                                                  rw [hE3] at hChkOut; cases ei3 with
                                                  | storeRdi disp3 len3 =>
                                                      by_cases hd16 : disp3 = 16#64
                                                      · subst hd16; simp only at hChkOut
                                                        cases hS4 : checkLinkedSeqLen (p.code.drop (pc5 + len3)) (pc5 + len3)
                                                            [loadSpillInst .rdi cfg.outSlot, loadSpillInst .rax cfg.w3Slot] with
                                                        | none => rw [hS4] at hChkOut; cases hChkOut
                                                        | some pc7 =>
                                                            rw [hS4] at hChkOut; dsimp only at hChkOut
                                                            cases hD4 : decodeLinkedPrefix (p.code.drop pc7) with
                                                            | some _ => rw [hD4] at hChkOut; cases hChkOut
                                                            | none =>
                                                                rw [hD4] at hChkOut
                                                                cases hE4 : decodeExtPrefix (p.code.drop pc7) with
                                                                | none => rw [hE4] at hChkOut; cases hChkOut
                                                                | some ei4 =>
                                                                    rw [hE4] at hChkOut; cases ei4 with
                                                                    | storeRdi disp4 len4 =>
                                                                        by_cases hd24 : disp4 = 24#64
                                                                        · subst hd24; simp only at hChkOut
                                                                          cases hJmp : decodeLinkedPrefix (p.code.drop (pc7 + len4)) with
                                                                          | none => rw [hJmp] at hChkOut; cases hChkOut
                                                                          | some jPair =>
                                                                              rcases jPair with ⟨jInst, len5⟩
                                                                              rw [hJmp] at hChkOut
                                                                              cases jInst with
                                                                              | base bInst =>
                                                                                  cases bInst with
                                                                                  | jmpRel32 rel32 =>
                                                                                      simp only [beq_iff_eq] at hChkOut
                                                                                      -- Helper: writing to `outPtr + disp` (`disp ∈ {0,8,16,24}`) preserves any stack slot & `frame`
                                                                                      have h80008 := bv64_80008_toNat
                                                                                      have h10000 := bv64_10000_toNat
                                                                                      have hOutStkC : lay.outPtr.toNat + 32 ≤ lay.rsp0.toNat - (48 + cfg.frameSize) ∨ lay.rsp0.toNat + 8 ≤ lay.outPtr.toNat := hOutStk
                                                                                      have hFrame256 : (parserRelocCfg p).frameSize ≤ 256 := by dsimp only [cfg] at hFrameLe; omega
                                                                                      have hOutLeFr : cfg.outSlot ≤ cfg.frameSize := hOutB.2.1
                                                                                      have hDisjStkC : ∀ (m : Mem) (off : Nat) (d v : BitVec 64),
                                                                                          off ≤ 48 + cfg.frameSize → d.toNat ≤ 24 →
                                                                                          readMem64Le (writeMem64Le m (0x10000#64 + d) v) (0x80008#64 - BitVec.ofNat 64 off) =
                                                                                          readMem64Le m (0x80008#64 - BitVec.ofNat 64 off) := fun m off d v hoff hd => by
                                                                                        apply readMem64Le_writeMem64Le_disj_nat
                                                                                        · rw [bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]; omega
                                                                                        · rw [BitVec.toNat_add, h10000, Nat.mod_eq_of_lt (by omega)]; omega
                                                                                        · rw [bv64_sub_nat_toNat (by rw [h80008]; omega), h80008, BitVec.toNat_add, h10000, Nat.mod_eq_of_lt (by omega)]; omega
                                                                                      have hDisjStkR : ∀ (m : Mem) (off : Nat) (d v : BitVec 64),
                                                                                          off ≤ 48 + cfg.frameSize → d.toNat ≤ 24 →
                                                                                          readMem64Le (writeMem64Le m (lay.outPtr + d) v) (lay.rsp0 - BitVec.ofNat 64 off) =
                                                                                          readMem64Le m (lay.rsp0 - BitVec.ofNat 64 off) := fun m off d v hoff hd => by
                                                                                        apply readMem64Le_writeMem64Le_disj_nat
                                                                                        · rw [bv64_sub_nat_toNat (by omega)]; omega
                                                                                        · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
                                                                                        · rw [bv64_sub_nat_toNat (by omega), BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
                                                                                      have hSub48C : ∀ k : Nat, k ≤ cfg.frameSize → 0x80008#64 - 48#64 - BitVec.ofNat 64 k = 0x80008#64 - BitVec.ofNat 64 (48 + k) := by
                                                                                        intro k hk; apply BitVec.eq_of_toNat_eq
                                                                                        rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]; omega),
                                                                                            bv64_sub_nat_toNat (by rw [h80008]; omega),
                                                                                            bv64_sub_nat_toNat (by rw [h80008]; omega), h80008]; omega
                                                                                      have hSub48R : ∀ k : Nat, k ≤ cfg.frameSize → lay.rsp0 - 48#64 - BitVec.ofNat 64 k = lay.rsp0 - BitVec.ofNat 64 (48 + k) := by
                                                                                        intro k hk; apply BitVec.eq_of_toNat_eq
                                                                                        rw [bv64_sub_nat_toNat (by rw [bv64_sub_nat_toNat (by omega)]; omega), bv64_sub_nat_toNat (by omega), bv64_sub_nat_toNat (by omega)]; omega
                                                                                      have hFrOut : ∀ {m d v}, memFramePreserved lay.mem0 m (writableRangesOf lay (48 + cfg.frameSize)) →
                                                                                          d.toNat ≤ 24 → memFramePreserved lay.mem0 (writeMem64Le m (lay.outPtr + d) v) (writableRangesOf lay (48 + cfg.frameSize)) := by
                                                                                        intro m d v hfr hd
                                                                                        apply memFramePreserved_writeMem64Le_in_range hfr (r := outRangeOf lay) (by simp [writableRangesOf])
                                                                                        · simp only [outRangeOf]; change lay.outPtr.toNat + 32 ≤ 2 ^ 64; omega
                                                                                        · simp only [outRangeOf]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
                                                                                        · simp only [outRangeOf]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; change lay.outPtr.toNat + d.toNat + 8 ≤ lay.outPtr.toNat + 32; omega
                                                                                      -- Unpack slot bounds
                                                                                      have hRetLe : cfg.retSlot ≤ cfg.frameSize := by unfold validScalarSlot at hRetV; simp only [decide_eq_true_eq] at hRetV; exact hRetV.2.1
                                                                                      have hW1Le  : cfg.w1Slot ≤ cfg.frameSize  := by unfold validScalarSlot at hW1V; simp only [decide_eq_true_eq] at hW1V; exact hW1V.2.1
                                                                                      have hW2Le  : cfg.w2Slot ≤ cfg.frameSize  := by unfold validScalarSlot at hW2V; simp only [decide_eq_true_eq] at hW2V; exact hW2V.2.1
                                                                                      have hW3Le  : cfg.w3Slot ≤ cfg.frameSize  := by unfold validScalarSlot at hW3V; simp only [decide_eq_true_eq] at hW3V; exact hW3V.2.1
                                                                                      let w0 := readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.retSlot)
                                                                                      let w1 := readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.w1Slot)
                                                                                      let w2 := readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.w2Slot)
                                                                                      let w3 := readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.w3Slot)
                                                                                      -- Word 0 (`disp = 0`, `retSlot`)
                                                                                      obtain ⟨n1, sC1, sR1, hn1, hpc1C, hpc1R, hl1C, hl1R, hdp1C, hdp1R, hpk1C, hpk1R,
                                                                                              hrbp1C, hrbp1R, hrsp1C, hrsp1R, hm1C, hm1R, hEx1, hSt1⟩ :=
                                                                                        outWord_step hPre hFrame256 hRetV hOutB (Or.inl rfl) hSim.pc_eq hSim.liveC hSim.liveR
                                                                                          hSim.rbpC hSim.rbpR hSim.slot_outC hSim.slot_outR (hSim.slots_eq cfg.retSlot hRetV)
                                                                                          (by rw [hPc]; exact hS1) hD1 hE1 hEx
                                                                                      -- Preserve stack invariants across word 0 write
                                                                                      have hOut1C : readMem64Le sC1.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.outSlot) = 0x10000#64 := by
                                                                                        rw [hm1C, hSub48C _ hOutLeFr, hDisjStkC _ _ _ _ (by omega) (by decide), ← hSub48C _ hOutLeFr]; exact hSim.slot_outC
                                                                                      have hOut1R : readMem64Le sR1.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 cfg.outSlot) = lay.outPtr := by
                                                                                        rw [hm1R, hSub48R _ hOutLeFr, hDisjStkR _ _ _ _ (by omega) (by decide), ← hSub48R _ hOutLeFr]; exact hSim.slot_outR
                                                                                      have hW1Eq1 : readMem64Le sC1.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.w1Slot) = w1 ∧
                                                                                          readMem64Le sR1.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 cfg.w1Slot) = w1 := by
                                                                                        constructor
                                                                                        · rw [hm1C, hSub48C _ hW1Le, hDisjStkC _ _ _ _ (by omega) (by decide), ← hSub48C _ hW1Le]
                                                                                        · rw [hm1R, hSub48R _ hW1Le, hDisjStkR _ _ _ _ (by omega) (by decide), ← hSub48R _ hW1Le, ← hSim.slots_eq cfg.w1Slot hW1V]
                                                                                      -- Word 1 (`disp = 8`, `w1Slot`)
                                                                                      obtain ⟨n2, sC2, sR2, hn2, hpc2C, hpc2R, hl2C, hl2R, hdp2C, hdp2R, hpk2C, hpk2R,
                                                                                              hrbp2C, hrbp2R, hrsp2C, hrsp2R, hm2C, hm2R, hEx2, hSt2⟩ :=
                                                                                        outWord_step hPre hFrame256 hW1V hOutB (Or.inr (Or.inl rfl)) (hpc1C.trans hpc1R.symm) hl1C hl1R
                                                                                          (hrbp1C.trans hSim.rbpC) (hrbp1R.trans hSim.rbpR) hOut1C hOut1R (hW1Eq1.1.trans hW1Eq1.2.symm)
                                                                                          (by rw [hpc1C]; exact hS2) hD2 hE2 hEx1
                                                                                      rw [hW1Eq1.1] at hm2C hm2R
                                                                                      have hOut2C : readMem64Le sC2.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.outSlot) = 0x10000#64 := by
                                                                                        rw [hm2C, hSub48C _ hOutLeFr, hDisjStkC _ _ _ _ (by omega) (by decide), ← hSub48C _ hOutLeFr]; exact hOut1C
                                                                                      have hOut2R : readMem64Le sR2.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 cfg.outSlot) = lay.outPtr := by
                                                                                        rw [hm2R, hSub48R _ hOutLeFr, hDisjStkR _ _ _ _ (by omega) (by decide), ← hSub48R _ hOutLeFr]; exact hOut1R
                                                                                      have hW2Eq2 : readMem64Le sC2.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.w2Slot) = w2 ∧
                                                                                          readMem64Le sR2.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 cfg.w2Slot) = w2 := by
                                                                                        constructor
                                                                                        · rw [hm2C, hSub48C _ hW2Le, hDisjStkC _ _ _ _ (by omega) (by decide), hm1C, hDisjStkC _ _ _ _ (by omega) (by decide), ← hSub48C _ hW2Le]
                                                                                        · rw [hm2R, hSub48R _ hW2Le, hDisjStkR _ _ _ _ (by omega) (by decide), hm1R, hDisjStkR _ _ _ _ (by omega) (by decide), ← hSub48R _ hW2Le, ← hSim.slots_eq cfg.w2Slot hW2V]
                                                                                      -- Word 2 (`disp = 16`, `w2Slot`)
                                                                                      obtain ⟨n3, sC3, sR3, hn3, hpc3C, hpc3R, hl3C, hl3R, hdp3C, hdp3R, hpk3C, hpk3R,
                                                                                              hrbp3C, hrbp3R, hrsp3C, hrsp3R, hm3C, hm3R, hEx3, hSt3⟩ :=
                                                                                        outWord_step hPre hFrame256 hW2V hOutB (Or.inr (Or.inr (Or.inl rfl))) (hpc2C.trans hpc2R.symm) hl2C hl2R
                                                                                          (hrbp2C.trans (hrbp1C.trans hSim.rbpC)) (hrbp2R.trans (hrbp1R.trans hSim.rbpR)) hOut2C hOut2R (hW2Eq2.1.trans hW2Eq2.2.symm)
                                                                                          (by rw [hpc2C]; exact hS3) hD3 hE3 hEx2
                                                                                      rw [hW2Eq2.1] at hm3C hm3R
                                                                                      have hOut3C : readMem64Le sC3.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.outSlot) = 0x10000#64 := by
                                                                                        rw [hm3C, hSub48C _ hOutLeFr, hDisjStkC _ _ _ _ (by omega) (by decide), ← hSub48C _ hOutLeFr]; exact hOut2C
                                                                                      have hOut3R : readMem64Le sR3.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 cfg.outSlot) = lay.outPtr := by
                                                                                        rw [hm3R, hSub48R _ hOutLeFr, hDisjStkR _ _ _ _ (by omega) (by decide), ← hSub48R _ hOutLeFr]; exact hOut2R
                                                                                      have hW3Eq3 : readMem64Le sC3.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.w3Slot) = w3 ∧
                                                                                          readMem64Le sR3.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 cfg.w3Slot) = w3 := by
                                                                                        constructor
                                                                                        · rw [hm3C, hSub48C _ hW3Le, hDisjStkC _ _ _ _ (by omega) (by decide), hm2C, hDisjStkC _ _ _ _ (by omega) (by decide), hm1C, hDisjStkC _ _ _ _ (by omega) (by decide), ← hSub48C _ hW3Le]
                                                                                        · rw [hm3R, hSub48R _ hW3Le, hDisjStkR _ _ _ _ (by omega) (by decide), hm2R, hDisjStkR _ _ _ _ (by omega) (by decide), hm1R, hDisjStkR _ _ _ _ (by omega) (by decide), ← hSub48R _ hW3Le, ← hSim.slots_eq cfg.w3Slot hW3V]
                                                                                      -- Word 3 (`disp = 24`, `w3Slot`)
                                                                                      obtain ⟨n4, sC4, sR4, hn4, hpc4C, hpc4R, hl4C, hl4R, hdp4C, hdp4R, hpk4C, hpk4R,
                                                                                              hrbp4C, hrbp4R, hrsp4C, hrsp4R, hm4C, hm4R, hEx4, hSt4⟩ :=
                                                                                        outWord_step hPre hFrame256 hW3V hOutB (Or.inr (Or.inr (Or.inr rfl))) (hpc3C.trans hpc3R.symm) hl3C hl3R
                                                                                          (hrbp3C.trans (hrbp2C.trans (hrbp1C.trans hSim.rbpC))) (hrbp3R.trans (hrbp2R.trans (hrbp1R.trans hSim.rbpR))) hOut3C hOut3R (hW3Eq3.1.trans hW3Eq3.2.symm)
                                                                                          (by rw [hpc3C]; exact hS4) hD4 hE4 hEx3
                                                                                      rw [hW3Eq3.1] at hm4C hm4R
                                                                                      -- Step 13: `jmpRel32` to `cfg.epiStart`
                                                                                      obtain ⟨n5, sC5, hn5, hsC5, hEx5⟩ := exec_cons_inv hl4C hEx4
                                                                                      rw [step_of_decodeLinked (by rw [hpc4C]; exact hJmp)] at hsC5
                                                                                      unfold stepRANonCall at hsC5; dsimp only at hsC5; rw [hpc4C, hChkOut] at hsC5
                                                                                      simp only [Option.some.injEq] at hsC5; subst hsC5
                                                                                      have hsR5 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR4 =
                                                                                          some { sR4 with pc := cfg.epiStart } := by
                                                                                        rw [stepReloc_of_decodeLinked (by rw [hpc4R]; exact hJmp)]
                                                                                        unfold stepRANonCall; dsimp only; rw [hpc4R, hChkOut]
                                                                                      -- Combine 13 steps (`3+3+3+3+1`)
                                                                                      have hAppend : ∀ {a b s1 s2 s3},
                                                                                          ExecRelocSteps p (relocReadable lay input.length) (relocWritable lay) a s1 s2 →
                                                                                          ExecRelocSteps p (relocReadable lay input.length) (relocWritable lay) b s2 s3 →
                                                                                          ExecRelocSteps p (relocReadable lay input.length) (relocWritable lay) (a + b) s1 s3 := by
                                                                                        intro a b s1 s2 s3 ha hb
                                                                                        induction ha with
                                                                                        | nil => simpa using hb
                                                                                        | cons hl hs _ ih => rw [Nat.add_right_comm]; exact .cons hl hs (ih hb)
                                                                                      have hSt13 : ExecRelocSteps p (relocReadable lay input.length) (relocWritable lay) 13 sR { sR4 with pc := cfg.epiStart } :=
                                                                                        hAppend (hAppend (hAppend (hAppend hSt1 hSt2) hSt3) hSt4) (.cons hl4R hsR5 .nil)
                                                                                      -- Show 4 written words match `[w0, w1, w2, w3]` in both `sC4.mem` and `sR4.mem`
                                                                                      have hOutWordDisj : ∀ (base : BitVec 64) (a b : Nat) (m : Mem) (v : BitVec 64),
                                                                                          base.toNat + 32 ≤ 2 ^ 64 → a ≤ 24 → b ≤ 24 → a % 8 = 0 → b % 8 = 0 → a ≠ b →
                                                                                          readMem64Le (writeMem64Le m (base + BitVec.ofNat 64 b) v) (base + BitVec.ofNat 64 a) =
                                                                                          readMem64Le m (base + BitVec.ofNat 64 a) := fun base a b m v hnw ha hb ham hbm hne => by
                                                                                        apply readMem64Le_writeMem64Le_disj_nat
                                                                                        · rw [bv64_add_nat_toNat (by omega)]; omega
                                                                                        · rw [bv64_add_nat_toNat (by omega)]; omega
                                                                                        · rw [bv64_add_nat_toNat (by omega), bv64_add_nat_toNat (by omega)]; omega
                                                                                      have hWordsC : words sC4.mem = [w0, w1, w2, w3] := by
                                                                                        unfold words
                                                                                        have h10000 := bv64_10000_toNat
                                                                                        have h0 : readMem64Le sC4.mem 0x10000#64 = w0 := by
                                                                                          have heq : (0x10000#64 : BitVec 64) = 0x10000#64 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
                                                                                          rw [heq, hm4C, hOutWordDisj _ 0 24 _ _ (by rw [h10000]; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
                                                                                              hm3C, hOutWordDisj _ 0 16 _ _ (by rw [h10000]; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
                                                                                              hm2C, hOutWordDisj _ 0 8 _ _ (by rw [h10000]; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
                                                                                              hm1C, readMem64Le_writeMem64Le_eq]
                                                                                        have h1 : readMem64Le sC4.mem 0x10008#64 = w1 := by
                                                                                          have heq : (0x10008#64 : BitVec 64) = 0x10000#64 + BitVec.ofNat 64 8 := by
                                                                                            apply BitVec.eq_of_toNat_eq
                                                                                            rw [bv64_toNat_of_lt 0x10008 20 (by omega) (by decide), bv64_add_nat_toNat (by rw [h10000]; omega), h10000]
                                                                                          rw [heq, hm4C, hOutWordDisj _ 8 24 _ _ (by rw [h10000]; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
                                                                                              hm3C, hOutWordDisj _ 8 16 _ _ (by rw [h10000]; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
                                                                                              hm2C, readMem64Le_writeMem64Le_eq]
                                                                                        have h2 : readMem64Le sC4.mem 0x10010#64 = w2 := by
                                                                                          have heq : (0x10010#64 : BitVec 64) = 0x10000#64 + BitVec.ofNat 64 16 := by
                                                                                            apply BitVec.eq_of_toNat_eq
                                                                                            rw [bv64_toNat_of_lt 0x10010 20 (by omega) (by decide), bv64_add_nat_toNat (by rw [h10000]; omega), h10000]
                                                                                          rw [heq, hm4C, hOutWordDisj _ 16 24 _ _ (by rw [h10000]; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
                                                                                              hm3C, readMem64Le_writeMem64Le_eq]
                                                                                        have h3 : readMem64Le sC4.mem 0x10018#64 = w3 := by
                                                                                          have heq : (0x10018#64 : BitVec 64) = 0x10000#64 + BitVec.ofNat 64 24 := by
                                                                                            apply BitVec.eq_of_toNat_eq
                                                                                            rw [bv64_toNat_of_lt 0x10018 20 (by omega) (by decide), bv64_add_nat_toNat (by rw [h10000]; omega), h10000]
                                                                                          rw [heq, hm4C, readMem64Le_writeMem64Le_eq]
                                                                                        rw [h0, h1, h2, h3]
                                                                                      have hWordsR : wordsAt sR4.mem lay.outPtr = [w0, w1, w2, w3] := by
                                                                                        unfold wordsAt
                                                                                        have h0 : readMem64Le sR4.mem (lay.outPtr + 0#64) = w0 := by
                                                                                          rw [hm4R, hOutWordDisj _ 0 24 _ _ hOutNW (by decide) (by decide) (by decide) (by decide) (by decide),
                                                                                              hm3R, hOutWordDisj _ 0 16 _ _ hOutNW (by decide) (by decide) (by decide) (by decide) (by decide),
                                                                                              hm2R, hOutWordDisj _ 0 8 _ _ hOutNW (by decide) (by decide) (by decide) (by decide) (by decide),
                                                                                              hm1R, readMem64Le_writeMem64Le_eq]
                                                                                        have h1 : readMem64Le sR4.mem (lay.outPtr + 8#64) = w1 := by
                                                                                          rw [hm4R, hOutWordDisj _ 8 24 _ _ hOutNW (by decide) (by decide) (by decide) (by decide) (by decide),
                                                                                              hm3R, hOutWordDisj _ 8 16 _ _ hOutNW (by decide) (by decide) (by decide) (by decide) (by decide),
                                                                                              hm2R, readMem64Le_writeMem64Le_eq]
                                                                                        have h2 : readMem64Le sR4.mem (lay.outPtr + 16#64) = w2 := by
                                                                                          rw [hm4R, hOutWordDisj _ 16 24 _ _ hOutNW (by decide) (by decide) (by decide) (by decide) (by decide),
                                                                                              hm3R, readMem64Le_writeMem64Le_eq]
                                                                                        have h3 : readMem64Le sR4.mem (lay.outPtr + 24#64) = w3 := by
                                                                                          rw [hm4R, readMem64Le_writeMem64Le_eq]
                                                                                        rw [h0, h1, h2, h3]
                                                                                      have hSaved4 : ∀ off : Nat, off ≤ 48 + cfg.frameSize →
                                                                                          readMem64Le sR4.mem (lay.rsp0 - BitVec.ofNat 64 off) =
                                                                                          readMem64Le sR.mem (lay.rsp0 - BitVec.ofNat 64 off) := fun off hoff => by
                                                                                        rw [hm4R, hDisjStkR _ _ _ _ hoff (by decide), hm3R, hDisjStkR _ _ _ _ hoff (by decide),
                                                                                            hm2R, hDisjStkR _ _ _ _ hoff (by decide), hm1R, hDisjStkR _ _ _ _ hoff (by decide)]
                                                                                      have hRet4C : readMem64Le sC4.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.retSlot) = w0 := by
                                                                                        rw [hm4C, hSub48C _ hRetLe, hDisjStkC _ _ _ _ (by omega) (by decide),
                                                                                            hm3C, hDisjStkC _ _ _ _ (by omega) (by decide),
                                                                                            hm2C, hDisjStkC _ _ _ _ (by omega) (by decide),
                                                                                            hm1C, hDisjStkC _ _ _ _ (by omega) (by decide), ← hSub48C _ hRetLe]
                                                                                      have hRet4R : readMem64Le sR4.mem (lay.rsp0 - 48#64 - BitVec.ofNat 64 cfg.retSlot) = w0 := by
                                                                                        rw [hSub48R _ hRetLe, hSaved4 _ (by omega), ← hSub48R _ hRetLe, ← hSim.slots_eq cfg.retSlot hRetV]
                                                                                      have hFrame4 : memFramePreserved lay.mem0 sR4.mem (writableRangesOf lay (48 + cfg.frameSize)) := by
                                                                                        rw [hm4R]; apply hFrOut _ (by decide)
                                                                                        rw [hm3R]; apply hFrOut _ (by decide)
                                                                                        rw [hm2R]; apply hFrOut _ (by decide)
                                                                                        rw [hm1R]; exact hFrOut hSim.frame (by decide)
                                                                                      refine ⟨n5, _, _, by omega, hEx5, hSt13, ?_⟩
                                                                                      refine
                                                                                        { pcC := rfl, pcR := rfl, liveC := hl4C, liveR := hl4R
                                                                                          depthC := hdp4C.trans (hdp3C.trans (hdp2C.trans (hdp1C.trans hSim.depthC)))
                                                                                          depthR := hdp4R.trans (hdp3R.trans (hdp2R.trans (hdp1R.trans hSim.depthR)))
                                                                                          peakC := hpk4C.trans (hpk3C.trans (hpk2C.trans (hpk1C.trans hSim.peakC)))
                                                                                          peakR := hpk4R.trans (hpk3R.trans (hpk2R.trans (hpk1R.trans hSim.peakR)))
                                                                                          rbpC := hrbp4C.trans (hrbp3C.trans (hrbp2C.trans (hrbp1C.trans hSim.rbpC)))
                                                                                          rbpR := hrbp4R.trans (hrbp3R.trans (hrbp2R.trans (hrbp1R.trans hSim.rbpR)))
                                                                                          rspC := hrsp4C.trans (hrsp3C.trans (hrsp2C.trans (hrsp1C.trans hSim.rspC)))
                                                                                          rspR := hrsp4R.trans (hrsp3R.trans (hrsp2R.trans (hrsp1R.trans hSim.rspR)))
                                                                                          saved_rbx := (hSaved4 8 (by omega)).trans hSim.saved_rbx
                                                                                          saved_r12 := (hSaved4 16 (by omega)).trans hSim.saved_r12
                                                                                          saved_r13 := (hSaved4 24 (by omega)).trans hSim.saved_r13
                                                                                          saved_r14 := (hSaved4 32 (by omega)).trans hSim.saved_r14
                                                                                          saved_r15 := (hSaved4 40 (by omega)).trans hSim.saved_r15
                                                                                          saved_rbp := (hSaved4 48 (by omega)).trans hSim.saved_rbp
                                                                                          saved_ret := by
                                                                                            have h0 : lay.rsp0 = lay.rsp0 - BitVec.ofNat 64 0 := by simp
                                                                                            rw [h0, hSaved4 0 (by omega), ← h0]; exact hSim.saved_ret
                                                                                          ret_eq := hRet4C.trans hRet4R.symm
                                                                                          out_rel := by
                                                                                            dsimp only; refine ⟨hWordsR.trans hWordsC.symm, ?_⟩
                                                                                            have hW0 : readMem64Le sC4.mem 0x10000#64 = w0 := by
                                                                                              have := congrArg List.head? hWordsC; simpa [words] using this
                                                                                            rw [hW0, hRet4C]
                                                                                          frame := hFrame4 }
                                                                                  | _ => cases hChkOut
                                                                              | _ => cases hChkOut
                                                                        · simp [hd24] at hChkOut
                                                                    | _ => cases hChkOut
                                                      · simp [hd16] at hChkOut
                                                  | _ => cases hChkOut
                                    · simp [hd8] at hChkOut
                                | _ => cases hChkOut
                  · simp [hd0] at hChkOut
              | _ => cases hChkOut

/-- The 9-instruction System V epilogue + `ret` simulation (`epiStart` → halted). -/
private theorem epilogue_sim {p lay op input sC sR wroteOut n sCFin}
    (hPre : ValidRelocatablePre lay input.length (48 + (parserRelocCfg p).frameSize) input)
    (hEpi : checkLinkedSeq (p.code.drop (parserRelocCfg p).epiStart) (epilogueInsts (parserRelocCfg p)) = true)
    (hRetV : validScalarSlot (parserRelocCfg p) (parserRelocCfg p).retSlot = true)
    (hSim : EpiSim lay (parserRelocCfg p) sC sR wroteOut)
    (hEx : Exec p (entry op input).readable n sC sCFin) :
    ∃ sRFin,
      ExecReloc p (relocReadable lay input.length) (relocWritable lay) n sR sRFin ∧
      sRFin.halted = true ∧
      sRFin.regs .rax = sCFin.regs .rax ∧
      sRFin.regs .rbx = lay.initRegs .rbx ∧
      sRFin.regs .rbp = lay.initRegs .rbp ∧
      sRFin.regs .r12 = lay.initRegs .r12 ∧
      sRFin.regs .r13 = lay.initRegs .r13 ∧
      sRFin.regs .r14 = lay.initRegs .r14 ∧
      sRFin.regs .r15 = lay.initRegs .r15 ∧
      sRFin.regs .rsp = lay.rsp0 + 8#64 ∧
      sRFin.retPc = lay.retAddr ∧
      sRFin.stackDepth = 0 ∧
      sRFin.peakStack = 48 + (parserRelocCfg p).frameSize ∧
      memFramePreserved lay.mem0 sRFin.mem (writableRangesOf lay (48 + (parserRelocCfg p).frameSize)) ∧
      (if wroteOut then
         wordsAt sRFin.mem lay.outPtr = words sCFin.mem ∧
         readMem64Le sCFin.mem 0x10000#64 = sCFin.regs .rax
       else
         ∀ b : Nat, b < 32 →
           sCFin.mem (0x10000#64 + BitVec.ofNat 64 b) = 0xaa ∧
           sRFin.mem (lay.outPtr + BitVec.ofNat 64 b) = lay.mem0 (lay.outPtr + BitVec.ofNat 64 b)) := by
  let cfg := parserRelocCfg p
  have hFrameLe : (parserRelocCfg p).frameSize ≤ 208 := by cases p <;> decide
  have hRetLe : (parserRelocCfg p).retSlot ≤ (parserRelocCfg p).frameSize := by
    unfold validScalarSlot at hRetV; simp only [Bool.and_eq_true, decide_eq_true_eq] at hRetV; omega
  have hRspGe := hPre.rspMin
  obtain ⟨l1, hd1, hE⟩ := checkLinkedSeq_cons hEpi
  obtain ⟨l2, hd2, hE⟩ := checkLinkedSeq_cons hE
  obtain ⟨l3, hd3, hE⟩ := checkLinkedSeq_cons hE
  obtain ⟨l4, hd4, hE⟩ := checkLinkedSeq_cons hE
  obtain ⟨l5, hd5, hE⟩ := checkLinkedSeq_cons hE
  obtain ⟨l6, hd6, hE⟩ := checkLinkedSeq_cons hE
  obtain ⟨l7, hd7, hE⟩ := checkLinkedSeq_cons hE
  obtain ⟨l8, hd8, hE⟩ := checkLinkedSeq_cons hE
  obtain ⟨l9, hd9, _⟩ := checkLinkedSeq_cons hE
  simp only [List.drop_drop] at hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9
  -- Step 1: `loadSpill rax retSlot`
  obtain ⟨n1, sC1, rfl, hsC1, hEx1⟩ := exec_cons_inv hSim.liveC hEx
  rw [step_of_decodeLinked (by rw [hSim.pcC]; exact hd1), stepRANonCall_loadSpillInst _ _ _ _ (by decide) (by omega)] at hsC1
  simp only [Option.some.injEq] at hsC1; subst hsC1
  have hsR1 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR =
      some { sR with regs := updateReg sR.regs .rax (readMem64Le sR.mem (sR.regs .rbp - BitVec.ofNat 64 (parserRelocCfg p).retSlot)), pc := sR.pc + l1 } := by
    rw [stepReloc_of_decodeLinked (by rw [hSim.pcR]; exact hd1), stepRANonCall_loadSpillInst _ _ _ _ (by decide) (by omega)]
  let sR1 := { sR with regs := updateReg sR.regs .rax (readMem64Le sR.mem (sR.regs .rbp - BitVec.ofNat 64 (parserRelocCfg p).retSlot)), pc := sR.pc + l1 }
  -- Step 2: `addRsp frameSize`
  obtain ⟨n2, sC2, rfl, hsC2, hEx2⟩ := exec_cons_inv (by exact hSim.liveC) hEx1
  rw [step_of_decodeLinked (by dsimp only; rw [hSim.pcC]; exact hd2),
      stepRANonCall_addRspInst _ _ _ (by omega) _ _ (by dsimp only; rw [hSim.depthC]; omega)] at hsC2
  simp only [Option.some.injEq] at hsC2; subst hsC2
  have hsR2 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR1 =
      some { sR1 with
        regs := updateReg sR1.regs .rsp (sR1.regs .rsp + BitVec.ofNat 64 (parserRelocCfg p).frameSize)
        stackDepth := sR1.stackDepth - (parserRelocCfg p).frameSize
        pc := sR1.pc + l2 } := by
    rw [stepReloc_of_decodeLinked (by dsimp only [sR1]; rw [hSim.pcR]; exact hd2),
        stepRANonCall_addRspInst _ _ _ (by omega) _ _ (by dsimp only [sR1]; rw [hSim.depthR]; omega)]
  let sR2 := { sR1 with
    regs := updateReg sR1.regs .rsp (sR1.regs .rsp + BitVec.ofNat 64 (parserRelocCfg p).frameSize)
    stackDepth := sR1.stackDepth - (parserRelocCfg p).frameSize
    pc := sR1.pc + l2 }
  have hAddBack : ∀ x : BitVec 64, (x - BitVec.ofNat 64 (48 + (parserRelocCfg p).frameSize)) + BitVec.ofNat 64 (parserRelocCfg p).frameSize = x - 48#64 := fun x => by
    have h1 : BitVec.ofNat 64 (48 + (parserRelocCfg p).frameSize) = 48#64 + BitVec.ofNat 64 (parserRelocCfg p).frameSize := by
      have h48 : (48#64 : BitVec 64).toNat = 48 := rfl
      have hFs : (BitVec.ofNat 64 (parserRelocCfg p).frameSize).toNat = (parserRelocCfg p).frameSize := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, h48, hFs, Nat.mod_eq_of_lt (by omega)]
    rw [h1, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have hPopAdd : ∀ (x a b : BitVec 64), (a - b = 8#64) → (x - a) + 8#64 = x - b := fun x a b h => by
    have ha : a = b + 8#64 := by rw [← h, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [ha, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have hRsp2R : sR2.regs .rsp = lay.rsp0 - 48#64 := by
    dsimp only [sR2, sR1]; rw [updateReg_eq, updateReg_ne _ _ (by decide : Gpr.rsp ≠ .rax), hSim.rspR, hAddBack]
  -- Steps 3..8: 6 pops (`rbp, r15, r14, r13, r12, rbx`)
  have hPopC : ∀ {m stC stFin r len},
      stC.halted = false → 8 ≤ stC.stackDepth →
      decodeLinkedPrefix (p.code.drop stC.pc) = some (.base (.popReg r), len) →
      Exec p (entry op input).readable m stC stFin →
      ∃ m' stC', m = m' + 1 ∧ stC'.pc = stC.pc + len ∧ stC'.halted = false ∧
        stC'.mem = stC.mem ∧ stC'.stackDepth = stC.stackDepth - 8 ∧
        stC'.regs .rax = (if r = .rax then readMem64Le stC.mem (stC.regs .rsp) else stC.regs .rax) ∧
        Exec p (entry op input).readable m' stC' stFin := by
    intro m stC stFin r len hl hdp hd hE
    obtain ⟨m', t, rfl, ht, hRest⟩ := exec_cons_inv hl hE
    rw [step_of_decodeLinked hd] at ht; unfold stepRANonCall at ht; dsimp only at ht
    simp only [hdp, ↓reduceIte, Option.some.injEq] at ht; subst ht
    refine ⟨m', { stC with regs := updateReg (updateReg stC.regs .rsp (stC.regs .rsp + 8#64)) r (readMem64Le stC.mem (stC.regs .rsp)), stackDepth := stC.stackDepth - 8, pc := stC.pc + len }, rfl, rfl, hl, rfl, rfl, ?_, hRest⟩
    by_cases hr : r = .rax
    · subst hr; simp [updateReg_eq]
    · simp [hr, updateReg_ne _ _ (Ne.symm hr), updateReg_ne _ _ (by decide : Gpr.rax ≠ .rsp)]
  -- Step 3: `pop rbp`
  obtain ⟨n3, sC3, rfl, hpc3C, hl3C, hm3C, hdp3C, hrax3C, hEx3⟩ :=
    hPopC (by exact hSim.liveC) (by dsimp only; rw [hSim.depthC]; omega) (by dsimp only; rw [hSim.pcC]; simpa [Nat.add_assoc] using hd3) hEx2
  have hsR3 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR2 =
      some { sR2 with
        regs := updateReg (updateReg sR2.regs .rsp (sR2.regs .rsp + 8#64)) .rbp (readMem64Le sR2.mem (sR2.regs .rsp))
        stackDepth := sR2.stackDepth - 8, pc := sR2.pc + l3 } := by
    rw [stepReloc_of_decodeLinked (by dsimp only [sR2, sR1]; rw [hSim.pcR]; simpa [Nat.add_assoc] using hd3)]
    unfold stepRANonCall; simp only [show 8 ≤ sR2.stackDepth by dsimp only [sR2, sR1]; rw [hSim.depthR]; omega, ↓reduceIte]
  let sR3 := { sR2 with
    regs := updateReg (updateReg sR2.regs .rsp (sR2.regs .rsp + 8#64)) .rbp (readMem64Le sR2.mem (sR2.regs .rsp))
    stackDepth := sR2.stackDepth - 8, pc := sR2.pc + l3 }
  -- Step 4: `pop r15`
  obtain ⟨n4, sC4, rfl, hpc4C, hl4C, hm4C, hdp4C, hrax4C, hEx4⟩ :=
    hPopC hl3C (by rw [hdp3C]; dsimp only; rw [hSim.depthC]; omega) (by rw [hpc3C]; dsimp only; rw [hSim.pcC]; simpa [Nat.add_assoc] using hd4) hEx3
  have hsR4 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR3 =
      some { sR3 with
        regs := updateReg (updateReg sR3.regs .rsp (sR3.regs .rsp + 8#64)) .r15 (readMem64Le sR3.mem (sR3.regs .rsp))
        stackDepth := sR3.stackDepth - 8, pc := sR3.pc + l4 } := by
    rw [stepReloc_of_decodeLinked (by dsimp only [sR3, sR2, sR1]; rw [hSim.pcR]; simpa [Nat.add_assoc] using hd4)]
    unfold stepRANonCall; simp only [show 8 ≤ sR3.stackDepth by dsimp only [sR3, sR2, sR1]; rw [hSim.depthR]; omega, ↓reduceIte]
  let sR4 := { sR3 with
    regs := updateReg (updateReg sR3.regs .rsp (sR3.regs .rsp + 8#64)) .r15 (readMem64Le sR3.mem (sR3.regs .rsp))
    stackDepth := sR3.stackDepth - 8, pc := sR3.pc + l4 }
  -- Step 5: `pop r14`
  obtain ⟨n5, sC5, rfl, hpc5C, hl5C, hm5C, hdp5C, hrax5C, hEx5⟩ :=
    hPopC hl4C (by rw [hdp4C, hdp3C]; dsimp only; rw [hSim.depthC]; omega) (by rw [hpc4C, hpc3C]; dsimp only; rw [hSim.pcC]; simpa [Nat.add_assoc] using hd5) hEx4
  have hsR5 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR4 =
      some { sR4 with
        regs := updateReg (updateReg sR4.regs .rsp (sR4.regs .rsp + 8#64)) .r14 (readMem64Le sR4.mem (sR4.regs .rsp))
        stackDepth := sR4.stackDepth - 8, pc := sR4.pc + l5 } := by
    rw [stepReloc_of_decodeLinked (by dsimp only [sR4, sR3, sR2, sR1]; rw [hSim.pcR]; simpa [Nat.add_assoc] using hd5)]
    unfold stepRANonCall; simp only [show 8 ≤ sR4.stackDepth by dsimp only [sR4, sR3, sR2, sR1]; rw [hSim.depthR]; omega, ↓reduceIte]
  let sR5 := { sR4 with
    regs := updateReg (updateReg sR4.regs .rsp (sR4.regs .rsp + 8#64)) .r14 (readMem64Le sR4.mem (sR4.regs .rsp))
    stackDepth := sR4.stackDepth - 8, pc := sR4.pc + l5 }
  -- Step 6: `pop r13`
  obtain ⟨n6, sC6, rfl, hpc6C, hl6C, hm6C, hdp6C, hrax6C, hEx6⟩ :=
    hPopC hl5C (by rw [hdp5C, hdp4C, hdp3C]; dsimp only; rw [hSim.depthC]; omega) (by rw [hpc5C, hpc4C, hpc3C]; dsimp only; rw [hSim.pcC]; simpa [Nat.add_assoc] using hd6) hEx5
  have hsR6 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR5 =
      some { sR5 with
        regs := updateReg (updateReg sR5.regs .rsp (sR5.regs .rsp + 8#64)) .r13 (readMem64Le sR5.mem (sR5.regs .rsp))
        stackDepth := sR5.stackDepth - 8, pc := sR5.pc + l6 } := by
    rw [stepReloc_of_decodeLinked (by dsimp only [sR5, sR4, sR3, sR2, sR1]; rw [hSim.pcR]; simpa [Nat.add_assoc] using hd6)]
    unfold stepRANonCall; simp only [show 8 ≤ sR5.stackDepth by dsimp only [sR5, sR4, sR3, sR2, sR1]; rw [hSim.depthR]; omega, ↓reduceIte]
  let sR6 := { sR5 with
    regs := updateReg (updateReg sR5.regs .rsp (sR5.regs .rsp + 8#64)) .r13 (readMem64Le sR5.mem (sR5.regs .rsp))
    stackDepth := sR5.stackDepth - 8, pc := sR5.pc + l6 }
  -- Step 7: `pop r12`
  obtain ⟨n7, sC7, rfl, hpc7C, hl7C, hm7C, hdp7C, hrax7C, hEx7⟩ :=
    hPopC hl6C (by rw [hdp6C, hdp5C, hdp4C, hdp3C]; dsimp only; rw [hSim.depthC]; omega) (by rw [hpc6C, hpc5C, hpc4C, hpc3C]; dsimp only; rw [hSim.pcC]; simpa [Nat.add_assoc] using hd7) hEx6
  have hsR7 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR6 =
      some { sR6 with
        regs := updateReg (updateReg sR6.regs .rsp (sR6.regs .rsp + 8#64)) .r12 (readMem64Le sR6.mem (sR6.regs .rsp))
        stackDepth := sR6.stackDepth - 8, pc := sR6.pc + l7 } := by
    rw [stepReloc_of_decodeLinked (by dsimp only [sR6, sR5, sR4, sR3, sR2, sR1]; rw [hSim.pcR]; simpa [Nat.add_assoc] using hd7)]
    unfold stepRANonCall; simp only [show 8 ≤ sR6.stackDepth by dsimp only [sR6, sR5, sR4, sR3, sR2, sR1]; rw [hSim.depthR]; omega, ↓reduceIte]
  let sR7 := { sR6 with
    regs := updateReg (updateReg sR6.regs .rsp (sR6.regs .rsp + 8#64)) .r12 (readMem64Le sR6.mem (sR6.regs .rsp))
    stackDepth := sR6.stackDepth - 8, pc := sR6.pc + l7 }
  -- Step 8: `pop rbx`
  obtain ⟨n8, sC8, rfl, hpc8C, hl8C, hm8C, hdp8C, hrax8C, hEx8⟩ :=
    hPopC hl7C (by rw [hdp7C, hdp6C, hdp5C, hdp4C, hdp3C]; dsimp only; rw [hSim.depthC]; omega) (by rw [hpc7C, hpc6C, hpc5C, hpc4C, hpc3C]; dsimp only; rw [hSim.pcC]; simpa [Nat.add_assoc] using hd8) hEx7
  have hsR8 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR7 =
      some { sR7 with
        regs := updateReg (updateReg sR7.regs .rsp (sR7.regs .rsp + 8#64)) .rbx (readMem64Le sR7.mem (sR7.regs .rsp))
        stackDepth := sR7.stackDepth - 8, pc := sR7.pc + l8 } := by
    rw [stepReloc_of_decodeLinked (by dsimp only [sR7, sR6, sR5, sR4, sR3, sR2, sR1]; rw [hSim.pcR]; simpa [Nat.add_assoc] using hd8)]
    unfold stepRANonCall; simp only [show 8 ≤ sR7.stackDepth by dsimp only [sR7, sR6, sR5, sR4, sR3, sR2, sR1]; rw [hSim.depthR]; omega, ↓reduceIte]
  let sR8 := { sR7 with
    regs := updateReg (updateReg sR7.regs .rsp (sR7.regs .rsp + 8#64)) .rbx (readMem64Le sR7.mem (sR7.regs .rsp))
    stackDepth := sR7.stackDepth - 8, pc := sR7.pc + l8 }
  -- Step 9: `ret` (halts both!)
  obtain ⟨n9, sC9, rfl, hsC9, hEx9⟩ := exec_cons_inv hl8C hEx8
  rw [step_of_decodeLinked (by rw [hpc8C, hpc7C, hpc6C, hpc5C, hpc4C, hpc3C]; dsimp only; rw [hSim.pcC]; simpa [Nat.add_assoc] using hd9)] at hsC9
  unfold stepRANonCall at hsC9; simp only [Option.some.injEq] at hsC9; subst hsC9
  cases hEx9 with
  | cons hl _ _ => cases hl
  | ret _ =>
      have hsR9 : stepReloc p (relocReadable lay input.length) (relocWritable lay) sR8 =
          some { sR8 with
            regs := updateReg sR8.regs .rsp (sR8.regs .rsp + 8#64)
            pc := sR8.pc + l9
            retPc := readMem64Le sR8.mem (sR8.regs .rsp)
            halted := true } := by
        rw [stepReloc_of_decodeLinked (by dsimp only [sR8, sR7, sR6, sR5, sR4, sR3, sR2, sR1]; rw [hSim.pcR]; simpa [Nat.add_assoc] using hd9)]
        unfold stepRANonCall; rfl
      let sR9 := { sR8 with
        regs := updateReg sR8.regs .rsp (sR8.regs .rsp + 8#64)
        pc := sR8.pc + l9
        retPc := readMem64Le sR8.mem (sR8.regs .rsp)
        halted := true }
      have hRsp3R : sR3.regs .rsp = lay.rsp0 - 40#64 := by
        dsimp only [sR3]; rw [updateReg_ne _ _ (by decide : Gpr.rsp ≠ .rbp), updateReg_eq, hRsp2R]; exact hPopAdd _ _ _ (by decide)
      have hRsp4R : sR4.regs .rsp = lay.rsp0 - 32#64 := by
        dsimp only [sR4]; rw [updateReg_ne _ _ (by decide : Gpr.rsp ≠ .r15), updateReg_eq, hRsp3R]; exact hPopAdd _ _ _ (by decide)
      have hRsp5R : sR5.regs .rsp = lay.rsp0 - 24#64 := by
        dsimp only [sR5]; rw [updateReg_ne _ _ (by decide : Gpr.rsp ≠ .r14), updateReg_eq, hRsp4R]; exact hPopAdd _ _ _ (by decide)
      have hRsp6R : sR6.regs .rsp = lay.rsp0 - 16#64 := by
        dsimp only [sR6]; rw [updateReg_ne _ _ (by decide : Gpr.rsp ≠ .r13), updateReg_eq, hRsp5R]; exact hPopAdd _ _ _ (by decide)
      have hRsp7R : sR7.regs .rsp = lay.rsp0 - 8#64 := by
        dsimp only [sR7]; rw [updateReg_ne _ _ (by decide : Gpr.rsp ≠ .r12), updateReg_eq, hRsp6R]; exact hPopAdd _ _ _ (by decide)
      have hRsp8R : sR8.regs .rsp = lay.rsp0 := by
        dsimp only [sR8]; rw [updateReg_ne _ _ (by decide : Gpr.rsp ≠ .rbx), updateReg_eq, hRsp7R, BitVec.sub_add_cancel]
      have hExR9 : ExecReloc p (relocReadable lay input.length) (relocWritable lay) 9 sR sR9 :=
        .cons hSim.liveR hsR1 (.cons hSim.liveR hsR2 (.cons hSim.liveR hsR3 (.cons hSim.liveR hsR4
          (.cons hSim.liveR hsR5 (.cons hSim.liveR hsR6 (.cons hSim.liveR hsR7 (.cons hSim.liveR hsR8
            (.cons hSim.liveR hsR9 (.ret rfl)))))))))
      have hRaxC9 : updateReg sC8.regs .rsp (sC8.regs .rsp + 8#64) .rax =
          readMem64Le sC.mem (0x80008#64 - 48#64 - BitVec.ofNat 64 cfg.retSlot) := by
        rw [updateReg_ne _ _ (by decide : Gpr.rax ≠ .rsp)]
        simp only [show Gpr.rbx ≠ .rax by decide, show Gpr.r12 ≠ .rax by decide,
          show Gpr.r13 ≠ .rax by decide, show Gpr.r14 ≠ .rax by decide,
          show Gpr.r15 ≠ .rax by decide, show Gpr.rbp ≠ .rax by decide, ↓reduceIte] at hrax8C hrax7C hrax6C hrax5C hrax4C hrax3C
        rw [hrax8C, hrax7C, hrax6C, hrax5C, hrax4C, hrax3C]
        rw [updateReg_ne _ _ (by decide : Gpr.rax ≠ .rsp), updateReg_eq, hSim.rbpC]
      have hMemC9 : sC8.mem = sC.mem := hm8C.trans (hm7C.trans (hm6C.trans (hm5C.trans (hm4C.trans hm3C))))
      refine ⟨sR9, hExR9, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSim.frame, ?_⟩
      · dsimp only [sR9, sR8, sR7, sR6, sR5, sR4, sR3, sR2, sR1]
        rw [updateReg_ne _ _ (by decide : Gpr.rax ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rax ≠ .rbx),
            updateReg_ne _ _ (by decide : Gpr.rax ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rax ≠ .r12),
            updateReg_ne _ _ (by decide : Gpr.rax ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rax ≠ .r13),
            updateReg_ne _ _ (by decide : Gpr.rax ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rax ≠ .r14),
            updateReg_ne _ _ (by decide : Gpr.rax ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rax ≠ .r15),
            updateReg_ne _ _ (by decide : Gpr.rax ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rax ≠ .rbp),
            updateReg_ne _ _ (by decide : Gpr.rax ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rax ≠ .rsp),
            updateReg_eq, hSim.rbpR, hRaxC9, hSim.ret_eq]
      · dsimp only [sR9, sR8]; rw [updateReg_ne _ _ (by decide : Gpr.rbx ≠ .rsp), updateReg_eq, hRsp7R]
        exact hSim.saved_rbx
      · dsimp only [sR9, sR8, sR7, sR6, sR5, sR4, sR3]
        simp only [updateReg_ne _ _ (by decide : Gpr.rbp ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.rbp ≠ .rbx),
          updateReg_ne _ _ (by decide : Gpr.rbp ≠ .r12), updateReg_ne _ _ (by decide : Gpr.rbp ≠ .r13),
          updateReg_ne _ _ (by decide : Gpr.rbp ≠ .r14), updateReg_ne _ _ (by decide : Gpr.rbp ≠ .r15),
          updateReg_eq, hRsp2R]
        exact hSim.saved_rbp
      · dsimp only [sR9, sR8, sR7]
        simp only [updateReg_ne _ _ (by decide : Gpr.r12 ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.r12 ≠ .rbx),
          updateReg_eq, hRsp6R]
        exact hSim.saved_r12
      · dsimp only [sR9, sR8, sR7, sR6]
        simp only [updateReg_ne _ _ (by decide : Gpr.r13 ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.r13 ≠ .rbx),
          updateReg_ne _ _ (by decide : Gpr.r13 ≠ .r12), updateReg_eq, hRsp5R]
        exact hSim.saved_r13
      · dsimp only [sR9, sR8, sR7, sR6, sR5]
        simp only [updateReg_ne _ _ (by decide : Gpr.r14 ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.r14 ≠ .rbx),
          updateReg_ne _ _ (by decide : Gpr.r14 ≠ .r12), updateReg_ne _ _ (by decide : Gpr.r14 ≠ .r13),
          updateReg_eq, hRsp4R]
        exact hSim.saved_r14
      · dsimp only [sR9, sR8, sR7, sR6, sR5, sR4]
        simp only [updateReg_ne _ _ (by decide : Gpr.r15 ≠ .rsp), updateReg_ne _ _ (by decide : Gpr.r15 ≠ .rbx),
          updateReg_ne _ _ (by decide : Gpr.r15 ≠ .r12), updateReg_ne _ _ (by decide : Gpr.r15 ≠ .r13),
          updateReg_ne _ _ (by decide : Gpr.r15 ≠ .r14), updateReg_eq, hRsp3R]
        exact hSim.saved_r15
      · dsimp only [sR9]; rw [updateReg_eq, hRsp8R]
      · dsimp only [sR9]; rw [hRsp8R]; exact hSim.saved_ret
      · dsimp only [sR9, sR8, sR7, sR6, sR5, sR4, sR3, sR2, sR1]; rw [hSim.depthR]; omega
      · dsimp only [sR9, sR8, sR7, sR6, sR5, sR4, sR3, sR2, sR1]; exact hSim.peakR
      · cases wroteOut
        · dsimp only at *; rw [hMemC9]; exact hSim.out_rel
        · dsimp only at *; rw [hMemC9, hRaxC9]; exact hSim.out_rel

/-- Full body-loop simulation by induction on step count `n`: lifts ANY `Exec` trace from
    `BodySim` to `ExecReloc` in the EXACT same step count `n`! -/
private theorem exec_body_sim {p lay op input}
    (hPre : ValidRelocatablePre lay input.length (48 + (parserRelocCfg p).frameSize) input)
    (hLen : input.length ≤ 4097)
    (hVer : verifyParserRelocAll p (parserRelocTree p) = true) :
    ∀ {n sC sCFin sR abs},
      Exec p (entry op input).readable n sC sCFin →
      lookupTree (parserRelocTree p) sC.pc = some abs →
      isOutMid (parserRelocCfg p) sC.pc = false →
      BodySim lay (parserRelocCfg p) input sC sR abs →
      ∃ (wroteOut : Bool) (sRFin : RALinkedState),
        ExecReloc p (relocReadable lay input.length) (relocWritable lay) n sR sRFin ∧
        sRFin.halted = true ∧
        sRFin.regs .rax = sCFin.regs .rax ∧
        sRFin.regs .rbx = lay.initRegs .rbx ∧
        sRFin.regs .rbp = lay.initRegs .rbp ∧
        sRFin.regs .r12 = lay.initRegs .r12 ∧
        sRFin.regs .r13 = lay.initRegs .r13 ∧
        sRFin.regs .r14 = lay.initRegs .r14 ∧
        sRFin.regs .r15 = lay.initRegs .r15 ∧
        sRFin.regs .rsp = lay.rsp0 + 8#64 ∧
        sRFin.retPc = lay.retAddr ∧
        sRFin.stackDepth = 0 ∧
        sRFin.peakStack = 48 + (parserRelocCfg p).frameSize ∧
        memFramePreserved lay.mem0 sRFin.mem (writableRangesOf lay (48 + (parserRelocCfg p).frameSize)) ∧
        (if wroteOut then
           wordsAt sRFin.mem lay.outPtr = words sCFin.mem ∧
           readMem64Le sCFin.mem 0x10000#64 = sCFin.regs .rax
         else
           ∀ b : Nat, b < 32 →
             sCFin.mem (0x10000#64 + BitVec.ofNat 64 b) = 0xaa ∧
             sRFin.mem (lay.outPtr + BitVec.ofNat 64 b) = lay.mem0 (lay.outPtr + BitVec.ofNat 64 b)) := by
  let cfg := parserRelocCfg p
  let tree := parserRelocTree p
  have hFrameLe : cfg.frameSize ≤ 208 := by cases p <;> decide
  unfold verifyParserRelocAll at hVer
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at hVer
  rcases hVer with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, ⟨⟨endPc, endCs⟩, hTreeOk⟩⟩, hChkOut⟩, hChkEpi⟩,
    hRetV⟩, hW1V⟩, hW2V⟩, hW3V⟩, hOutB⟩, hInB⟩, _⟩
  have hTreeAll : ∀ k v, lookupTree tree k = some v → checkBodyInstr cfg tree k (p.code.drop k) v = true :=
    (checkTreeInOrder_sound cfg tree tree 0 endPc p.code endCs hTreeOk).2.2
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro sC sCFin sR abs hEx hLk hNotMid hSim
      by_cases hOut : sC.pc = cfg.outBlockStart
      · obtain ⟨n1, sC1, sR1, hn1, hEx1, hSt13, hEpi1⟩ :=
          outBlock_sim hPre hChkOut hRetV hW1V hW2V hW3V hOutB hOut hSim hEx
        obtain ⟨sRFin, hExR, hRest⟩ := epilogue_sim hPre hChkEpi hRetV hEpi1 hEx1
        exact ⟨true, sRFin, hn1 ▸ execRelocSteps_append_execReloc hSt13 hExR, hRest⟩
      · by_cases hEpiPc : sC.pc = cfg.epiStart
        · have hEpi0 := bodySim_to_epiSim_clean hSim hEpiPc hRetV
          obtain ⟨sRFin, hExR, hRest⟩ := epilogue_sim hPre hChkEpi hRetV hEpi0 hEx
          exact ⟨false, sRFin, hExR, hRest⟩
        · obtain ⟨n', sC', rfl, hsC', hEx'⟩ := exec_cons_inv hSim.liveC hEx
          have hChkPc := hTreeAll sC.pc abs hLk
          have hNotMid' := step_preserves_not_outMid p op input hLk hEpiPc hOut hNotMid hsC'
          obtain ⟨sR', abs', hsR', hLk', hSim'⟩ :=
            body_step_sim p op input hLen lay hPre hSim hEpiPc hOut hNotMid hChkPc hsC'
          obtain ⟨wroteOut, sRFin, hExR', hRest⟩ := ih n' (Nat.lt_succ_self _) hEx' hLk' hNotMid' hSim'
          exact ⟨wroteOut, sRFin, .cons hSim.liveR hsR' hExR', hRest⟩

/-! ============================================================================
    SECTION 7: Canary-Exclusion Lemmas & Universal Symbolic-Pointer Theorems
    ============================================================================ -/

private theorem ite_bodyOff (c : Prop) [Decidable c] (a b : NobleParseFastByteProof.Http1State) :
    (if c then a else b).bodyOff = if c then a.bodyOff else b.bodyOff := by
  split <;> rfl

private theorem http1StepByte_bodyOff_le (bs : List Nat) (st : NobleParseFastByteProof.Http1State) (i : Nat)
    (h : st.bodyOff ≤ i) : (NobleParseFastByteProof.http1StepByte bs st i).bodyOff ≤ i + 1 := by
  have hIteLe : ∀ (c : Prop) [Decidable c] (a b m : Nat), a ≤ m → b ≤ m → (if c then a else b) ≤ m :=
    fun _ _ _ _ _ ha hb => by split <;> assumption
  unfold NobleParseFastByteProof.http1StepByte
  dsimp only
  simp only [ite_bodyOff]
  repeat (first | apply hIteLe | omega)

private theorem http1RunLoop_bodyOff_le (bs : List Nat) :
    ∀ n : Nat, (NobleParseFastByteProof.http1RunLoop bs n NobleParseFastByteProof.http1InitState).bodyOff ≤ n
  | 0 => Nat.zero_le 0
  | n + 1 => http1StepByte_bodyOff_le bs _ n (http1RunLoop_bodyOff_le bs n)

private theorem outputs_some_ne_canary (p : Parser) (op : Int) (input : List UInt8)
    (hLen : input.length ≤ 4097) (out : ParserOutputs)
    (hOut : p.outputs op (input.map UInt8.toNat) = some out) :
    expectedWords (some out) ≠ List.replicate 4 0xaaaaaaaaaaaaaaaa#64 := by
  intro heq
  cases p with
  | http =>
      unfold Parser.outputs http1ReqParseOutputs at hOut; dsimp only at hOut
      split at hOut
      · cases hOut
      · split at hOut
        · cases hOut
        · simp only [Option.some.injEq] at hOut; subst hOut
          have hW3 : (NobleParseFastByteProof.http1RunLoop (input.map UInt8.toNat) (input.map UInt8.toNat).length
              NobleParseFastByteProof.http1InitState).bodyOff ≤ 4097 :=
            Nat.le_trans (http1RunLoop_bodyOff_le _ _) (by simp; exact hLen)
          have hEq3 : BitVec.ofNat 64 (NobleParseFastByteProof.http1RunLoop (input.map UInt8.toNat)
              (input.map UInt8.toNat).length NobleParseFastByteProof.http1InitState).bodyOff = 0xaaaaaaaaaaaaaaaa#64 := by
            simp only [expectedWords, List.replicate, List.cons.injEq] at heq; exact heq.2.2.2.1
          have hNat := congrArg BitVec.toNat hEq3
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hNat
          have hCan := bv64_aaaa_toNat
          rw [hCan] at hNat; omega
  | dns =>
      unfold Parser.outputs dnsWireParseOutputs at hOut; dsimp only at hOut
      split at hOut
      · cases hOut
      · split at hOut
        · cases hOut
        · have hLt256 : ∀ k, (input.map UInt8.toNat).getD k 0 < 256 := fun k => by
            simp only [List.getD]
            cases h : (input.map UInt8.toNat)[k]? with
            | none => decide
            | some v =>
                have hmem : v ∈ input.map UInt8.toNat := List.mem_of_getElem? h
                rcases List.mem_map.mp hmem with ⟨b, _, rfl⟩
                exact b.toNat_lt
          have hQdLt : (((input.map UInt8.toNat).getD 4 0 <<< 8) ||| (input.map UInt8.toNat).getD 5 0) < 65536 := by
            have h4 := hLt256 4; have h5 := hLt256 5
            have hOr : ∀ a b : Nat, a < 256 → b < 256 → ((a <<< 8) ||| b) < 65536 := fun a b ha hb => by
              have hbv : ((BitVec.ofNat 16 a <<< 8) ||| BitVec.ofNat 16 b).toNat = (a <<< 8) ||| b := by
                rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
                rw [Nat.mod_eq_of_lt (by omega)]
              rw [← hbv]; exact ((BitVec.ofNat 16 a <<< 8) ||| BitVec.ofNat 16 b).isLt
            exact hOr _ _ h4 h5
          split at hOut <;> (
            simp only [Option.some.injEq] at hOut; subst hOut
            have hEq1 : BitVec.ofNat 64 (((input.map UInt8.toNat).getD 4 0 <<< 8) ||| (input.map UInt8.toNat).getD 5 0) =
                0xaaaaaaaaaaaaaaaa#64 := by
              simp only [expectedWords, List.replicate, List.cons.injEq] at heq; exact heq.2.1
            have hNat := congrArg BitVec.toNat hEq1
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hNat
            have hCan := bv64_aaaa_toNat
            rw [hCan] at hNat; omega)

private theorem bv64_ofInt_ne_aaaa (z : Int) (hz : -100 ≤ z ∧ z ≤ 0) :
    BitVec.ofInt 64 z ≠ 0xaaaaaaaaaaaaaaaa#64 := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [bv64_aaaa_toNat, BitVec.toNat_ofInt] at h1
  omega

private theorem outputs_none_spec_ne_canary (p : Parser) (op : Int) (bs : List Nat)
    (hNone : p.outputs op bs = none) :
    BitVec.ofInt 64 (p.spec op bs) ≠ 0xaaaaaaaaaaaaaaaa#64 := by
  cases p with
  | http =>
      unfold Parser.outputs http1ReqParseOutputs at hNone; dsimp only at hNone
      unfold Parser.spec NobleParseFastByteProof.http1ReqParseSpec; dsimp only
      split at hNone
      · rename_i h; simp only [h, ↓reduceIte]; exact bv64_ofInt_ne_aaaa (-44) (by omega)
      · rename_i h1; simp only [h1]
        split at hNone
        · rename_i h2; simp only [h2, ↓reduceIte]; exact bv64_ofInt_ne_aaaa (-1) (by omega)
        · cases hNone
  | dns =>
      unfold Parser.outputs dnsWireParseOutputs at hNone; dsimp only at hNone
      unfold Parser.spec NobleParseFastByteProof.dnsWireParseSpec; dsimp only
      split at hNone
      · rename_i h; simp only [h, ↓reduceIte]; exact bv64_ofInt_ne_aaaa (-44) (by omega)
      · rename_i h1; simp only [h1]
        split at hNone
        · rename_i h2; simp only [h2, ↓reduceIte]; exact bv64_ofInt_ne_aaaa (-1) (by omega)
        · split at hNone <;> cases hNone

private theorem nat_lor_shl_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    (a ||| (b <<< k)) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
      have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    have hmod : (a + b * 2 ^ k) / 2 ^ i % 2 = a / 2 ^ i % 2 := by
      rw [hdiv]
      have heven : 2 ∣ 2 ^ (k - i) := Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 (by omega))
      rcases heven with ⟨q, hq⟩
      rw [hq, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    simp only [Nat.testBit_eq_decide_div_mod_eq, hmod, decide_eq_false (by omega : ¬ k ≤ i), Bool.false_and, Bool.or_false]
  · have ha0 : a.testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))]
      rfl
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
    simp only [ha0, Bool.false_or, decide_eq_true (by omega : k ≤ i), Bool.true_and, Nat.testBit_eq_decide_div_mod_eq, hdiv]

private theorem readMem64Le_all_aa {m : Mem} {base : BitVec 64}
    (h : ∀ k : Nat, k < 8 → m (base + BitVec.ofNat 64 k) = 0xaa) :
    readMem64Le m base = 0xaaaaaaaaaaaaaaaa#64 := by
  have h0 : m base = 0xaa := by simpa using h 0 (by decide)
  have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  unfold readMem64Le; dsimp only
  rw [show base + 0#64 = base from BitVec.add_zero base, h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_toNat_eq
  rw [bv64_aaaa_toNat]
  have hAA : (BitVec.zeroExtend 64 (UInt8.toBitVec 0xaa)).toNat = 0xaa := rfl
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, hAA]
  have hm8  : (0xaa <<< 8)  % 2 ^ 64 = 0xaa <<< 8  := Nat.mod_eq_of_lt (by omega)
  have hm16 : (0xaa <<< 16) % 2 ^ 64 = 0xaa <<< 16 := Nat.mod_eq_of_lt (by omega)
  have hm24 : (0xaa <<< 24) % 2 ^ 64 = 0xaa <<< 24 := Nat.mod_eq_of_lt (by omega)
  have hm32 : (0xaa <<< 32) % 2 ^ 64 = 0xaa <<< 32 := Nat.mod_eq_of_lt (by omega)
  have hm40 : (0xaa <<< 40) % 2 ^ 64 = 0xaa <<< 40 := Nat.mod_eq_of_lt (by omega)
  have hm48 : (0xaa <<< 48) % 2 ^ 64 = 0xaa <<< 48 := Nat.mod_eq_of_lt (by omega)
  have hm56 : (0xaa <<< 56) % 2 ^ 64 = 0xaa <<< 56 := Nat.mod_eq_of_lt (by omega)
  rw [hm8, hm16, hm24, hm32, hm40, hm48, hm56]
  rw [nat_lor_shl_eq_add _ _ 8 (by omega),
      nat_lor_shl_eq_add _ _ 16 (by omega),
      nat_lor_shl_eq_add _ _ 24 (by omega),
      nat_lor_shl_eq_add _ _ 32 (by omega),
      nat_lor_shl_eq_add _ _ 40 (by omega),
      nat_lor_shl_eq_add _ _ 48 (by omega),
      nat_lor_shl_eq_add _ _ 56 (by omega)]

private theorem words_all_aa {m : Mem}
    (h : ∀ b : Nat, b < 32 → m (0x10000#64 + BitVec.ofNat 64 b) = 0xaa) :
    words m = List.replicate 4 0xaaaaaaaaaaaaaaaa#64 := by
  unfold words List.replicate
  have h10000 := bv64_10000_toNat
  have hW : ∀ off : Nat, off ≤ 24 →
      readMem64Le m (0x10000#64 + BitVec.ofNat 64 off) = 0xaaaaaaaaaaaaaaaa#64 := fun off hoff => by
    apply readMem64Le_all_aa; intro k hk
    have hAdd : (0x10000#64 + BitVec.ofNat 64 off) + BitVec.ofNat 64 k = 0x10000#64 + BitVec.ofNat 64 (off + k) := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_add_nat_toNat (by rw [bv64_add_nat_toNat (by rw [h10000]; omega), h10000]; omega),
          bv64_add_nat_toNat (by rw [h10000]; omega),
          bv64_add_nat_toNat (by rw [h10000]; omega)]; omega
    rw [hAdd]; exact h (off + k) (by omega)
  have h0 : readMem64Le m 0x10000#64 = 0xaaaaaaaaaaaaaaaa#64 := by
    have heq : (0x10000#64 : BitVec 64) = 0x10000#64 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
    rw [heq]; exact hW 0 (by decide)
  have h1 : readMem64Le m 0x10008#64 = 0xaaaaaaaaaaaaaaaa#64 := by
    have heq : (0x10008#64 : BitVec 64) = 0x10000#64 + BitVec.ofNat 64 8 := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_toNat_of_lt 0x10008 20 (by omega) (by decide), bv64_add_nat_toNat (by rw [h10000]; omega), h10000]
    rw [heq]; exact hW 8 (by decide)
  have h2 : readMem64Le m 0x10010#64 = 0xaaaaaaaaaaaaaaaa#64 := by
    have heq : (0x10010#64 : BitVec 64) = 0x10000#64 + BitVec.ofNat 64 16 := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_toNat_of_lt 0x10010 20 (by omega) (by decide), bv64_add_nat_toNat (by rw [h10000]; omega), h10000]
    rw [heq]; exact hW 16 (by decide)
  have h3 : readMem64Le m 0x10018#64 = 0xaaaaaaaaaaaaaaaa#64 := by
    have heq : (0x10018#64 : BitVec 64) = 0x10000#64 + BitVec.ofNat 64 24 := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_toNat_of_lt 0x10018 20 (by omega) (by decide), bv64_add_nat_toNat (by rw [h10000]; omega), h10000]
    rw [heq]; exact hW 24 (by decide)
  rw [h0, h1, h2, h3]; rfl

/-- **Core Direct Symbolic-Pointer Lifting Theorem (`exec_lifts_to_execReloc`)**:
    For EITHER shipped parser (`p ∈ {.http, .dns}`), ANY `op`, ANY `input` (`≤ 4097` B), and ANY
    disjoint `ValidRelocatablePre lay input.length p.stack input`, EVERY concrete `Exec` trace
    of `p.code` from canonical `entry` (with shifted initial stack `stackC`) simulates
    step-for-step into direct symbolic-pointer `ExecReloc` from `mkRelocInitState lay op input.length`
    in the EXACT same step count `n`! -/
theorem exec_lifts_to_execReloc (p : Parser) (lay : RelocatableLayout)
    (op : BitVec 64) (input : List UInt8) (n : Nat) (sCFin : RALinkedState)
    (hLen : input.length ≤ 4097)
    (hPre : ValidRelocatablePre lay input.length p.stack input)
    (hEx : Exec p (entry op input).readable n
      (mkInitialRAState (entry op input) p.stack
        (fun a => lay.mem0 (a - 0x80008#64 + lay.rsp0))) sCFin)
    (hRaxC : sCFin.regs .rax = BitVec.ofInt 64 (p.spec op.toInt (input.map UInt8.toNat)))
    (hWordsC : words sCFin.mem = expectedWords (p.outputs op.toInt (input.map UInt8.toNat))) :
    ∃ sRFin : RALinkedState,
      ExecReloc p (relocReadable lay input.length) (relocWritable lay) n
        (mkRelocInitState lay op input.length) sRFin ∧
      sRFin.halted = true ∧
      sRFin.regs .rax = BitVec.ofInt 64 (p.spec op.toInt (input.map UInt8.toNat)) ∧
      (match p.outputs op.toInt (input.map UInt8.toNat) with
       | some out =>
           wordsAt sRFin.mem lay.outPtr =
             [BitVec.ofInt 64 out.rc, BitVec.ofNat 64 out.w1, BitVec.ofNat 64 out.w2, BitVec.ofNat 64 out.w3]
       | none =>
           ∀ b : Nat, b < 32 →
             sRFin.mem (lay.outPtr + BitVec.ofNat 64 b) = lay.mem0 (lay.outPtr + BitVec.ofNat 64 b)) ∧
      (∀ r : PicReg, isCalleeSavedReg r = true → sRFin.regs (picRegToGpr r) = lay.initRegs r) ∧
      sRFin.regs .rsp = lay.rsp0 + 8#64 ∧
      sRFin.retPc = lay.retAddr ∧
      sRFin.stackDepth = 0 ∧
      sRFin.peakStack ≤ p.stack ∧
      memFramePreserved lay.mem0 sRFin.mem (writableRangesOf lay p.stack) := by
  have hStackEq : p.stack = 48 + (parserRelocCfg p).frameSize := by cases p <;> rfl
  rw [hStackEq] at hPre hEx ⊢
  have hVer := parser_reloc_tree_verified p
  have hVerCopy := hVer
  unfold verifyParserRelocAll at hVer
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hVer
  rcases hVer with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hProl, hStartTgt⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hOutB⟩, hInB⟩, hNe⟩
  obtain ⟨n1, sC1, sR1, hn1, hPc1, hEx1, hSt10, hBody1⟩ :=
    prologue_sim hPre hLen hProl hOutB hInB hNe hEx
  unfold checkTarget at hStartTgt
  cases hLkStart : lookupTree (parserRelocTree p) (parserRelocCfg p).bodyStart with
  | none => rw [hLkStart] at hStartTgt; cases hStartTgt
  | some absStart =>
      rw [hLkStart] at hStartTgt
      have hBody1' := bodySim_weaken hBody1 hStartTgt
      have hStartNotMid : isOutMid (parserRelocCfg p) (parserRelocCfg p).bodyStart = false := by cases p <;> decide
      obtain ⟨wroteOut, sRFin, hExR1, hHalted, hRax, hRbx, hRbp, hR12, hR13, hR14, hR15,
              hRsp, hRetPc, hDepth, hPeak, hFrame, hOutRel⟩ :=
        exec_body_sim hPre hLen hVerCopy hEx1 (by rw [hPc1]; exact hLkStart) (by rw [hPc1]; exact hStartNotMid) hBody1'
      refine ⟨sRFin, hn1 ▸ execRelocSteps_append_execReloc hSt10 hExR1, hHalted, hRax.trans hRaxC, ?_, ?_,
        hRsp, hRetPc, hDepth, Nat.le_of_eq hPeak, hFrame⟩
      · cases hOut : p.outputs op.toInt (input.map UInt8.toNat) with
        | none =>
            cases wroteOut with
            | false => intro b hb; exact (hOutRel b hb).2
            | true =>
                exfalso
                simp only [↓reduceIte] at hOutRel
                rw [hOut] at hWordsC
                have hW0 : readMem64Le sCFin.mem 0x10000#64 = 0xaaaaaaaaaaaaaaaa#64 := by
                  have := congrArg List.head? hWordsC; simpa [words, expectedWords] using this
                have hBad : BitVec.ofInt 64 (p.spec op.toInt (input.map UInt8.toNat)) = 0xaaaaaaaaaaaaaaaa#64 := by
                  rw [← hRaxC, ← hOutRel.2, hW0]
                exact outputs_none_spec_ne_canary p op.toInt (input.map UInt8.toNat) hOut hBad
        | some out =>
            cases wroteOut with
            | true =>
                simp only [↓reduceIte] at hOutRel
                rw [hOutRel.1, hWordsC, hOut]; rfl
            | false =>
                exfalso
                have hAllAA := words_all_aa (fun b hb => (hOutRel b hb).1)
                rw [hOut] at hWordsC
                exact outputs_some_ne_canary p op.toInt input hLen out hOut (hWordsC.symm.trans hAllAA)
      · intro r hr
        cases r <;> first | exact hRbx | exact hRbp | exact hR12 | exact hR13 | exact hR14 | exact hR15 | cases hr

/-- **Direct Universal Symbolic-Pointer Stepping Theorem for BOTH Shipped Parsers (`http` & `dns`)**:
    Discharges `docs/SCOPE_CARD.md §4.10`! For BOTH `http1ShippedBytes` (`2,831 B`) and
    `dnsShippedBytes` (`1,180 B`), EVERY `op : BitVec 64`, EVERY `input : List UInt8` (`≤ 4097` B),
    and EVERY arbitrary disjoint `ValidRelocatablePre lay input.length p.stack input`:
    - Direct symbolic-pointer machine execution `ExecReloc` on `RALinkedState` starting from
      `mkRelocInitState lay op input.length` halts in the EXACT same step count `n` as
      `NobleFullParserExecution.Exec` (establishing step-for-step correspondence with
      `NobleFullParserUniversal.all_parsers_universal`),
    - Returns exact `RAX = BitVec.ofInt 64 (p.spec op.toInt (input.map UInt8.toNat))`,
    - Writes exact 4 output words at `lay.outPtr + 0/8/16/24` on `some out` (or leaves
      `[lay.outPtr, lay.outPtr + 32)` untouched on `none`),
    - Restores all 6 System V callee-saved registers (`rbx, rbp, r12..r15`) to `lay.initRegs`,
    - Restores `rsp = lay.rsp0 + 8`, `retPc = lay.retAddr`, `stackDepth = 0`, `peakStack ≤ p.stack`,
    - Strictly preserves caller memory outside `writableRangesOf lay p.stack`. -/
theorem all_parsers_symbolic_reloc_exec_universal (p : Parser) (lay : RelocatableLayout)
    (op : BitVec 64) (input : List UInt8)
    (hLen : input.length ≤ 4097)
    (hPre : ValidRelocatablePre lay input.length p.stack input) :
    ∃ (n : Nat) (sCFin sRFin : RALinkedState),
      Exec p (entry op input).readable n
        (mkInitialRAState (entry op input) p.stack
          (fun a => lay.mem0 (a - 0x80008#64 + lay.rsp0))) sCFin ∧
      ExecReloc p (relocReadable lay input.length) (relocWritable lay) n
        (mkRelocInitState lay op input.length) sRFin ∧
      sRFin.halted = true ∧
      sRFin.regs .rax = BitVec.ofInt 64 (p.spec op.toInt (input.map UInt8.toNat)) ∧
      (match p.outputs op.toInt (input.map UInt8.toNat) with
       | some out =>
           wordsAt sRFin.mem lay.outPtr =
             [BitVec.ofInt 64 out.rc, BitVec.ofNat 64 out.w1, BitVec.ofNat 64 out.w2, BitVec.ofNat 64 out.w3]
       | none =>
           ∀ b : Nat, b < 32 →
             sRFin.mem (lay.outPtr + BitVec.ofNat 64 b) = lay.mem0 (lay.outPtr + BitVec.ofNat 64 b)) ∧
      (∀ r : PicReg, isCalleeSavedReg r = true → sRFin.regs (picRegToGpr r) = lay.initRegs r) ∧
      sRFin.regs .rsp = lay.rsp0 + 8#64 ∧
      sRFin.retPc = lay.retAddr ∧
      sRFin.stackDepth = 0 ∧
      sRFin.peakStack ≤ p.stack ∧
      memFramePreserved lay.mem0 sRFin.mem (writableRangesOf lay p.stack) := by
  let stackC : Mem := fun a => lay.mem0 (a - 0x80008#64 + lay.rsp0)
  obtain ⟨_fuel, n, sCFin, _hle, hExC, _hhC, _hretC, hRaxC, hWordsC⟩ :=
    all_parsers_universal p op input stackC hLen
  obtain ⟨sRFin, hExR, hRest⟩ :=
    exec_lifts_to_execReloc p lay op input n sCFin hLen hPre hExC hRaxC hWordsC
  exact ⟨n, sCFin, sRFin, hExC, hExR, hRest⟩

/-- Specialized direct symbolic-pointer universal theorem for `http1ShippedBytes` (`2,831 B`). -/
theorem http_symbolic_reloc_exec_universal (lay : RelocatableLayout)
    (op : BitVec 64) (input : List UInt8)
    (hLen : input.length ≤ 4097)
    (hPre : ValidRelocatablePre lay input.length 256 input) :
    ∃ (n : Nat) (sCFin sRFin : RALinkedState),
      Exec .http (entry op input).readable n
        (mkInitialRAState (entry op input) 256
          (fun a => lay.mem0 (a - 0x80008#64 + lay.rsp0))) sCFin ∧
      ExecReloc .http (relocReadable lay input.length) (relocWritable lay) n
        (mkRelocInitState lay op input.length) sRFin ∧
      sRFin.halted = true ∧
      sRFin.regs .rax = BitVec.ofInt 64 (NobleParseFastByteProof.http1ReqParseSpec op.toInt (input.map UInt8.toNat)) ∧
      (match http1ReqParseOutputs op.toInt (input.map UInt8.toNat) with
       | some out =>
           wordsAt sRFin.mem lay.outPtr =
             [BitVec.ofInt 64 out.rc, BitVec.ofNat 64 out.w1, BitVec.ofNat 64 out.w2, BitVec.ofNat 64 out.w3]
       | none =>
           ∀ b : Nat, b < 32 →
             sRFin.mem (lay.outPtr + BitVec.ofNat 64 b) = lay.mem0 (lay.outPtr + BitVec.ofNat 64 b)) ∧
      (∀ r : PicReg, isCalleeSavedReg r = true → sRFin.regs (picRegToGpr r) = lay.initRegs r) ∧
      sRFin.regs .rsp = lay.rsp0 + 8#64 ∧
      sRFin.retPc = lay.retAddr ∧
      sRFin.stackDepth = 0 ∧
      sRFin.peakStack ≤ 256 ∧
      memFramePreserved lay.mem0 sRFin.mem (writableRangesOf lay 256) :=
  all_parsers_symbolic_reloc_exec_universal .http lay op input hLen hPre

/-- Specialized direct symbolic-pointer universal theorem for `dnsShippedBytes` (`1,180 B`). -/
theorem dns_symbolic_reloc_exec_universal (lay : RelocatableLayout)
    (op : BitVec 64) (input : List UInt8)
    (hLen : input.length ≤ 4097)
    (hPre : ValidRelocatablePre lay input.length 160 input) :
    ∃ (n : Nat) (sCFin sRFin : RALinkedState),
      Exec .dns (entry op input).readable n
        (mkInitialRAState (entry op input) 160
          (fun a => lay.mem0 (a - 0x80008#64 + lay.rsp0))) sCFin ∧
      ExecReloc .dns (relocReadable lay input.length) (relocWritable lay) n
        (mkRelocInitState lay op input.length) sRFin ∧
      sRFin.halted = true ∧
      sRFin.regs .rax = BitVec.ofInt 64 (NobleParseFastByteProof.dnsWireParseSpec op.toInt (input.map UInt8.toNat)) ∧
      (match dnsWireParseOutputs op.toInt (input.map UInt8.toNat) with
       | some out =>
           wordsAt sRFin.mem lay.outPtr =
             [BitVec.ofInt 64 out.rc, BitVec.ofNat 64 out.w1, BitVec.ofNat 64 out.w2, BitVec.ofNat 64 out.w3]
       | none =>
           ∀ b : Nat, b < 32 →
             sRFin.mem (lay.outPtr + BitVec.ofNat 64 b) = lay.mem0 (lay.outPtr + BitVec.ofNat 64 b)) ∧
      (∀ r : PicReg, isCalleeSavedReg r = true → sRFin.regs (picRegToGpr r) = lay.initRegs r) ∧
      sRFin.regs .rsp = lay.rsp0 + 8#64 ∧
      sRFin.retPc = lay.retAddr ∧
      sRFin.stackDepth = 0 ∧
      sRFin.peakStack ≤ 160 ∧
      memFramePreserved lay.mem0 sRFin.mem (writableRangesOf lay 160) :=
  all_parsers_symbolic_reloc_exec_universal .dns lay op input hLen hPre

/-! ============================================================================
    SECTION 8: High-Address Witnesses & Non-Overlap / Aliasing Negative Control
    ============================================================================ -/

/-- High 64-bit disjoint test layout (`0x7fff10000000 / 0x7fff20000000 / 0x7fff80000008`) for
    non-vacuity witnesses on arbitrary concrete inputs `input`. -/
def highAddrTestLayout (input : List UInt8) : RelocatableLayout where
  outPtr    := 0x00007fff10000000#64
  inPtr     := 0x00007fff20000000#64
  rsp0      := 0x00007fff80000008#64
  retAddr   := 0x0000555500401234#64
  initRegs  := fun r =>
    match r with
    | .rax => 0xdeadbeef#64 | .rbx => 0x1111#64 | .rbp => 0x2222#64 | .r8 => 0x3333#64
    | .r9  => 0x4444#64     | .r10 => 0x5555#64 | .r11 => 0x6666#64 | .r12 => 0x7777#64
    | .r13 => 0x8888#64     | .r14 => 0x9999#64 | .r15 => 0xaaaa#64 | _ => 0#64
  initFlags := { zf := true, sf := true, of := true, cf := true }
  mem0      := writeU64 (fun a => input.getD (a - 0x00007fff20000000#64).toNat 0x55)
                 0x00007fff80000008#64 0x0000555500401234#64

private theorem highAddrTestLayout_valid_pre (p : Parser) (input : List UInt8) (hLen : input.length ≤ 4097) :
    ValidRelocatablePre (highAddrTestLayout input) input.length p.stack input := by
  have hStkLe : p.stack ≤ 256 := by cases p <;> decide
  have hStkGe : 48 ≤ p.stack := by cases p <;> decide
  have hStkMod : p.stack % 8 = 0 := by cases p <;> decide
  have hPow : 2 ^ 48 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hInAddr : (0x00007fff20000000#64 : BitVec 64).toNat = 0x00007fff20000000 :=
    bv64_toNat_of_lt 0x00007fff20000000 48 (by omega) (by decide)
  have hOutAddr : (0x00007fff10000000#64 : BitVec 64).toNat = 0x00007fff10000000 :=
    bv64_toNat_of_lt 0x00007fff10000000 48 (by omega) (by decide)
  have hRspAddr : (0x00007fff80000008#64 : BitVec 64).toNat = 0x00007fff80000008 :=
    bv64_toNat_of_lt 0x00007fff80000008 48 (by omega) (by decide)
  refine
    { inLenEq := rfl
      inLenBound := by omega
      stackMin := hStkGe
      stackMax := by omega
      stackAligned := hStkMod
      outNoWrap := by dsimp [highAddrTestLayout]; omega
      inNoWrap := by dsimp [highAddrTestLayout]; omega
      rspMin := by dsimp [highAddrTestLayout]; omega
      rspMax := by dsimp [highAddrTestLayout]; omega
      outInDisj := Or.inl (by dsimp [highAddrTestLayout]; omega)
      outStackDisj := Or.inl (by dsimp [highAddrTestLayout]; omega)
      inStackDisj := Or.inl (by dsimp [highAddrTestLayout]; omega)
      inputResident := fun i hi => by
        dsimp only [highAddrTestLayout]
        have hWrEq : writeU64 (fun a => input.getD (a - 0x00007fff20000000#64).toNat 0x55)
            0x00007fff80000008#64 0x0000555500401234#64 =
            writeMem64Le (fun a => input.getD (a - 0x00007fff20000000#64).toNat 0x55)
            0x00007fff80000008#64 0x0000555500401234#64 := (writeMem64Le_eq_writeU64 _ _ _).symm
        rw [hWrEq]
        rw [writeMem64Le_outside_nat _ _ _ _ (by rw [hRspAddr]; omega)
              (by rw [bv64_add_nat_toNat (by rw [hInAddr]; omega), hInAddr, hRspAddr]; omega)]
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp [List.getD, hi]
      retAddrStored := by
        dsimp only [highAddrTestLayout]
        have hWrEq : writeU64 (fun a => input.getD (a - 0x00007fff20000000#64).toNat 0x55)
            0x00007fff80000008#64 0x0000555500401234#64 =
            writeMem64Le (fun a => input.getD (a - 0x00007fff20000000#64).toNat 0x55)
            0x00007fff80000008#64 0x0000555500401234#64 := (writeMem64Le_eq_writeU64 _ _ _).symm
        have hRdEq : readU64 (writeMem64Le (fun a => input.getD (a - 0x00007fff20000000#64).toNat 0x55)
            0x00007fff80000008#64 0x0000555500401234#64) 0x00007fff80000008#64 =
            readMem64Le (writeMem64Le (fun a => input.getD (a - 0x00007fff20000000#64).toNat 0x55)
            0x00007fff80000008#64 0x0000555500401234#64) 0x00007fff80000008#64 := (readMem64Le_eq_readU64 _ _).symm
        rw [hWrEq, hRdEq, readMem64Le_writeMem64Le_eq] }

/-- High-64-bit-address non-vacuity witnesses for BOTH `http_symbolic_reloc_exec_universal`
    and `dns_symbolic_reloc_exec_universal` at `0x7fff10000000 / 0x7fff20000000 / 0x7fff80000008`
    with `0x55` canary fill and non-canonical initial callee-saved registers & flags. -/
theorem symbolic_reloc_high_addr_witnesses :
    (let input := http1OkReqBytes.map UInt8.ofNat
     let lay := highAddrTestLayout input
     ∃ (n : Nat) (sRFin : RALinkedState),
       ExecReloc .http (relocReadable lay input.length) (relocWritable lay) n
         (mkRelocInitState lay 1#64 input.length) sRFin ∧
       sRFin.halted = true ∧ sRFin.regs .rax = 0#64 ∧
       sRFin.retPc = lay.retAddr ∧ sRFin.regs .rsp = lay.rsp0 + 8#64 ∧
       memFramePreserved lay.mem0 sRFin.mem (writableRangesOf lay 256)) ∧
    (let input := dnsHeaderOnlyPkt.map UInt8.ofNat
     let lay := highAddrTestLayout input
     ∃ (n : Nat) (sRFin : RALinkedState),
       ExecReloc .dns (relocReadable lay input.length) (relocWritable lay) n
         (mkRelocInitState lay 1#64 input.length) sRFin ∧
       sRFin.halted = true ∧ sRFin.regs .rax = 0#64 ∧
       sRFin.retPc = lay.retAddr ∧ sRFin.regs .rsp = lay.rsp0 + 8#64 ∧
       memFramePreserved lay.mem0 sRFin.mem (writableRangesOf lay 160)) := by
  constructor
  · dsimp only
    have hPre := highAddrTestLayout_valid_pre .http (http1OkReqBytes.map UInt8.ofNat) (by decide)
    obtain ⟨n, _sC, sRFin, _, hExR, hh, hrax, _, _, hrsp, hret, _, _, hfr⟩ :=
      http_symbolic_reloc_exec_universal _ 1#64 _ (by decide) hPre
    have hSpec0 : BitVec.ofInt 64 (NobleParseFastByteProof.http1ReqParseSpec (1#64 : BitVec 64).toInt ((http1OkReqBytes.map UInt8.ofNat).map UInt8.toNat)) = 0#64 := by
      decide +kernel
    exact ⟨n, sRFin, hExR, hh, hrax.trans hSpec0, hret, hrsp, hfr⟩
  · dsimp only
    have hPre := highAddrTestLayout_valid_pre .dns (dnsHeaderOnlyPkt.map UInt8.ofNat) (by decide)
    obtain ⟨n, _sC, sRFin, _, hExR, hh, hrax, _, _, hrsp, hret, _, _, hfr⟩ :=
      dns_symbolic_reloc_exec_universal _ 1#64 _ (by decide) hPre
    have hSpec0 : BitVec.ofInt 64 (NobleParseFastByteProof.dnsWireParseSpec (1#64 : BitVec 64).toInt ((dnsHeaderOnlyPkt.map UInt8.ofNat).map UInt8.toNat)) = 0#64 := by
      decide +kernel
    exact ⟨n, sRFin, hExR, hh, hrax.trans hSpec0, hret, hrsp, hfr⟩

/-- **Non-Overlap / Aliasing Negative Control (`neg_aliased_out_in_corrupts_input_during_symbolic_step`)**:
    When a caller violates `ValidRelocatablePre.outInDisj` by aliasing `lay.outPtr = lay.inPtr = 0x500000`,
    executing `stepReloc` on `dnsShippedBytes`'s actual output-store instruction at PC `1106` (`48 89 07`:
    `mov [rdi], rax`, writing `rc = 0`) overwrites the caller's first input byte (`0x12 → 0x00`) at
    `lay.inPtr`, proving that disjointness (`outInDisj`) is strictly necessary for input isolation! -/
theorem neg_aliased_out_in_corrupts_input_during_symbolic_step :
    let aliasedPtr : BitVec 64 := 0x500000#64
    let aliasedLay : RelocatableLayout :=
      { outPtr := aliasedPtr, inPtr := aliasedPtr, rsp0 := 0x800000#64, retAddr := 0x900000#64
        initRegs := fun _ => 0#64, initFlags := { zf := false, cf := false, sf := false, of := false }
        mem0 := fun a => if a = aliasedPtr then 0x12 else 0 }
    let sBefore : RALinkedState :=
      { (mkRelocInitState aliasedLay 1#64 12) with
        regs := updateReg (updateReg (mkRelocInitState aliasedLay 1#64 12).regs .rdi aliasedPtr) .rax 0#64
        pc := 1106 }
    (¬ ValidRelocatablePre aliasedLay 12 160 (dnsHeaderOnlyPkt.map UInt8.ofNat)) ∧
    (∃ sAfter,
      stepReloc .dns (relocReadable aliasedLay 12) (relocWritable aliasedLay) sBefore = some sAfter ∧
      sBefore.mem aliasedLay.inPtr = 0x12 ∧
      sAfter.mem aliasedLay.inPtr = 0x00 ∧
      sAfter.mem aliasedLay.inPtr ≠ sBefore.mem aliasedLay.inPtr) := by
  dsimp only
  constructor
  · intro hPre
    have hDisj := hPre.outInDisj
    simp only [BitVec.toNat_ofNat] at hDisj
    omega
  · let lay : RelocatableLayout :=
      { outPtr := 0x500000#64, inPtr := 0x500000#64, rsp0 := 0x800000#64, retAddr := 0x900000#64
        initRegs := fun _ => 0#64, initFlags := { zf := false, cf := false, sf := false, of := false }
        mem0 := fun a => if a = 0x500000#64 then 0x12 else 0 }
    let sBefore : RALinkedState :=
      { (mkRelocInitState lay 1#64 12) with
        regs := updateReg (updateReg (mkRelocInitState lay 1#64 12).regs .rdi 0x500000#64) .rax 0#64
        pc := 1106 }
    let sAfter : RALinkedState :=
      { sBefore with mem := writeMem64Le sBefore.mem (0x500000#64 + 0#64) 0#64, pc := 1106 + 3 }
    have hStep : stepReloc .dns (relocReadable lay 12) (relocWritable lay) sBefore = some sAfter := by
      have hDec : decodeLinkedPrefix (Parser.dns.code.drop sBefore.pc) = none := by decide +kernel
      have hExt : decodeExtPrefix (Parser.dns.code.drop sBefore.pc) = some (.storeRdi 0#64 3) := by decide +kernel
      rw [stepReloc_of_decodeExt hDec hExt]
      unfold stepExtReloc; dsimp only [sBefore, sAfter]
      simp only [updateReg_ne _ _ (by decide : Gpr.rdi ≠ .rax), updateReg_eq]
      have hIn : inAnyRangeSpanB (0x500000#64 + 0#64) 8 [(0x500000#64, 32#64)] = true := by
        have h1 : inRangeSpanB (0x500000#64 + 0#64) 8 (0x500000#64, 32#64) = true := by
          rw [BitVec.add_zero]
          have h5 : (0x500000#64 : BitVec 64).toNat = 0x500000 :=
            bv64_toNat_of_lt 0x500000 24 (by omega) (by decide)
          apply inRangeSpanB_of_nat (by decide) (by decide) (by decide) (by rw [h5]; omega) (by rw [h5]; omega) (by rw [h5]; omega)
        change inRangeSpanB _ _ _ || false = true; rw [h1]; rfl
      simp only [relocWritable, outRangeOf, lay, hIn, ↓reduceIte]
    have hBef : sBefore.mem lay.inPtr = 0x12 := by simp [sBefore, mkRelocInitState, lay]
    have hAft : sAfter.mem lay.inPtr = 0x00 := by
      simp [sAfter, lay, writeMem64Le, NobleBaseDefs.writeU8Bv]
    refine ⟨sAfter, hStep, hBef, hAft, by rw [hBef, hAft]; decide⟩

end NobleFullParserSymbolicStepProof

#print axioms NobleFullParserSymbolicStepProof.extensionReloc_canonical_eq
#print axioms NobleFullParserSymbolicStepProof.stepReloc_canonical_eq
#print axioms NobleFullParserSymbolicStepProof.dns_reloc_tree_verified
#print axioms NobleFullParserSymbolicStepProof.http_reloc_tree_verified
#print axioms NobleFullParserSymbolicStepProof.exec_lifts_to_execReloc
#print axioms NobleFullParserSymbolicStepProof.all_parsers_symbolic_reloc_exec_universal
#print axioms NobleFullParserSymbolicStepProof.http_symbolic_reloc_exec_universal
#print axioms NobleFullParserSymbolicStepProof.dns_symbolic_reloc_exec_universal
#print axioms NobleFullParserSymbolicStepProof.symbolic_reloc_high_addr_witnesses
#print axioms NobleFullParserSymbolicStepProof.neg_aliased_out_in_corrupts_input_during_symbolic_step
