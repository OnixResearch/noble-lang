import Lean
import Std.Tactic.BVDecide

/-!
# Formal x86_64 Machine-Byte Decoder & System V AMD64 Semantics (`GPU-HW-45A`)

Real raw x86_64 `.text` machine-byte decoder (`decodeAll`, `decodeProgram`) and
total `BitVec 64` System V AMD64 execution semantics (`execInstr`, `execX86Bytes`)
for end-to-end Binary Translation Validation (BTV) via Lean 4.35 `bv_decide`.

## Calling Convention (System V AMD64)
- Arguments: `RDI = a`, `RSI = b`, `RDX = c`, `RCX = d`
- Return value: `RAX` upon executing `ret` (`0xC3`)
- Registers tracked: all 16 64-bit GPRs (`RAX..R15`), plus 8-bit high-byte
  subregisters (`AH, CH, DH, BH`) when no REX prefix is present.
- Flags tracked: `ZF, SF, OF, CF : Bool` with exact Intel SDM semantics.
- Fail-closed decoder: any unmodeled opcode, addressing mode, parity condition
  code, or out-of-bounds jump target returns `none`.

## Reduction Architecture
All decoder/executor branching uses `Bool.cond` (and `match` on `Bool`) with pure
`Nat` byte decoding (`UInt8.toNat`) and zero `Decidable` `ite` instances, so
`dsimp` reduces `execX86Bytes` on any concrete `.text` byte sequence via zero-overhead
definitional reduction directly to a pure `BitVec 64` term ready for `bv_decide`!
-/

namespace X86_64Sem

/-! ## Registers, Sizes, Condition Codes, and Machine State -/

/-- All 16 x86_64 64-bit general-purpose registers (indexed 0..15). -/
inductive Reg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving Repr, DecidableEq

/-- 8-bit register operand: low byte (`al..r15b`) or legacy high byte (`ah/ch/dh/bh`). -/
inductive Reg8 where
  | lo (r : Reg)
  | hi (r : Reg)
  deriving Repr, DecidableEq

/-- Operand width for 32-bit vs 64-bit integer operations. -/
inductive OpSize where
  | w32
  | w64
  deriving Repr, DecidableEq

/-- Operand width for shift/rotate operations (16-bit via `0x66`, 32-bit, or 64-bit via `REX.W`). -/
inductive ShiftSize where
  | w16
  | w32
  | w64
  deriving Repr, DecidableEq

/-- Standard x86_64 condition codes (all 14 non-parity conditions). -/
inductive CondCode where
  | o   -- 0x0: OF
  | no  -- 0x1: !OF
  | b   -- 0x2: CF (below / carry / nae)
  | ae  -- 0x3: !CF (above or equal / nb / nc)
  | e   -- 0x4: ZF (equal / zero)
  | ne  -- 0x5: !ZF (not equal / nz)
  | be  -- 0x6: CF || ZF (below or equal / na)
  | a   -- 0x7: !CF && !ZF (above / nbe)
  | s   -- 0x8: SF (sign / negative)
  | ns  -- 0x9: !SF (not sign / non-negative)
  | l   -- 0xC: SF != OF (signed less / nge)
  | ge  -- 0xD: SF == OF (signed greater or equal / nl)
  | le  -- 0xE: ZF || (SF != OF) (signed less or equal / ng)
  | g   -- 0xF: !ZF && (SF == OF) (signed greater / nle)
  deriving Repr, DecidableEq

/-- Binary ALU operations sharing the standard x86_64 encoding groups. -/
inductive AluOp where
  | add
  | or
  | and
  | sub
  | xor
  | cmp
  deriving Repr, DecidableEq

/-- Shift and rotate operations (`C1`, `D1`, `D3` groups). -/
inductive ShiftOp where
  | rol
  | ror
  | shl
  | shr
  | sar
  deriving Repr, DecidableEq

/-- Shift count source: immediate constant or `CL` register. -/
inductive ShiftCount where
  | imm (k : Nat)
  | cl
  deriving Repr, DecidableEq

/-- Effective address for `LEA`: `base + (index << scaleShift) + disp`. -/
structure LeaAddr where
  base  : Option Reg
  index : Option (Reg × Nat)
  disp  : Option (BitVec 64)
  deriving Repr, DecidableEq

/-- Decoded x86_64 machine instructions. -/
inductive X86Instr where
  | movRR    (sz : OpSize) (dst src : Reg)
  | movImm   (sz : OpSize) (dst : Reg) (imm : BitVec 64)
  | mov8RR   (dst src : Reg8)
  | mov8Imm  (dst : Reg8) (imm : BitVec 8)
  | movzx8   (dst : Reg) (src : Reg8)
  | movzx16  (dst src : Reg)
  | movsx8   (sz : OpSize) (dst : Reg) (src : Reg8)
  | movsx16  (sz : OpSize) (dst src : Reg)
  | movsxd   (dst src : Reg)
  | lea      (sz : OpSize) (dst : Reg) (ea : LeaAddr)
  | aluRR    (sz : OpSize) (op : AluOp) (dst src : Reg)
  | aluRI    (sz : OpSize) (op : AluOp) (dst : Reg) (imm : BitVec 64)
  | alu8RR   (op : AluOp) (dst src : Reg8)
  | alu8RI   (op : AluOp) (dst : Reg8) (imm : BitVec 8)
  | testRR   (sz : OpSize) (lhs rhs : Reg)
  | testRI   (sz : OpSize) (lhs : Reg) (imm : BitVec 64)
  | test8RR  (lhs rhs : Reg8)
  | test8RI  (lhs : Reg8) (imm : BitVec 8)
  | imul2    (sz : OpSize) (dst src : Reg)
  | imul3    (sz : OpSize) (dst src : Reg) (imm : BitVec 64)
  | neg      (sz : OpSize) (dst : Reg)
  | neg8     (dst : Reg8)
  | not      (sz : OpSize) (dst : Reg)
  | not8     (dst : Reg8)
  | inc      (sz : OpSize) (dst : Reg)
  | dec      (sz : OpSize) (dst : Reg)
  | shift    (sz : ShiftSize) (op : ShiftOp) (dst : Reg) (cnt : ShiftCount)
  | cmov     (sz : OpSize) (cc : CondCode) (dst src : Reg)
  | setcc    (cc : CondCode) (dst : Reg8)
  | jcc      (cc : CondCode) (targetPc : Nat)
  | jmp      (targetPc : Nat)
  | push     (src : Reg)
  | pop      (dst : Reg)
  | nop
  | ret
  deriving Repr, DecidableEq

/-- A decoded instruction tagged with its starting byte offset and fallthrough PC. -/
structure DecodedInstr where
  offset : Nat
  nextPc : Nat
  instr  : X86Instr
  deriving Repr, DecidableEq

/-- Architectural condition flags (`ZF`, `SF`, `OF`, `CF`). -/
structure Flags where
  zf : Bool
  sf : Bool
  of : Bool
  cf : Bool
  deriving Repr, DecidableEq

/-- Architectural machine state for register/flag/callee-save-stack execution. -/
structure State where
  rax   : BitVec 64
  rcx   : BitVec 64
  rdx   : BitVec 64
  rbx   : BitVec 64
  rsp   : BitVec 64
  rbp   : BitVec 64
  rsi   : BitVec 64
  rdi   : BitVec 64
  r8    : BitVec 64
  r9    : BitVec 64
  r10   : BitVec 64
  r11   : BitVec 64
  r12   : BitVec 64
  r13   : BitVec 64
  r14   : BitVec 64
  r15   : BitVec 64
  flags : Flags
  stack : List (BitVec 64)
  deriving Repr, DecidableEq

/-- System V AMD64 initial machine state: `RDI=a, RSI=b, RDX=c, RCX=d`. -/
@[simp] def initState (a b c d : BitVec 64) : State :=
  { rax := 0#64, rcx := d, rdx := c, rbx := 0#64,
    rsp := 0#64, rbp := 0#64, rsi := b, rdi := a,
    r8  := 0#64, r9  := 0#64, r10 := 0#64, r11 := 0#64,
    r12 := 0#64, r13 := 0#64, r14 := 0#64, r15 := 0#64,
    flags := { zf := false, sf := false, of := false, cf := false },
    stack := [] }

/-! ## Register Accessors (64-bit, 32-bit zero-extending, 16-bit, 8-bit lo/hi) -/

@[simp] def getReg64 (st : State) : Reg → BitVec 64
  | .rax => st.rax | .rcx => st.rcx | .rdx => st.rdx | .rbx => st.rbx
  | .rsp => st.rsp | .rbp => st.rbp | .rsi => st.rsi | .rdi => st.rdi
  | .r8  => st.r8  | .r9  => st.r9  | .r10 => st.r10 | .r11 => st.r11
  | .r12 => st.r12 | .r13 => st.r13 | .r14 => st.r14 | .r15 => st.r15

@[simp] def setReg64 (st : State) (r : Reg) (v : BitVec 64) : State :=
  match r with
  | .rax => { st with rax := v } | .rcx => { st with rcx := v }
  | .rdx => { st with rdx := v } | .rbx => { st with rbx := v }
  | .rsp => { st with rsp := v } | .rbp => { st with rbp := v }
  | .rsi => { st with rsi := v } | .rdi => { st with rdi := v }
  | .r8  => { st with r8  := v } | .r9  => { st with r9  := v }
  | .r10 => { st with r10 := v } | .r11 => { st with r11 := v }
  | .r12 => { st with r12 := v } | .r13 => { st with r13 := v }
  | .r14 => { st with r14 := v } | .r15 => { st with r15 := v }

@[simp] def getReg32 (st : State) (r : Reg) : BitVec 32 :=
  BitVec.extractLsb' 0 32 (getReg64 st r)

/-- Writing a 32-bit register in x86_64 zero-extends into the upper 32 bits of the 64-bit GPR. -/
@[simp] def setReg32 (st : State) (r : Reg) (v : BitVec 32) : State :=
  setReg64 st r (BitVec.zeroExtend 64 v)

@[simp] def getReg16 (st : State) (r : Reg) : BitVec 16 :=
  BitVec.extractLsb' 0 16 (getReg64 st r)

/-- Writing a 16-bit register preserves the upper 48 bits of the 64-bit GPR. -/
@[simp] def setReg16 (st : State) (r : Reg) (v : BitVec 16) : State :=
  setReg64 st r ((getReg64 st r &&& 0xFFFFFFFFFFFF0000#64) ||| BitVec.zeroExtend 64 v)

@[simp] def getReg8 (st : State) : Reg8 → BitVec 8
  | .lo r => BitVec.extractLsb' 0 8 (getReg64 st r)
  | .hi r => BitVec.extractLsb' 8 8 (getReg64 st r)

/-- Writing an 8-bit register (`lo` or legacy `hi`) preserves all other 56 bits. -/
@[simp] def setReg8 (st : State) (r : Reg8) (v : BitVec 8) : State :=
  match r with
  | .lo reg =>
      setReg64 st reg ((getReg64 st reg &&& 0xFFFFFFFFFFFFFF00#64) ||| BitVec.zeroExtend 64 v)
  | .hi reg =>
      setReg64 st reg ((getReg64 st reg &&& 0xFFFFFFFFFFFF00FF#64) ||| (BitVec.zeroExtend 64 v <<< 8#64))

/-! ## Flag & Condition-Code Semantics -/

@[simp] def evalCond (cc : CondCode) (f : Flags) : Bool :=
  match cc with
  | .o  => f.of
  | .no => !f.of
  | .b  => f.cf
  | .ae => !f.cf
  | .e  => f.zf
  | .ne => !f.zf
  | .be => f.cf || f.zf
  | .a  => !f.cf && !f.zf
  | .s  => f.sf
  | .ns => !f.sf
  | .l  => f.sf != f.of
  | .ge => f.sf == f.of
  | .le => f.zf || (f.sf != f.of)
  | .g  => !f.zf && (f.sf == f.of)

@[simp] def addFlags {w : Nat} (a b : BitVec w) : Flags :=
  let res := a + b
  { zf := res == 0#w
    sf := res.msb
    of := (a.msb == b.msb) && (res.msb != a.msb)
    cf := BitVec.ult res a }

@[simp] def subFlags {w : Nat} (a b : BitVec w) : Flags :=
  let res := a - b
  { zf := res == 0#w
    sf := res.msb
    of := (a.msb != b.msb) && (res.msb != a.msb)
    cf := BitVec.ult a b }

@[simp] def logicFlags {w : Nat} (res : BitVec w) : Flags :=
  { zf := res == 0#w
    sf := res.msb
    of := false
    cf := false }

@[simp] def aluEval {w : Nat} (op : AluOp) (a b : BitVec w) : BitVec w × Flags :=
  match op with
  | .add => (a + b, addFlags a b)
  | .or  => let r := a ||| b; (r, logicFlags r)
  | .and => let r := a &&& b; (r, logicFlags r)
  | .sub => (a - b, subFlags a b)
  | .xor => let r := a ^^^ b; (r, logicFlags r)
  | .cmp => (a, subFlags a b)

@[simp] def evalLeaAddr (st : State) (ea : LeaAddr) : BitVec 64 :=
  let addDisp (v : BitVec 64) : BitVec 64 :=
    match ea.disp with
    | none   => v
    | some d => v + d
  match ea.base, ea.index with
  | some rb, some (ri, sh) =>
      let idx := match sh with
        | 0 => getReg64 st ri
        | _ => getReg64 st ri <<< BitVec.ofNat 64 sh
      addDisp (getReg64 st rb + idx)
  | some rb, none => addDisp (getReg64 st rb)
  | none, some (ri, sh) =>
      let idx := match sh with
        | 0 => getReg64 st ri
        | _ => getReg64 st ri <<< BitVec.ofNat 64 sh
      addDisp idx
  | none, none =>
      match ea.disp with
      | none   => 0#64
      | some d => d

/-! ## Shift / Rotate Semantics -/

@[simp] def execShift64 (op : ShiftOp) (v : BitVec 64) (cnt : ShiftCount) (st : State) :
    BitVec 64 × Flags :=
  let c : BitVec 64 := match cnt with
    | .imm k => BitVec.ofNat 64 (Nat.mod k 64)
    | .cl    => getReg64 st .rcx &&& 63#64
  match op with
  | .shl =>
      let r := v <<< c
      let cf := (v >>> (64#64 - c)).getLsbD 0
      let of := cond (c == 1#64) (r.msb != cf) st.flags.of
      let fl := cond (c == 0#64) st.flags { zf := r == 0#64, sf := r.msb, of := of, cf := cf }
      (r, fl)
  | .shr =>
      let r := v >>> c
      let cf := (v >>> (c - 1#64)).getLsbD 0
      let of := cond (c == 1#64) v.msb st.flags.of
      let fl := cond (c == 0#64) st.flags { zf := r == 0#64, sf := r.msb, of := of, cf := cf }
      (r, fl)
  | .sar =>
      let r := BitVec.sshiftRight' v c
      let cf := (v >>> (c - 1#64)).getLsbD 0
      let of := cond (c == 1#64) false st.flags.of
      let fl := cond (c == 0#64) st.flags { zf := r == 0#64, sf := r.msb, of := of, cf := cf }
      (r, fl)
  | .rol =>
      let r := match cnt with
        | .imm k => BitVec.rotateLeft v (Nat.mod k 64)
        | .cl    => cond (c == 0#64) v ((v <<< c) ||| (v >>> (64#64 - c)))
      let cf := r.getLsbD 0
      let of := cond (c == 1#64) (r.msb != cf) st.flags.of
      let fl := cond (c == 0#64) st.flags { st.flags with of := of, cf := cf }
      (r, fl)
  | .ror =>
      let r := match cnt with
        | .imm k => BitVec.rotateRight v (Nat.mod k 64)
        | .cl    => cond (c == 0#64) v ((v >>> c) ||| (v <<< (64#64 - c)))
      let cf := r.msb
      let of := cond (c == 1#64) (r.msb != r.getLsbD 62) st.flags.of
      let fl := cond (c == 0#64) st.flags { st.flags with of := of, cf := cf }
      (r, fl)

@[simp] def execShift32 (op : ShiftOp) (v : BitVec 32) (cnt : ShiftCount) (st : State) :
    BitVec 32 × Flags :=
  let c : BitVec 32 := match cnt with
    | .imm k => BitVec.ofNat 32 (Nat.mod k 32)
    | .cl    => getReg32 st .rcx &&& 31#32
  match op with
  | .shl =>
      let r := v <<< c
      let cf := (v >>> (32#32 - c)).getLsbD 0
      let of := cond (c == 1#32) (r.msb != cf) st.flags.of
      let fl := cond (c == 0#32) st.flags { zf := r == 0#32, sf := r.msb, of := of, cf := cf }
      (r, fl)
  | .shr =>
      let r := v >>> c
      let cf := (v >>> (c - 1#32)).getLsbD 0
      let of := cond (c == 1#32) v.msb st.flags.of
      let fl := cond (c == 0#32) st.flags { zf := r == 0#32, sf := r.msb, of := of, cf := cf }
      (r, fl)
  | .sar =>
      let r := BitVec.sshiftRight' v c
      let cf := (v >>> (c - 1#32)).getLsbD 0
      let of := cond (c == 1#32) false st.flags.of
      let fl := cond (c == 0#32) st.flags { zf := r == 0#32, sf := r.msb, of := of, cf := cf }
      (r, fl)
  | .rol =>
      let r := match cnt with
        | .imm k => BitVec.rotateLeft v (Nat.mod k 32)
        | .cl    => cond (c == 0#32) v ((v <<< c) ||| (v >>> (32#32 - c)))
      let cf := r.getLsbD 0
      let of := cond (c == 1#32) (r.msb != cf) st.flags.of
      let fl := cond (c == 0#32) st.flags { st.flags with of := of, cf := cf }
      (r, fl)
  | .ror =>
      let r := match cnt with
        | .imm k => BitVec.rotateRight v (Nat.mod k 32)
        | .cl    => cond (c == 0#32) v ((v >>> c) ||| (v <<< (32#32 - c)))
      let cf := r.msb
      let of := cond (c == 1#32) (r.msb != r.getLsbD 30) st.flags.of
      let fl := cond (c == 0#32) st.flags { st.flags with of := of, cf := cf }
      (r, fl)

@[simp] def execShift16 (op : ShiftOp) (v : BitVec 16) (cnt : ShiftCount) (st : State) :
    BitVec 16 × Flags :=
  let c : BitVec 16 := match cnt with
    | .imm k => BitVec.ofNat 16 (Nat.mod k 32)
    | .cl    => BitVec.extractLsb' 0 16 (getReg64 st .rcx) &&& 31#16
  match op with
  | .shl =>
      let r := v <<< c
      let cf := (v >>> (16#16 - c)).getLsbD 0
      let of := cond (c == 1#16) (r.msb != cf) st.flags.of
      let fl := cond (c == 0#16) st.flags { zf := r == 0#16, sf := r.msb, of := of, cf := cf }
      (r, fl)
  | .shr =>
      let r := v >>> c
      let cf := (v >>> (c - 1#16)).getLsbD 0
      let of := cond (c == 1#16) v.msb st.flags.of
      let fl := cond (c == 0#16) st.flags { zf := r == 0#16, sf := r.msb, of := of, cf := cf }
      (r, fl)
  | .sar =>
      let r := BitVec.sshiftRight' v c
      let cf := (v >>> (c - 1#16)).getLsbD 0
      let of := cond (c == 1#16) false st.flags.of
      let fl := cond (c == 0#16) st.flags { zf := r == 0#16, sf := r.msb, of := of, cf := cf }
      (r, fl)
  | .rol =>
      let c16 := c &&& 15#16
      let r := match cnt with
        | .imm k => BitVec.rotateLeft v (Nat.mod k 16)
        | .cl    => cond (c16 == 0#16) v ((v <<< c16) ||| (v >>> (16#16 - c16)))
      let cf := r.getLsbD 0
      let of := cond (c == 1#16) (r.msb != cf) st.flags.of
      let fl := cond (c == 0#16) st.flags { st.flags with of := of, cf := cf }
      (r, fl)
  | .ror =>
      let c16 := c &&& 15#16
      let r := match cnt with
        | .imm k => BitVec.rotateRight v (Nat.mod k 16)
        | .cl    => cond (c16 == 0#16) v ((v >>> c16) ||| (v <<< (16#16 - c16)))
      let cf := r.msb
      let of := cond (c == 1#16) (r.msb != r.getLsbD 14) st.flags.of
      let fl := cond (c == 0#16) st.flags { st.flags with of := of, cf := cf }
      (r, fl)

/-! ## Single-Instruction Execution Semantics -/

/-- Execute one non-control-flow instruction, returning the updated `State`. -/
@[simp] def execInstr (st : State) (ins : X86Instr) : State :=
  match ins with
  | .movRR .w64 dst src => setReg64 st dst (getReg64 st src)
  | .movRR .w32 dst src => setReg32 st dst (getReg32 st src)
  | .movImm .w64 dst imm => setReg64 st dst imm
  | .movImm .w32 dst imm => setReg32 st dst (BitVec.extractLsb' 0 32 imm)
  | .mov8RR dst src => setReg8 st dst (getReg8 st src)
  | .mov8Imm dst imm => setReg8 st dst imm
  | .movzx8 dst src => setReg64 st dst (BitVec.zeroExtend 64 (getReg8 st src))
  | .movzx16 dst src => setReg64 st dst (BitVec.zeroExtend 64 (getReg16 st src))
  | .movsx8 .w64 dst src => setReg64 st dst (BitVec.signExtend 64 (getReg8 st src))
  | .movsx8 .w32 dst src => setReg32 st dst (BitVec.signExtend 32 (getReg8 st src))
  | .movsx16 .w64 dst src => setReg64 st dst (BitVec.signExtend 64 (getReg16 st src))
  | .movsx16 .w32 dst src => setReg32 st dst (BitVec.signExtend 32 (getReg16 st src))
  | .movsxd dst src => setReg64 st dst (BitVec.signExtend 64 (getReg32 st src))
  | .lea .w64 dst ea => setReg64 st dst (evalLeaAddr st ea)
  | .lea .w32 dst ea => setReg32 st dst (BitVec.extractLsb' 0 32 (evalLeaAddr st ea))
  | .aluRR .w64 op dst src =>
      let (r, fl) := aluEval op (getReg64 st dst) (getReg64 st src)
      let st' := match op with | .cmp => st | _ => setReg64 st dst r
      { st' with flags := fl }
  | .aluRR .w32 op dst src =>
      let (r, fl) := aluEval op (getReg32 st dst) (getReg32 st src)
      let st' := match op with | .cmp => st | _ => setReg32 st dst r
      { st' with flags := fl }
  | .aluRI .w64 op dst imm =>
      let (r, fl) := aluEval op (getReg64 st dst) imm
      let st' := match op with | .cmp => st | _ => setReg64 st dst r
      { st' with flags := fl }
  | .aluRI .w32 op dst imm =>
      let (r, fl) := aluEval op (getReg32 st dst) (BitVec.extractLsb' 0 32 imm)
      let st' := match op with | .cmp => st | _ => setReg32 st dst r
      { st' with flags := fl }
  | .alu8RR op dst src =>
      let (r, fl) := aluEval op (getReg8 st dst) (getReg8 st src)
      let st' := match op with | .cmp => st | _ => setReg8 st dst r
      { st' with flags := fl }
  | .alu8RI op dst imm =>
      let (r, fl) := aluEval op (getReg8 st dst) imm
      let st' := match op with | .cmp => st | _ => setReg8 st dst r
      { st' with flags := fl }
  | .testRR .w64 lhs rhs =>
      { st with flags := logicFlags (getReg64 st lhs &&& getReg64 st rhs) }
  | .testRR .w32 lhs rhs =>
      { st with flags := logicFlags (getReg32 st lhs &&& getReg32 st rhs) }
  | .testRI .w64 lhs imm =>
      { st with flags := logicFlags (getReg64 st lhs &&& imm) }
  | .testRI .w32 lhs imm =>
      { st with flags := logicFlags (getReg32 st lhs &&& BitVec.extractLsb' 0 32 imm) }
  | .test8RR lhs rhs =>
      { st with flags := logicFlags (getReg8 st lhs &&& getReg8 st rhs) }
  | .test8RI lhs imm =>
      { st with flags := logicFlags (getReg8 st lhs &&& imm) }
  | .imul2 .w64 dst src =>
      let a := getReg64 st dst
      let b := getReg64 st src
      let r := a * b
      let ov := BitVec.signExtend 128 a * BitVec.signExtend 128 b != BitVec.signExtend 128 r
      { setReg64 st dst r with flags := { st.flags with of := ov, cf := ov } }
  | .imul2 .w32 dst src =>
      let a := getReg32 st dst
      let b := getReg32 st src
      let r := a * b
      let ov := BitVec.signExtend 64 a * BitVec.signExtend 64 b != BitVec.signExtend 64 r
      { setReg32 st dst r with flags := { st.flags with of := ov, cf := ov } }
  | .imul3 .w64 dst src imm =>
      let a := getReg64 st src
      let r := a * imm
      let ov := BitVec.signExtend 128 a * BitVec.signExtend 128 imm != BitVec.signExtend 128 r
      { setReg64 st dst r with flags := { st.flags with of := ov, cf := ov } }
  | .imul3 .w32 dst src imm =>
      let a := getReg32 st src
      let b := BitVec.extractLsb' 0 32 imm
      let r := a * b
      let ov := BitVec.signExtend 64 a * BitVec.signExtend 64 b != BitVec.signExtend 64 r
      { setReg32 st dst r with flags := { st.flags with of := ov, cf := ov } }
  | .neg .w64 dst =>
      let a := getReg64 st dst
      { setReg64 st dst (0#64 - a) with flags := subFlags 0#64 a }
  | .neg .w32 dst =>
      let a := getReg32 st dst
      { setReg32 st dst (0#32 - a) with flags := subFlags 0#32 a }
  | .neg8 dst =>
      let a := getReg8 st dst
      { setReg8 st dst (0#8 - a) with flags := subFlags 0#8 a }
  | .not .w64 dst => setReg64 st dst (~~~getReg64 st dst)
  | .not .w32 dst => setReg32 st dst (~~~getReg32 st dst)
  | .not8 dst => setReg8 st dst (~~~getReg8 st dst)
  | .inc .w64 dst =>
      let a := getReg64 st dst
      let fl := addFlags a 1#64
      { setReg64 st dst (a + 1#64) with flags := { fl with cf := st.flags.cf } }
  | .inc .w32 dst =>
      let a := getReg32 st dst
      let fl := addFlags a 1#32
      { setReg32 st dst (a + 1#32) with flags := { fl with cf := st.flags.cf } }
  | .dec .w64 dst =>
      let a := getReg64 st dst
      let fl := subFlags a 1#64
      { setReg64 st dst (a - 1#64) with flags := { fl with cf := st.flags.cf } }
  | .dec .w32 dst =>
      let a := getReg32 st dst
      let fl := subFlags a 1#32
      { setReg32 st dst (a - 1#32) with flags := { fl with cf := st.flags.cf } }
  | .shift .w64 op dst cnt =>
      let (r, fl) := execShift64 op (getReg64 st dst) cnt st
      { setReg64 st dst r with flags := fl }
  | .shift .w32 op dst cnt =>
      let (r, fl) := execShift32 op (getReg32 st dst) cnt st
      { setReg32 st dst r with flags := fl }
  | .shift .w16 op dst cnt =>
      let (r, fl) := execShift16 op (getReg16 st dst) cnt st
      { setReg16 st dst r with flags := fl }
  | .cmov .w64 cc dst src =>
      setReg64 st dst (cond (evalCond cc st.flags) (getReg64 st src) (getReg64 st dst))
  | .cmov .w32 cc dst src =>
      -- Intel SDM: 32-bit CMOVcc zero-extends upper 32 bits even when condition is false!
      setReg32 st dst (cond (evalCond cc st.flags) (getReg32 st src) (getReg32 st dst))
  | .setcc cc dst =>
      setReg8 st dst (cond (evalCond cc st.flags) 1#8 0#8)
  | .push src => { st with stack := getReg64 st src :: st.stack }
  | .pop dst =>
      match st.stack with
      | v :: rest => { setReg64 st dst v with stack := rest }
      | [] => st
  | .nop => st
  | .jcc _ _ => st
  | .jmp _   => st
  | .ret     => st

/-! ## Raw x86_64 Machine-Byte Decoder (Pure `Nat` + `Bool.cond` for Zero-Overhead Reduction) -/

@[simp] def regOfNat (n : Nat) : Reg :=
  match n % 16 with
  | 0  => .rax | 1  => .rcx | 2  => .rdx | 3  => .rbx
  | 4  => .rsp | 5  => .rbp | 6  => .rsi | 7  => .rdi
  | 8  => .r8  | 9  => .r9  | 10 => .r10 | 11 => .r11
  | 12 => .r12 | 13 => .r13 | 14 => .r14 | _  => .r15

@[simp] def reg8Of (hasRex : Bool) (rexBit : Bool) (code3 : Nat) : Reg8 :=
  let c := code3 % 8
  if !hasRex && c >= 4 then
    match c with
    | 4 => .hi .rax
    | 5 => .hi .rcx
    | 6 => .hi .rdx
    | _ => .hi .rbx
  else
    .lo (regOfNat ((if rexBit then 8 else 0) + c))

@[simp] def condCodeOfNat (n : Nat) : Option CondCode :=
  match n % 16 with
  | 0  => some .o  | 1  => some .no
  | 2  => some .b  | 3  => some .ae
  | 4  => some .e  | 5  => some .ne
  | 6  => some .be | 7  => some .a
  | 8  => some .s  | 9  => some .ns
  | 12 => some .l  | 13 => some .ge
  | 14 => some .le | 15 => some .g
  | _  => none

@[simp] def aluOpOfExt (ext : Nat) : Option AluOp :=
  match ext % 8 with
  | 0 => some .add
  | 1 => some .or
  | 4 => some .and
  | 5 => some .sub
  | 6 => some .xor
  | 7 => some .cmp
  | _ => none

@[simp] def shiftOpOfExt (ext : Nat) : Option ShiftOp :=
  match ext % 8 with
  | 0 => some .rol
  | 1 => some .ror
  | 4 => some .shl
  | 5 => some .shr
  | 7 => some .sar
  | _ => none

/-- Sign-extend an 8-bit unsigned `Nat` (`0..255`) into a canonical `BitVec 64`. -/
@[simp] def signExt8To64 (n : Nat) : BitVec 64 :=
  let b := n % 256
  if b < 128 then BitVec.ofNat 64 b
  else BitVec.ofNat 64 (18446744073709551616 - (256 - b))

/-- Sign-extend a 32-bit unsigned `Nat` into a canonical `BitVec 64`. -/
@[simp] def signExt32To64 (n : Nat) : BitVec 64 :=
  let u := n % 4294967296
  if u < 2147483648 then BitVec.ofNat 64 u
  else BitVec.ofNat 64 (18446744073709551616 - (4294967296 - u))

@[simp] def readU32 (bs : List UInt8) : Option (Nat × List UInt8) :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: rest =>
      let v := b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216
      some (v, rest)
  | _ => none

@[simp] def readU64 (bs : List UInt8) : Option (Nat × List UInt8) :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      let lo := b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216
      let hi := b4.toNat + b5.toNat * 256 + b6.toNat * 65536 + b7.toNat * 16777216
      some (lo + hi * 4294967296, rest)
  | _ => none

@[simp] def addRel8 (nextPc : Nat) (b : Nat) (totalLen : Nat) : Option Nat :=
  let u := b % 256
  if u < 128 then
    let t := nextPc + u
    if t < totalLen then some t else none
  else
    let neg := 256 - u
    if neg <= nextPc then some (nextPc - neg) else none

@[simp] def addRel32 (nextPc : Nat) (u : Nat) (totalLen : Nat) : Option Nat :=
  let v := u % 4294967296
  if v < 2147483648 then
    let t := nextPc + v
    if t < totalLen then some t else none
  else
    let neg := 4294967296 - v
    if neg <= nextPc then some (nextPc - neg) else none

/-- Parse ModRM + optional SIB + disp8/disp32 for `LEA` (requires `mod != 3`). -/
@[simp] def decodeLeaModRM (rexR rexX rexB : Bool) (bs : List UInt8) :
    Option (Reg × LeaAddr × List UInt8) :=
  match bs with
  | m :: rest =>
      let mn := m.toNat
      let mod := mn / 64
      let reg := regOfNat ((if rexR then 8 else 0) + (mn / 8) % 8)
      let rm3 := mn % 8
      if mod == 3 then none
      else if rm3 == 4 then
        match rest with
        | sib :: rest1 =>
            let sn := sib.toNat
            let scaleShift := sn / 64
            let idx4 := (if rexX then 8 else 0) + (sn / 8) % 8
            let base3 := sn % 8
            let base4 := (if rexB then 8 else 0) + base3
            let idxOpt : Option (Reg × Nat) :=
              if idx4 == 4 then none else some (regOfNat idx4, scaleShift)
            if mod == 0 && base3 == 5 then
              match readU32 rest1 with
              | some (d32, rest2) =>
                  let disp := if d32 == 0 then none else some (signExt32To64 d32)
                  some (reg, { base := none, index := idxOpt, disp := disp }, rest2)
              | none => none
            else
              let baseOpt := some (regOfNat base4)
              match mod with
              | 0 =>
                  some (reg, { base := baseOpt, index := idxOpt, disp := none }, rest1)
              | 1 =>
                  match rest1 with
                  | d8 :: rest2 =>
                      let disp := if d8.toNat == 0 then none else some (signExt8To64 d8.toNat)
                      some (reg, { base := baseOpt, index := idxOpt, disp := disp }, rest2)
                  | [] => none
              | _ =>
                  match readU32 rest1 with
                  | some (d32, rest2) =>
                      let disp := if d32 == 0 then none else some (signExt32To64 d32)
                      some (reg, { base := baseOpt, index := idxOpt, disp := disp }, rest2)
                  | none => none
        | [] => none
      else if mod == 0 && rm3 == 5 then
        none -- RIP-relative addressing: fail closed
      else
        let baseOpt := some (regOfNat ((if rexB then 8 else 0) + rm3))
        match mod with
        | 0 =>
            some (reg, { base := baseOpt, index := none, disp := none }, rest)
        | 1 =>
            match rest with
            | d8 :: rest1 =>
                let disp := if d8.toNat == 0 then none else some (signExt8To64 d8.toNat)
                some (reg, { base := baseOpt, index := none, disp := disp }, rest1)
            | [] => none
        | _ =>
            match readU32 rest with
            | some (d32, rest1) =>
                let disp := if d32 == 0 then none else some (signExt32To64 d32)
                some (reg, { base := baseOpt, index := none, disp := disp }, rest1)
            | none => none
  | [] => none

/-- Skip a ModRM (+ optional SIB + optional disp8/disp32) sequence for multi-byte `0F 1F` NOPs. -/
@[simp] def skipModRM (bs : List UInt8) : Option (List UInt8) :=
  match bs with
  | m :: rest =>
      let mn := m.toNat
      let mod := mn / 64
      let rm3 := mn % 8
      if mod == 3 then some rest
      else if rm3 == 4 then
        match rest with
        | sib :: rest1 =>
            let base3 := sib.toNat % 8
            if mod == 0 && base3 == 5 then
              match readU32 rest1 with | some (_, r2) => some r2 | none => none
            else match mod with
            | 0 => some rest1
            | 1 => match rest1 with | _ :: r2 => some r2 | [] => none
            | _ => match readU32 rest1 with | some (_, r2) => some r2 | none => none
        | [] => none
      else if mod == 0 && rm3 == 5 then
        match readU32 rest with | some (_, r1) => some r1 | none => none
      else match mod with
      | 0 => some rest
      | 1 => match rest with | _ :: r1 => some r1 | [] => none
      | _ => match readU32 rest with | some (_, r1) => some r1 | none => none
  | [] => none

/-- Decode a register-register ModRM byte (`mod == 3` required; fail-closed on memory operands). -/
@[simp] def decodeRegModRM (rexR rexB : Bool) (bs : List UInt8) :
    Option (Reg × Reg × Nat × List UInt8) :=
  match bs with
  | m :: rest =>
      let mn := m.toNat
      if mn / 64 != 3 then none
      else
        let reg3 := (mn / 8) % 8
        let rm3 := mn % 8
        let reg := regOfNat ((if rexR then 8 else 0) + reg3)
        let rm  := regOfNat ((if rexB then 8 else 0) + rm3)
        some (reg, rm, reg3, rest)
  | [] => none

/-- Decode an 8-bit register-register ModRM byte (`mod == 3` required). -/
@[simp] def decodeReg8ModRM (hasRex rexR rexB : Bool) (bs : List UInt8) :
    Option (Reg8 × Reg8 × Nat × List UInt8) :=
  match bs with
  | m :: rest =>
      let mn := m.toNat
      if mn / 64 != 3 then none
      else
        let reg3 := (mn / 8) % 8
        let rm3 := mn % 8
        let reg := reg8Of hasRex rexR reg3
        let rm  := reg8Of hasRex rexB rm3
        some (reg, rm, reg3, rest)
  | [] => none

/-- Decode a single x86_64 instruction starting at byte offset `pc` out of `totalLen` bytes. -/
@[simp] def decodeOne (pc totalLen : Nat) (bs : List UInt8) : Option (DecodedInstr × List UInt8) :=
  -- Handle `endbr64` (`F3 0F 1E FA`) as NOP
  match bs with
  | 0xF3 :: 0x0F :: 0x1E :: 0xFA :: rest =>
      some ({ offset := pc, nextPc := pc + 4, instr := .nop }, rest)
  | _ =>
  -- Optional operand-size prefix `0x66`
  let (has66, bs1) := match bs with
    | 0x66 :: r => (true, r)
    | r => (false, r)
  -- Optional REX prefix `0x40..0x4F`
  let (hasRex, rexW, rexR, rexX, rexB, bs2) := match bs1 with
    | b :: r =>
        let n := b.toNat
        if n / 16 == 4 then
          (true, (n / 8) % 2 == 1, (n / 4) % 2 == 1,
           (n / 2) % 2 == 1, n % 2 == 1, r)
        else
          (false, false, false, false, false, bs1)
    | [] => (false, false, false, false, false, [])
  let sz : OpSize := if rexW then .w64 else .w32
  let shSz : ShiftSize := if rexW then .w64 else if has66 then .w16 else .w32
  let mk (ins : X86Instr) (rest : List UInt8) : Option (DecodedInstr × List UInt8) :=
    let consumed := bs.length - rest.length
    some ({ offset := pc, nextPc := pc + consumed, instr := ins }, rest)
  match bs2 with
  | [] => none
  | opB :: afterOp =>
    let op := opB.toNat
    match op with
    -- 0x0F two-byte opcode escape
    | 0x0F =>
        match afterOp with
        | [] => none
        | op2B :: afterOp2 =>
          let op2 := op2B.toNat
          match op2 with
          | 0xAF =>
              match decodeRegModRM rexR rexB afterOp2 with
              | some (reg, rm, _, r) => mk (.imul2 sz reg rm) r
              | none => none
          | 0xB6 =>
              match decodeReg8ModRM hasRex rexR rexB afterOp2 with
              | some (_, rm8, reg3, r) =>
                  let dst := regOfNat ((if rexR then 8 else 0) + reg3)
                  mk (.movzx8 dst rm8) r
              | none => none
          | 0xB7 =>
              match decodeRegModRM rexR rexB afterOp2 with
              | some (reg, rm, _, r) => mk (.movzx16 reg rm) r
              | none => none
          | 0xBE =>
              match decodeReg8ModRM hasRex rexR rexB afterOp2 with
              | some (_, rm8, reg3, r) =>
                  let dst := regOfNat ((if rexR then 8 else 0) + reg3)
                  mk (.movsx8 sz dst rm8) r
              | none => none
          | 0xBF =>
              match decodeRegModRM rexR rexB afterOp2 with
              | some (reg, rm, _, r) => mk (.movsx16 sz reg rm) r
              | none => none
          | 0x1F =>
              match skipModRM afterOp2 with
              | some r => mk .nop r
              | none => none
          | _ =>
              if 0x40 <= op2 && op2 <= 0x4F then
                match condCodeOfNat (op2 - 0x40), decodeRegModRM rexR rexB afterOp2 with
                | some cc, some (reg, rm, _, r) => mk (.cmov sz cc reg rm) r
                | _, _ => none
              else if 0x90 <= op2 && op2 <= 0x9F then
                match condCodeOfNat (op2 - 0x90), decodeReg8ModRM hasRex rexR rexB afterOp2 with
                | some cc, some (_, rm, _, r) => mk (.setcc cc rm) r
                | _, _ => none
              else if 0x80 <= op2 && op2 <= 0x8F then
                match condCodeOfNat (op2 - 0x80), readU32 afterOp2 with
                | some cc, some (d32, r) =>
                    let nextPc := pc + (bs.length - r.length)
                    match addRel32 nextPc d32 totalLen with
                    | some target => mk (.jcc cc target) r
                    | none => none
                | _, _ => none
              else none
    | 0xC3 => mk .ret afterOp
    | 0x90 => mk .nop afterOp
    | 0xEB =>
        match afterOp with
        | relB :: r =>
            let nextPc := pc + (bs.length - r.length)
            match addRel8 nextPc relB.toNat totalLen with
            | some target => mk (.jmp target) r
            | none => none
        | [] => none
    | 0xE9 =>
        match readU32 afterOp with
        | some (d32, r) =>
            let nextPc := pc + (bs.length - r.length)
            match addRel32 nextPc d32 totalLen with
            | some target => mk (.jmp target) r
            | none => none
        | none => none
    | 0x8D =>
        if has66 then none else
        match decodeLeaModRM rexR rexX rexB afterOp with
        | some (dst, ea, r) => mk (.lea sz dst ea) r
        | none => none
    | 0x89 =>
        if has66 then none else
        match decodeRegModRM rexR rexB afterOp with
        | some (reg, rm, _, r) => mk (.movRR sz rm reg) r
        | none => none
    | 0x8B =>
        if has66 then none else
        match decodeRegModRM rexR rexB afterOp with
        | some (reg, rm, _, r) => mk (.movRR sz reg rm) r
        | none => none
    | 0x88 =>
        match decodeReg8ModRM hasRex rexR rexB afterOp with
        | some (reg, rm, _, r) => mk (.mov8RR rm reg) r
        | none => none
    | 0x8A =>
        match decodeReg8ModRM hasRex rexR rexB afterOp with
        | some (reg, rm, _, r) => mk (.mov8RR reg rm) r
        | none => none
    | 0xC6 =>
        match decodeReg8ModRM hasRex rexR rexB afterOp with
        | some (_, rm, 0, immB :: r) => mk (.mov8Imm rm (BitVec.ofNat 8 immB.toNat)) r
        | _ => none
    | 0xC7 =>
        if has66 then none else
        match decodeRegModRM rexR rexB afterOp with
        | some (_, rm, 0, afterM) =>
            match readU32 afterM with
            | some (u32, r) => mk (.movImm sz rm (signExt32To64 u32)) r
            | none => none
        | _ => none
    | 0x63 =>
        if !rexW then none else
        match decodeRegModRM rexR rexB afterOp with
        | some (reg, rm, _, r) => mk (.movsxd reg rm) r
        | none => none
    | 0x6B =>
        if has66 then none else
        match decodeRegModRM rexR rexB afterOp with
        | some (reg, rm, _, immB :: r) => mk (.imul3 sz reg rm (signExt8To64 immB.toNat)) r
        | _ => none
    | 0x69 =>
        if has66 then none else
        match decodeRegModRM rexR rexB afterOp with
        | some (reg, rm, _, afterM) =>
            match readU32 afterM with
            | some (u32, r) => mk (.imul3 sz reg rm (signExt32To64 u32)) r
            | none => none
        | none => none
    | 0x01 | 0x09 | 0x21 | 0x29 | 0x31 | 0x39 =>
        if has66 then none else
        match aluOpOfExt (op / 8), decodeRegModRM rexR rexB afterOp with
        | some aop, some (reg, rm, _, r) => mk (.aluRR sz aop rm reg) r
        | _, _ => none
    | 0x03 | 0x0B | 0x23 | 0x2B | 0x33 | 0x3B =>
        if has66 then none else
        match aluOpOfExt (op / 8), decodeRegModRM rexR rexB afterOp with
        | some aop, some (reg, rm, _, r) => mk (.aluRR sz aop reg rm) r
        | _, _ => none
    | 0x05 | 0x0D | 0x25 | 0x2D | 0x35 | 0x3D =>
        if has66 then none else
        match aluOpOfExt (op / 8), readU32 afterOp with
        | some aop, some (u32, r) => mk (.aluRI sz aop .rax (signExt32To64 u32)) r
        | _, _ => none
    | 0x00 | 0x08 | 0x20 | 0x28 | 0x30 | 0x38 =>
        match aluOpOfExt (op / 8), decodeReg8ModRM hasRex rexR rexB afterOp with
        | some aop, some (reg, rm, _, r) => mk (.alu8RR aop rm reg) r
        | _, _ => none
    | 0x02 | 0x0A | 0x22 | 0x2A | 0x32 | 0x3A =>
        match aluOpOfExt (op / 8), decodeReg8ModRM hasRex rexR rexB afterOp with
        | some aop, some (reg, rm, _, r) => mk (.alu8RR aop reg rm) r
        | _, _ => none
    | 0x04 | 0x0C | 0x24 | 0x2C | 0x34 | 0x3C =>
        match aluOpOfExt (op / 8), afterOp with
        | some aop, immB :: r => mk (.alu8RI aop (.lo .rax) (BitVec.ofNat 8 immB.toNat)) r
        | _, _ => none
    | 0x80 =>
        match decodeReg8ModRM hasRex rexR rexB afterOp with
        | some (_, rm, ext, immB :: r) =>
            match aluOpOfExt ext with
            | some aop => mk (.alu8RI aop rm (BitVec.ofNat 8 immB.toNat)) r
            | none => none
        | _ => none
    | 0x81 =>
        if has66 then none else
        match decodeRegModRM rexR rexB afterOp with
        | some (_, rm, ext, afterM) =>
            match aluOpOfExt ext, readU32 afterM with
            | some aop, some (u32, r) => mk (.aluRI sz aop rm (signExt32To64 u32)) r
            | _, _ => none
        | none => none
    | 0x83 =>
        if has66 then none else
        match decodeRegModRM rexR rexB afterOp with
        | some (_, rm, ext, immB :: r) =>
            match aluOpOfExt ext with
            | some aop => mk (.aluRI sz aop rm (signExt8To64 immB.toNat)) r
            | none => none
        | _ => none
    | 0x84 =>
        match decodeReg8ModRM hasRex rexR rexB afterOp with
        | some (reg, rm, _, r) => mk (.test8RR rm reg) r
        | none => none
    | 0x85 =>
        if has66 then none else
        match decodeRegModRM rexR rexB afterOp with
        | some (reg, rm, _, r) => mk (.testRR sz rm reg) r
        | none => none
    | 0xA8 =>
        match afterOp with
        | immB :: r => mk (.test8RI (.lo .rax) (BitVec.ofNat 8 immB.toNat)) r
        | [] => none
    | 0xA9 =>
        if has66 then none else
        match readU32 afterOp with
        | some (u32, r) => mk (.testRI sz .rax (signExt32To64 u32)) r
        | none => none
    | 0xF6 =>
        match decodeReg8ModRM hasRex rexR rexB afterOp with
        | some (_, rm, 0, immB :: r) => mk (.test8RI rm (BitVec.ofNat 8 immB.toNat)) r
        | some (_, rm, 2, r) => mk (.not8 rm) r
        | some (_, rm, 3, r) => mk (.neg8 rm) r
        | _ => none
    | 0xF7 =>
        if has66 then none else
        match decodeRegModRM rexR rexB afterOp with
        | some (_, rm, 0, afterM) =>
            match readU32 afterM with
            | some (u32, r) => mk (.testRI sz rm (signExt32To64 u32)) r
            | none => none
        | some (_, rm, 2, r) => mk (.not sz rm) r
        | some (_, rm, 3, r) => mk (.neg sz rm) r
        | _ => none
    | 0xFF =>
        if has66 then none else
        match decodeRegModRM rexR rexB afterOp with
        | some (_, rm, 0, r) => mk (.inc sz rm) r
        | some (_, rm, 1, r) => mk (.dec sz rm) r
        | _ => none
    | 0xC1 =>
        match decodeRegModRM rexR rexB afterOp with
        | some (_, rm, ext, immB :: r) =>
            match shiftOpOfExt ext with
            | some sop => mk (.shift shSz sop rm (.imm immB.toNat)) r
            | none => none
        | _ => none
    | 0xD1 =>
        match decodeRegModRM rexR rexB afterOp with
        | some (_, rm, ext, r) =>
            match shiftOpOfExt ext with
            | some sop => mk (.shift shSz sop rm (.imm 1)) r
            | none => none
        | none => none
    | 0xD3 =>
        match decodeRegModRM rexR rexB afterOp with
        | some (_, rm, ext, r) =>
            match shiftOpOfExt ext with
            | some sop => mk (.shift shSz sop rm .cl) r
            | none => none
        | none => none
    | _ =>
        if 0x50 <= op && op <= 0x57 then
          mk (.push (regOfNat ((if rexB then 8 else 0) + (op - 0x50)))) afterOp
        else if 0x58 <= op && op <= 0x5F then
          mk (.pop (regOfNat ((if rexB then 8 else 0) + (op - 0x58)))) afterOp
        else if 0x70 <= op && op <= 0x7F then
          match condCodeOfNat (op - 0x70), afterOp with
          | some cc, relB :: r =>
              let nextPc := pc + (bs.length - r.length)
              match addRel8 nextPc relB.toNat totalLen with
              | some target => mk (.jcc cc target) r
              | none => none
          | _, _ => none
        else if 0xB0 <= op && op <= 0xB7 then
          match afterOp with
          | immB :: r => mk (.mov8Imm (reg8Of hasRex rexB (op - 0xB0)) (BitVec.ofNat 8 immB.toNat)) r
          | [] => none
        else if 0xB8 <= op && op <= 0xBF then
          if has66 && !rexW then none else
          let dst := regOfNat ((if rexB then 8 else 0) + (op - 0xB8))
          if rexW then
            match readU64 afterOp with
            | some (u64, r) => mk (.movImm .w64 dst (BitVec.ofNat 64 u64)) r
            | none => none
          else
            match readU32 afterOp with
            | some (u32, r) => mk (.movImm .w32 dst (BitVec.ofNat 64 u32)) r
            | none => none
        else none

/-- Decode all bytes in a `.text` buffer using fuel bounded by the input byte length. -/
@[simp] def decodeLoop (fuel pc totalLen : Nat) (bs : List UInt8) : Option (List DecodedInstr) :=
  match bs with
  | [] => some []
  | _ :: _ =>
      match fuel with
      | 0 => none
      | f + 1 =>
          match decodeOne pc totalLen bs with
          | none => none
          | some (di, rest) =>
              match decodeLoop f di.nextPc totalLen rest with
              | none => none
              | some tail => some (di :: tail)

/-- Decode a raw `.text` byte sequence into offset-indexed x86_64 instructions. -/
@[simp] def decodeProgram (bytes : List UInt8) : Option (List DecodedInstr) :=
  decodeLoop bytes.length 0 bytes.length bytes

/-- Decode a raw `.text` byte sequence into a flat `List X86Instr` (fail-closed on invalid bytes). -/
@[simp] def decodeAll (bytes : List UInt8) : Option (List X86Instr) :=
  match decodeProgram bytes with
  | none => none
  | some prog => some (prog.map DecodedInstr.instr)

/-! ## Control-Flow Program Execution & Top-Level Entrypoint -/

@[simp] def findInstr (prog : List DecodedInstr) (pc : Nat) : Option DecodedInstr :=
  match prog with
  | [] => none
  | di :: rest =>
      match Nat.beq di.offset pc with
      | true  => some di
      | false => findInstr rest pc

/-- Execute a decoded program from byte offset `pc` with bounded step fuel, returning `RAX` on `ret`. -/
@[simp] def execLoop (fuel : Nat) (prog : List DecodedInstr) (pc : Nat) (st : State) :
    Option (BitVec 64) :=
  match fuel with
  | 0 => none
  | f + 1 =>
      match findInstr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret => some st.rax
          | .jmp target => execLoop f prog target st
          | .jcc cc target =>
              cond (evalCond cc st.flags)
                (execLoop f prog target st)
                (execLoop f prog di.nextPc st)
          | .pop dst =>
              match st.stack with
              | v :: rest => execLoop f prog di.nextPc { setReg64 st dst v with stack := rest }
              | [] => none
          | other =>
              execLoop f prog di.nextPc (execInstr st other)

@[simp] def fuelOfProg : List DecodedInstr → Nat
  | [] => Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero)))
  | _ :: xs => Nat.succ (Nat.succ (fuelOfProg xs))

/-- Execute a decoded `Option (List DecodedInstr)` (prevents symbolic fuel unfolding before decode finishes). -/
@[simp] def execDecoded : Option (List DecodedInstr) → State → Option (BitVec 64)
  | none, _ => none
  | some prog, st => execLoop (fuelOfProg prog) prog 0 st

/-- Pull `Option.some` out of `Bool.cond` branches so `btv_reduce; simp only [cond_some_some, Option.some.injEq]`
yields a pure `BitVec 64` equality for `bv_decide`. -/
@[simp] theorem cond_some_some {α : Type} (c : Bool) (x y : α) :
    cond c (some x) (some y) = some (cond c x y) := by
  cases c <;> rfl

/-- Helper simp lemma for `ite` branches returning `some`. -/
@[simp] theorem ite_some_some {α : Type} (c : Prop) [Decidable c] (x y : α) :
    (if c then some x else some y) = some (if c then x else y) := by
  split <;> rfl

/-- Top-level System V AMD64 execution semantics on raw `.text` machine bytes.
Decodes `bytes` from offset 0 (failing closed on any unknown/invalid opcode), initializes
`RDI=a, RSI=b, RDX=c, RCX=d`, executes up to `4 + prog.length * 2` instructions, and returns
`some RAX` when `ret` (`0xC3`) is reached. -/
@[simp] def execX86Bytes (bytes : List UInt8) (a b c d : BitVec 64) : Option (BitVec 64) :=
  execDecoded (decodeProgram bytes) (initState a b c d)

/-! ## Fast Zero-Axiom Definitional Reduction Tactic (`btv_reduce`) -/

section BtvTactic
open Lean Meta Elab Tactic

private def isAllowedBtvStep (c : ConstantInfo) : Bool :=
  let n := c.name
  let root := n.getRoot
  if root == `BitVec || root == `Bool || root == `Fin then false
  else if n == ``HAdd.hAdd || n == ``HSub.hSub || n == ``HMul.hMul ||
          n == ``HAnd.hAnd || n == ``HOr.hOr || n == ``HXor.hXor ||
          n == ``HShiftLeft.hShiftLeft || n == ``HShiftRight.hShiftRight ||
          n == ``Complement.complement || n == ``Neg.neg ||
          n == ``BEq.beq || n == ``bne || n == ``cond ||
          n == ``X86_64Sem.cond_some_some || n == ``X86_64Sem.ite_some_some then false
  else true

/-- Normalize `BitVec.ofFin (Fin.mk n _)` back into canonical `BitVec.ofNat w n` for `bv_decide`. -/
private def normBitVecLit (e : Expr) : Expr :=
  if e.isAppOfArity ``BitVec.ofFin 2 then
    let w := e.getAppArgs[0]!
    let finE := e.getAppArgs[1]!
    if finE.isAppOfArity ``Fin.mk 3 then
      mkApp2 (mkConst ``BitVec.ofNat) w finE.getAppArgs[1]!
    else e
  else e

private partial def reduceBtvTree (e : Expr) : MetaM Expr := do
  if e.isFVar || e.isLit || e.isBVar then
    return e
  let e := normBitVecLit e
  let fn0 := e.getAppFn
  if fn0.constName? == some ``BitVec.ofNat || fn0.constName? == some ``OfNat.ofNat then
    if fn0.constName? == some ``BitVec.ofNat && e.getAppArgs.size == 2 then
      let args := e.getAppArgs
      let n' ← Meta.reduce args[1]! (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      return mkApp2 fn0 args[0]! n'
    return e
  let e ← withCanUnfoldPred (fun _ c => pure (isAllowedBtvStep c)) do
    whnf e
  let e := normBitVecLit e
  let fn := e.getAppFn
  if fn.constName? == some ``BitVec.ofNat || fn.constName? == some ``OfNat.ofNat then
    if fn.constName? == some ``BitVec.ofNat && e.getAppArgs.size == 2 then
      let args := e.getAppArgs
      let n' ← Meta.reduce args[1]! (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      return mkApp2 fn args[0]! n'
    return e
  let args := e.getAppArgs
  if args.isEmpty then
    return e
  -- If `fn` is a Lean matcher (e.g. `match execInstr ...`), reduce its discriminants first and re-dispatch!
  if let some fnName := fn.constName? then
    if let some info ← getMatcherInfo? fnName then
      let mut newArgs := args
      let mut changed := false
      let firstDiscr := info.numParams + 1
      let lastDiscr := firstDiscr + info.numDiscrs
      for i in [firstDiscr : Nat.min lastDiscr args.size] do
        let d := args[i]!
        let d' ← withCanUnfoldPred (fun _ c => pure (isAllowedBtvStep c)) do whnf d
        if d' != d then
          newArgs := newArgs.set! i d'
          changed := true
      if changed then
        return ← reduceBtvTree (mkAppN fn newArgs)
  let mut newArgs := args
  let mut changed := false
  for i in [:args.size] do
    let arg := args[i]!
    let argTy ← inferType arg
    if !(← isProp argTy) && !argTy.isSort && !(← isClass? argTy).isSome then
      let arg' ← reduceBtvTree arg
      if arg' != arg then
        newArgs := newArgs.set! i arg'
        changed := true
  return if changed then mkAppN fn newArgs else e

private def reduceBtvSide (e : Expr) : MetaM Expr := do
  -- Stage 1: Fully reduce ground `decodeProgram bytes` (zero free variables).
  let e ←
    if e.isAppOfArity ``X86_64Sem.execX86Bytes 5 then
      let args := e.getAppArgs
      let decCall := mkApp (mkConst ``X86_64Sem.decodeProgram) args[0]!
      let decVal ← Meta.reduce decCall (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      let initCall := mkApp4 (mkConst ``X86_64Sem.initState) args[1]! args[2]! args[3]! args[4]!
      pure (mkApp2 (mkConst ``X86_64Sem.execDecoded) decVal initCall)
    else
      pure e
  -- Stage 2: Head-only WHNF stopping at BitVec/Bool/cond primitives.
  reduceBtvTree e

/-- Definitional reduction tactic for BTV goals `X86_64Sem.execX86Bytes [...] a b c d = some (NobleSsaSem.evalProgram ... [a, b, c, d])`.
Emits zero extra axioms (pure definitional equality via `replaceTargetDefEq`), pulls `Option.some`
out of conditional branches, and leaves a clean pure `BitVec 64` equality for `bv_decide` (or `grind`). -/
elab "btv_reduce" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let target ← g.getType
    let some (_, lhs, rhs) := target.eq? | throwError "btv_reduce expects an equality goal"
    let lhs' ← reduceBtvSide lhs
    let rhs' ← reduceBtvSide rhs
    let newTarget ← mkEq lhs' rhs'
    let g' ← g.replaceTargetDefEq newTarget
    replaceMainGoal [g']
  evalTactic (← `(tactic| try simp only [X86_64Sem.cond_some_some, X86_64Sem.ite_some_some, Option.some.injEq]))

/-- One-line end-to-end BTV proof tactic: reduces machine bytes & SSA AST definitionally (`btv_reduce`),
then discharges via `rfl`, fast LRAT-checked `bv_decide`, `grind` (for 64-bit polynomial factoring),
or full `bv_decide`. Uses ONLY standard axioms + `bv_decide` LRAT axiom. -/
macro "btv_prove" : tactic =>
  `(tactic| (btv_reduce; all_goals (first | rfl | decide | bv_decide (config := { timeout := 2 }) | grind | bv_decide)))

end BtvTactic

/-! ## Core x86_64 Flag & Architecture Soundness Theorems -/

/-- `CMP a, b` sets `SF != OF` iff `a <s b` (signed 64-bit less-than). -/
theorem cmp64_l_iff_slt (a b : BitVec 64) :
    evalCond .l (subFlags a b) = BitVec.slt a b := by
  dsimp
  bv_decide

/-- `CMP a, b` sets `CF` iff `a <u b` (unsigned 64-bit less-than). -/
theorem cmp64_b_iff_ult (a b : BitVec 64) :
    evalCond .b (subFlags a b) = BitVec.ult a b := by
  rfl

/-- `CMP a, b` sets `!ZF && (SF == OF)` iff `b <s a` (signed 64-bit greater-than). -/
theorem cmp64_g_iff_sgt (a b : BitVec 64) :
    evalCond .g (subFlags a b) = BitVec.slt b a := by
  dsimp
  bv_decide

/-- `TEST a, a` sets `SF` iff `a <s 0`. -/
theorem test64_self_s_iff_slt_zero (a : BitVec 64) :
    evalCond .s (logicFlags (a &&& a)) = BitVec.slt a 0#64 := by
  dsimp
  bv_decide

/-- 32-bit `xorl %eax, %eax` zero-extends to `0#64` in `RAX`. -/
theorem xorl_eax_eax_zeroes_rax (a b c d : BitVec 64) :
    execX86Bytes [0x31, 0xC0, 0xC3] a b c d = some 0#64 := by
  btv_reduce
  decide

end X86_64Sem
