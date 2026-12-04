import Lean
import Std.Tactic.BVDecide
import NobleSsaSem

/-!
# Formal x86_64 Machine-Byte Decoder & System V AMD64 Semantics (`GPU-HW-45C`)

Real raw x86_64 `.text` machine-byte decoder (`decodeAll`, `decodeProgram`) and
fail-closed `BitVec 64` System V AMD64 execution semantics (`execInstr`, `execX86Abi`,
`abiRefines`, `execX86Bytes`) for end-to-end Binary Translation Validation (BTV) via
Lean 4.35 `bv_decide`.

## Hardened Calling Convention & Poison Semantics (System V AMD64)
- **Full quantified initial state (`AbiInitState`)**: quantifies over ALL non-constant
  ABI inputs: arguments (`RDI, RSI, RDX, RCX`), arbitrary caller-saved garbage
  (`RAX, R8..R11`), callee-saved registers (`RBX, RBP, R12..R15`), caller stack pointer
  & return address (`RSP, retAddr`), and arbitrary initial flags (`ZF, SF, OF, CF : Option Bool`).
- **Intel SDM poison flags (`Option Bool`)**: architecturally undefined flags (`none`)
  are propagated strictly:
  - Shifts (`shl`, `shr`, `sar`) & rotates (`rol`, `ror`): count == `0` preserves all flags;
    count == `1` defines `OF := some ...`; count > `1` poisons **`OF := none`** (and 16-bit
    shifts with count > `16` poison **`CF := none`**).
  - `imul` (2-op `0F AF`, 3-op `6B`/`69`): poisons **`ZF := none`**, **`SF := none`**,
    defines `CF := some ov`, `OF := some ov`.
  - `inc`/`dec`: preserves `CF` unchanged, defines `ZF/SF/OF := some ...`.
  - Fail-closed poison read: if `cmovcc`, `setcc`, or `jcc` reads any `none` flag,
    execution returns `none`.
- **Exact callee-save stack frames & `ret` discipline**:
  - `push` decrements `RSP` by 8 and pushes onto the frame stack (fails closed if depth >= 64
    or `RSP` was corrupted).
  - `pop` fails closed on empty frame stack (forbidding caller-stack underflow); otherwise
    pops into `dst` and increments `RSP` by 8.
  - `ret` (`0xC3`) succeeds ONLY if the frame stack is empty and `RSP` is uncorrupted,
    popping `retAddr` cleanly into `retPc` and advancing `RSP' := RSP + 8`.
- **Fail-closed decoder**: any unmodeled opcode, prefix, addressing mode, parity
  condition code, or out-of-bounds jump target returns `none`.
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
  | movsx16  (sz : OpSize) (dst : Reg) (src : Reg)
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

/-- Architectural condition flags (`ZF`, `SF`, `OF`, `CF`).
`none` represents an architecturally undefined (poison) flag per Intel SDM; reading
a `none` flag in `cmovcc`, `setcc`, or `jcc` fails closed (`none`). -/
structure Flags where
  zf : Option Bool
  sf : Option Bool
  of : Option Bool
  cf : Option Bool
  deriving Repr, DecidableEq

/-- Universally quantified System V AMD64 calling-convention initial state.
Quantifies over ALL non-constant ABI inputs with zero convenient zero-initialization. -/
structure AbiInitState where
  rdi     : BitVec 64
  rsi     : BitVec 64
  rdx     : BitVec 64
  rcx     : BitVec 64
  rax0    : BitVec 64
  r8_0    : BitVec 64
  r9_0    : BitVec 64
  r10_0   : BitVec 64
  r11_0   : BitVec 64
  rbx0    : BitVec 64
  rbp0    : BitVec 64
  r12_0   : BitVec 64
  r13_0   : BitVec 64
  r14_0   : BitVec 64
  r15_0   : BitVec 64
  rsp0    : BitVec 64
  retAddr : BitVec 64
  zf0     : Option Bool
  sf0     : Option Bool
  of0     : Option Bool
  cf0     : Option Bool
  deriving Repr, DecidableEq

/-- Observable System V AMD64 post-execution state upon cleanly returning via `ret` (`0xC3`). -/
structure AbiPostState where
  rax   : BitVec 64
  rbx   : BitVec 64
  rbp   : BitVec 64
  r12   : BitVec 64
  r13   : BitVec 64
  r14   : BitVec 64
  r15   : BitVec 64
  rsp   : BitVec 64
  retPc : BitVec 64
  flags : Flags
  deriving Repr, DecidableEq

/-- Architectural machine state for register/flag/callee-save-stack execution. -/
structure State where
  rax      : BitVec 64
  rcx      : BitVec 64
  rdx      : BitVec 64
  rbx      : BitVec 64
  rsp      : BitVec 64
  rbp      : BitVec 64
  rsi      : BitVec 64
  rdi      : BitVec 64
  r8       : BitVec 64
  r9       : BitVec 64
  r10      : BitVec 64
  r11      : BitVec 64
  r12      : BitVec 64
  r13      : BitVec 64
  r14      : BitVec 64
  r15      : BitVec 64
  flags    : Flags
  stack    : List (BitVec 64)
  rspDirty : Bool
  deriving Repr, DecidableEq

/-- Initialize architectural `State` from a universally quantified `AbiInitState`. -/
@[simp] def initStateFromAbi (init : AbiInitState) : State :=
  { rax := init.rax0, rcx := init.rcx, rdx := init.rdx, rbx := init.rbx0,
    rsp := init.rsp0, rbp := init.rbp0, rsi := init.rsi, rdi := init.rdi,
    r8  := init.r8_0, r9  := init.r9_0, r10 := init.r10_0, r11 := init.r11_0,
    r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
    flags := { zf := init.zf0, sf := init.sf0, of := init.of0, cf := init.cf0 },
    stack := [],
    rspDirty := false }

/-- Convenience concrete `AbiInitState` with zeroed non-argument registers and `none`
(poison) initial flags; used by legacy 4-argument `execX86Bytes`. -/
@[simp] def defaultAbiInit (a b c d : BitVec 64) : AbiInitState :=
  { rdi := a, rsi := b, rdx := c, rcx := d,
    rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
    rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
    rsp0 := 0#64, retAddr := 0#64,
    zf0 := none, sf0 := none, of0 := none, cf0 := none }

/-- Legacy System V AMD64 initial machine state: `RDI=a, RSI=b, RDX=c, RCX=d`, poison flags. -/
@[simp] def initState (a b c d : BitVec 64) : State :=
  initStateFromAbi (defaultAbiInit a b c d)

/-! ## Register Accessors (64-bit, 32-bit zero-extending, 16-bit, 8-bit lo/hi) -/

@[simp] def getReg64 (st : State) : Reg → BitVec 64
  | .rax => st.rax | .rcx => st.rcx | .rdx => st.rdx | .rbx => st.rbx
  | .rsp => st.rsp | .rbp => st.rbp | .rsi => st.rsi | .rdi => st.rdi
  | .r8  => st.r8  | .r9  => st.r9  | .r10 => st.r10 | .r11 => st.r11
  | .r12 => st.r12 | .r13 => st.r13 | .r14 => st.r14 | .r15 => st.r15

/-- Write a 64-bit GPR. Direct writes to `RSP` outside balanced `push`/`pop` mark
`rspDirty := true` so subsequent stack ops / `ret` fail closed. -/
@[simp] def setReg64 (st : State) (r : Reg) (v : BitVec 64) : State :=
  match r with
  | .rax => { st with rax := v } | .rcx => { st with rcx := v }
  | .rdx => { st with rdx := v } | .rbx => { st with rbx := v }
  | .rsp => { st with rsp := v, rspDirty := true }
  | .rbp => { st with rbp := v }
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

/-! ## Flag & Condition-Code Semantics (Fail-Closed on Poison `none`) -/

/-- Conditional select on `Option`, keeping `some` outermost whenever both branches are defined. -/
@[simp] def optCond {α : Type} (c : Bool) (t e : Option α) : Option α :=
  match t, e with
  | some a, some b => some (cond c a b)
  | _, _ => cond c t e

/-- Evaluate an x86_64 condition code against `Flags`.
Fails closed returning `none` if ANY flag inspected by `cc` is `none` (poison). -/
@[simp] def evalCond (cc : CondCode) (f : Flags) : Option Bool :=
  match cc with
  | .o  => f.of
  | .no => match f.of with | some v => some (!v) | none => none
  | .b  => f.cf
  | .ae => match f.cf with | some v => some (!v) | none => none
  | .e  => f.zf
  | .ne => match f.zf with | some v => some (!v) | none => none
  | .be => match f.cf, f.zf with | some c, some z => some (c || z) | _, _ => none
  | .a  => match f.cf, f.zf with | some c, some z => some (!c && !z) | _, _ => none
  | .s  => f.sf
  | .ns => match f.sf with | some v => some (!v) | none => none
  | .l  => match f.sf, f.of with | some s, some o => some (s != o) | _, _ => none
  | .ge => match f.sf, f.of with | some s, some o => some (s == o) | _, _ => none
  | .le => match f.zf, f.sf, f.of with | some z, some s, some o => some (z || (s != o)) | _, _, _ => none
  | .g  => match f.zf, f.sf, f.of with | some z, some s, some o => some (!z && (s == o)) | _, _, _ => none

@[simp] def addFlags {w : Nat} (a b : BitVec w) : Flags :=
  let res := a + b
  { zf := some (res == 0#w)
    sf := some res.msb
    of := some ((a.msb == b.msb) && (res.msb != a.msb))
    cf := some (BitVec.ult res a) }

@[simp] def subFlags {w : Nat} (a b : BitVec w) : Flags :=
  let res := a - b
  { zf := some (res == 0#w)
    sf := some res.msb
    of := some ((a.msb != b.msb) && (res.msb != a.msb))
    cf := some (BitVec.ult a b) }

@[simp] def logicFlags {w : Nat} (res : BitVec w) : Flags :=
  { zf := some (res == 0#w)
    sf := some res.msb
    of := some false
    cf := some false }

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

/-! ## Shift / Rotate Semantics (Intel SDM Exact Poison Rules) -/

@[simp] def execShift64 (op : ShiftOp) (v : BitVec 64) (cnt : ShiftCount) (st : State) :
    BitVec 64 × Flags :=
  match cnt with
  | .imm k =>
      let m := Nat.mod k 64
      match m with
      | 0 => (v, st.flags)
      | 1 =>
          match op with
          | .shl =>
              let r := v <<< 1#64
              let cf := v.msb
              (r, { zf := some (r == 0#64), sf := some r.msb, of := some (r.msb != cf), cf := some cf })
          | .shr =>
              let r := v >>> 1#64
              let cf := v.getLsbD 0
              (r, { zf := some (r == 0#64), sf := some r.msb, of := some v.msb, cf := some cf })
          | .sar =>
              let r := BitVec.sshiftRight' v 1#64
              let cf := v.getLsbD 0
              (r, { zf := some (r == 0#64), sf := some r.msb, of := some false, cf := some cf })
          | .rol =>
              let r := BitVec.rotateLeft v 1
              let cf := r.getLsbD 0
              (r, { st.flags with of := some (r.msb != cf), cf := some cf })
          | .ror =>
              let r := BitVec.rotateRight v 1
              let cf := r.msb
              (r, { st.flags with of := some (r.msb != r.getLsbD 62), cf := some cf })
      | _ =>
          let c := BitVec.ofNat 64 m
          match op with
          | .shl =>
              let r := v <<< c
              let cf := (v >>> (64#64 - c)).getLsbD 0
              (r, { zf := some (r == 0#64), sf := some r.msb, of := none, cf := some cf })
          | .shr =>
              let r := v >>> c
              let cf := (v >>> (c - 1#64)).getLsbD 0
              (r, { zf := some (r == 0#64), sf := some r.msb, of := none, cf := some cf })
          | .sar =>
              let r := BitVec.sshiftRight' v c
              let cf := (v >>> (c - 1#64)).getLsbD 0
              (r, { zf := some (r == 0#64), sf := some r.msb, of := none, cf := some cf })
          | .rol =>
              let r := BitVec.rotateLeft v m
              let cf := r.getLsbD 0
              (r, { st.flags with of := none, cf := some cf })
          | .ror =>
              let r := BitVec.rotateRight v m
              let cf := r.msb
              (r, { st.flags with of := none, cf := some cf })
  | .cl =>
      let c : BitVec 64 := getReg64 st .rcx &&& 63#64
      let isZero := c == 0#64
      let isOne := c == 1#64
      match op with
      | .shl =>
          let r := v <<< c
          let cfBit := (v >>> (64#64 - c)).getLsbD 0
          let of1 := r.msb != cfBit
          let fl : Flags :=
            { zf := optCond isZero st.flags.zf (some (r == 0#64))
              sf := optCond isZero st.flags.sf (some r.msb)
              of := optCond isZero st.flags.of (cond isOne (some of1) none)
              cf := optCond isZero st.flags.cf (some cfBit) }
          (r, fl)
      | .shr =>
          let r := v >>> c
          let cfBit := (v >>> (c - 1#64)).getLsbD 0
          let fl : Flags :=
            { zf := optCond isZero st.flags.zf (some (r == 0#64))
              sf := optCond isZero st.flags.sf (some r.msb)
              of := optCond isZero st.flags.of (cond isOne (some v.msb) none)
              cf := optCond isZero st.flags.cf (some cfBit) }
          (r, fl)
      | .sar =>
          let r := BitVec.sshiftRight' v c
          let cfBit := (v >>> (c - 1#64)).getLsbD 0
          let fl : Flags :=
            { zf := optCond isZero st.flags.zf (some (r == 0#64))
              sf := optCond isZero st.flags.sf (some r.msb)
              of := optCond isZero st.flags.of (cond isOne (some false) none)
              cf := optCond isZero st.flags.cf (some cfBit) }
          (r, fl)
      | .rol =>
          let r := cond isZero v ((v <<< c) ||| (v >>> (64#64 - c)))
          let cfBit := r.getLsbD 0
          let fl : Flags :=
            { zf := st.flags.zf
              sf := st.flags.sf
              of := optCond isZero st.flags.of (cond isOne (some (r.msb != cfBit)) none)
              cf := optCond isZero st.flags.cf (some cfBit) }
          (r, fl)
      | .ror =>
          let r := cond isZero v ((v >>> c) ||| (v <<< (64#64 - c)))
          let cfBit := r.msb
          let fl : Flags :=
            { zf := st.flags.zf
              sf := st.flags.sf
              of := optCond isZero st.flags.of (cond isOne (some (r.msb != r.getLsbD 62)) none)
              cf := optCond isZero st.flags.cf (some cfBit) }
          (r, fl)

@[simp] def execShift32 (op : ShiftOp) (v : BitVec 32) (cnt : ShiftCount) (st : State) :
    BitVec 32 × Flags :=
  match cnt with
  | .imm k =>
      let m := Nat.mod k 32
      match m with
      | 0 => (v, st.flags)
      | 1 =>
          match op with
          | .shl =>
              let r := v <<< 1#32
              let cf := v.msb
              (r, { zf := some (r == 0#32), sf := some r.msb, of := some (r.msb != cf), cf := some cf })
          | .shr =>
              let r := v >>> 1#32
              let cf := v.getLsbD 0
              (r, { zf := some (r == 0#32), sf := some r.msb, of := some v.msb, cf := some cf })
          | .sar =>
              let r := BitVec.sshiftRight' v 1#32
              let cf := v.getLsbD 0
              (r, { zf := some (r == 0#32), sf := some r.msb, of := some false, cf := some cf })
          | .rol =>
              let r := BitVec.rotateLeft v 1
              let cf := r.getLsbD 0
              (r, { st.flags with of := some (r.msb != cf), cf := some cf })
          | .ror =>
              let r := BitVec.rotateRight v 1
              let cf := r.msb
              (r, { st.flags with of := some (r.msb != r.getLsbD 30), cf := some cf })
      | _ =>
          let c := BitVec.ofNat 32 m
          match op with
          | .shl =>
              let r := v <<< c
              let cf := (v >>> (32#32 - c)).getLsbD 0
              (r, { zf := some (r == 0#32), sf := some r.msb, of := none, cf := some cf })
          | .shr =>
              let r := v >>> c
              let cf := (v >>> (c - 1#32)).getLsbD 0
              (r, { zf := some (r == 0#32), sf := some r.msb, of := none, cf := some cf })
          | .sar =>
              let r := BitVec.sshiftRight' v c
              let cf := (v >>> (c - 1#32)).getLsbD 0
              (r, { zf := some (r == 0#32), sf := some r.msb, of := none, cf := some cf })
          | .rol =>
              let r := BitVec.rotateLeft v m
              let cf := r.getLsbD 0
              (r, { st.flags with of := none, cf := some cf })
          | .ror =>
              let r := BitVec.rotateRight v m
              let cf := r.msb
              (r, { st.flags with of := none, cf := some cf })
  | .cl =>
      let c : BitVec 32 := getReg32 st .rcx &&& 31#32
      let isZero := c == 0#32
      let isOne := c == 1#32
      match op with
      | .shl =>
          let r := v <<< c
          let cfBit := (v >>> (32#32 - c)).getLsbD 0
          let of1 := r.msb != cfBit
          let fl : Flags :=
            { zf := optCond isZero st.flags.zf (some (r == 0#32))
              sf := optCond isZero st.flags.sf (some r.msb)
              of := optCond isZero st.flags.of (cond isOne (some of1) none)
              cf := optCond isZero st.flags.cf (some cfBit) }
          (r, fl)
      | .shr =>
          let r := v >>> c
          let cfBit := (v >>> (c - 1#32)).getLsbD 0
          let fl : Flags :=
            { zf := optCond isZero st.flags.zf (some (r == 0#32))
              sf := optCond isZero st.flags.sf (some r.msb)
              of := optCond isZero st.flags.of (cond isOne (some v.msb) none)
              cf := optCond isZero st.flags.cf (some cfBit) }
          (r, fl)
      | .sar =>
          let r := BitVec.sshiftRight' v c
          let cfBit := (v >>> (c - 1#32)).getLsbD 0
          let fl : Flags :=
            { zf := optCond isZero st.flags.zf (some (r == 0#32))
              sf := optCond isZero st.flags.sf (some r.msb)
              of := optCond isZero st.flags.of (cond isOne (some false) none)
              cf := optCond isZero st.flags.cf (some cfBit) }
          (r, fl)
      | .rol =>
          let r := cond isZero v ((v <<< c) ||| (v >>> (32#32 - c)))
          let cfBit := r.getLsbD 0
          let fl : Flags :=
            { zf := st.flags.zf
              sf := st.flags.sf
              of := optCond isZero st.flags.of (cond isOne (some (r.msb != cfBit)) none)
              cf := optCond isZero st.flags.cf (some cfBit) }
          (r, fl)
      | .ror =>
          let r := cond isZero v ((v >>> c) ||| (v <<< (32#32 - c)))
          let cfBit := r.msb
          let fl : Flags :=
            { zf := st.flags.zf
              sf := st.flags.sf
              of := optCond isZero st.flags.of (cond isOne (some (r.msb != r.getLsbD 30)) none)
              cf := optCond isZero st.flags.cf (some cfBit) }
          (r, fl)

@[simp] def execShift16 (op : ShiftOp) (v : BitVec 16) (cnt : ShiftCount) (st : State) :
    BitVec 16 × Flags :=
  match cnt with
  | .imm k =>
      let m := Nat.mod k 32
      match m with
      | 0 => (v, st.flags)
      | 1 =>
          match op with
          | .shl =>
              let r := v <<< 1#16
              let cf := v.msb
              (r, { zf := some (r == 0#16), sf := some r.msb, of := some (r.msb != cf), cf := some cf })
          | .shr =>
              let r := v >>> 1#16
              let cf := v.getLsbD 0
              (r, { zf := some (r == 0#16), sf := some r.msb, of := some v.msb, cf := some cf })
          | .sar =>
              let r := BitVec.sshiftRight' v 1#16
              let cf := v.getLsbD 0
              (r, { zf := some (r == 0#16), sf := some r.msb, of := some false, cf := some cf })
          | .rol =>
              let r := BitVec.rotateLeft v 1
              let cf := r.getLsbD 0
              (r, { st.flags with of := some (r.msb != cf), cf := some cf })
          | .ror =>
              let r := BitVec.rotateRight v 1
              let cf := r.msb
              (r, { st.flags with of := some (r.msb != r.getLsbD 14), cf := some cf })
      | _ =>
          let c := BitVec.ofNat 16 m
          match op with
          | .shl =>
              let r := v <<< c
              let cfOpt := if Nat.blt m 16 then some ((v >>> (16#16 - c)).getLsbD 0) else none
              (r, { zf := some (r == 0#16), sf := some r.msb, of := none, cf := cfOpt })
          | .shr =>
              let r := v >>> c
              let cfOpt := if Nat.blt m 16 then some ((v >>> (c - 1#16)).getLsbD 0) else none
              (r, { zf := some (r == 0#16), sf := some r.msb, of := none, cf := cfOpt })
          | .sar =>
              let r := BitVec.sshiftRight' v c
              let cfOpt := if Nat.ble m 16 then some ((v >>> (c - 1#16)).getLsbD 0) else none
              (r, { zf := some (r == 0#16), sf := some r.msb, of := none, cf := cfOpt })
          | .rol =>
              let r := BitVec.rotateLeft v (Nat.mod m 16)
              let cf := r.getLsbD 0
              (r, { st.flags with of := none, cf := some cf })
          | .ror =>
              let r := BitVec.rotateRight v (Nat.mod m 16)
              let cf := r.msb
              (r, { st.flags with of := none, cf := some cf })
  | .cl =>
      let c : BitVec 16 := BitVec.extractLsb' 0 16 (getReg64 st .rcx) &&& 31#16
      let isZero := c == 0#16
      let isOne := c == 1#16
      match op with
      | .shl =>
          let r := v <<< c
          let cfBit := (v >>> (16#16 - c)).getLsbD 0
          let of1 := r.msb != cfBit
          let cfDef := cond (BitVec.ult c 16#16) (some cfBit) none
          let fl : Flags :=
            { zf := optCond isZero st.flags.zf (some (r == 0#16))
              sf := optCond isZero st.flags.sf (some r.msb)
              of := optCond isZero st.flags.of (cond isOne (some of1) none)
              cf := optCond isZero st.flags.cf cfDef }
          (r, fl)
      | .shr =>
          let r := v >>> c
          let cfBit := (v >>> (c - 1#16)).getLsbD 0
          let cfDef := cond (BitVec.ult c 16#16) (some cfBit) none
          let fl : Flags :=
            { zf := optCond isZero st.flags.zf (some (r == 0#16))
              sf := optCond isZero st.flags.sf (some r.msb)
              of := optCond isZero st.flags.of (cond isOne (some v.msb) none)
              cf := optCond isZero st.flags.cf cfDef }
          (r, fl)
      | .sar =>
          let r := BitVec.sshiftRight' v c
          let cfBit := (v >>> (c - 1#16)).getLsbD 0
          let cfDef := cond (BitVec.ule c 16#16) (some cfBit) none
          let fl : Flags :=
            { zf := optCond isZero st.flags.zf (some (r == 0#16))
              sf := optCond isZero st.flags.sf (some r.msb)
              of := optCond isZero st.flags.of (cond isOne (some false) none)
              cf := optCond isZero st.flags.cf cfDef }
          (r, fl)
      | .rol =>
          let c16 := c &&& 15#16
          let r := cond (c16 == 0#16) v ((v <<< c16) ||| (v >>> (16#16 - c16)))
          let cfBit := r.getLsbD 0
          let fl : Flags :=
            { zf := st.flags.zf
              sf := st.flags.sf
              of := optCond isZero st.flags.of (cond isOne (some (r.msb != cfBit)) none)
              cf := optCond isZero st.flags.cf (some cfBit) }
          (r, fl)
      | .ror =>
          let c16 := c &&& 15#16
          let r := cond (c16 == 0#16) v ((v >>> c16) ||| (v <<< (16#16 - c16)))
          let cfBit := r.msb
          let fl : Flags :=
            { zf := st.flags.zf
              sf := st.flags.sf
              of := optCond isZero st.flags.of (cond isOne (some (r.msb != r.getLsbD 14)) none)
              cf := optCond isZero st.flags.cf (some cfBit) }
          (r, fl)

/-! ## Single-Instruction Execution Semantics (Fail-Closed on Poison / Stack Faults) -/

/-- Execute one non-control-flow instruction, failing closed (`none`) if a conditional
instruction reads a poison (`none`) flag or if a stack push/pop overflows/underflows. -/
@[simp] def execInstr (st : State) (ins : X86Instr) : Option State :=
  match ins with
  | .movRR .w64 dst src => some (setReg64 st dst (getReg64 st src))
  | .movRR .w32 dst src => some (setReg32 st dst (getReg32 st src))
  | .movImm .w64 dst imm => some (setReg64 st dst imm)
  | .movImm .w32 dst imm => some (setReg32 st dst (BitVec.extractLsb' 0 32 imm))
  | .mov8RR dst src => some (setReg8 st dst (getReg8 st src))
  | .mov8Imm dst imm => some (setReg8 st dst imm)
  | .movzx8 dst src => some (setReg64 st dst (BitVec.zeroExtend 64 (getReg8 st src)))
  | .movzx16 dst src => some (setReg64 st dst (BitVec.zeroExtend 64 (getReg16 st src)))
  | .movsx8 .w64 dst src => some (setReg64 st dst (BitVec.signExtend 64 (getReg8 st src)))
  | .movsx8 .w32 dst src => some (setReg32 st dst (BitVec.signExtend 32 (getReg8 st src)))
  | .movsx16 .w64 dst src => some (setReg64 st dst (BitVec.signExtend 64 (getReg16 st src)))
  | .movsx16 .w32 dst src => some (setReg32 st dst (BitVec.signExtend 32 (getReg16 st src)))
  | .movsxd dst src => some (setReg64 st dst (BitVec.signExtend 64 (getReg32 st src)))
  | .lea .w64 dst ea => some (setReg64 st dst (evalLeaAddr st ea))
  | .lea .w32 dst ea => some (setReg32 st dst (BitVec.extractLsb' 0 32 (evalLeaAddr st ea)))
  | .aluRR .w64 op dst src =>
      let (r, fl) := aluEval op (getReg64 st dst) (getReg64 st src)
      let st' := match op with | .cmp => st | _ => setReg64 st dst r
      some { st' with flags := fl }
  | .aluRR .w32 op dst src =>
      let (r, fl) := aluEval op (getReg32 st dst) (getReg32 st src)
      let st' := match op with | .cmp => st | _ => setReg32 st dst r
      some { st' with flags := fl }
  | .aluRI .w64 op dst imm =>
      let (r, fl) := aluEval op (getReg64 st dst) imm
      let st' := match op with | .cmp => st | _ => setReg64 st dst r
      some { st' with flags := fl }
  | .aluRI .w32 op dst imm =>
      let (r, fl) := aluEval op (getReg32 st dst) (BitVec.extractLsb' 0 32 imm)
      let st' := match op with | .cmp => st | _ => setReg32 st dst r
      some { st' with flags := fl }
  | .alu8RR op dst src =>
      let (r, fl) := aluEval op (getReg8 st dst) (getReg8 st src)
      let st' := match op with | .cmp => st | _ => setReg8 st dst r
      some { st' with flags := fl }
  | .alu8RI op dst imm =>
      let (r, fl) := aluEval op (getReg8 st dst) imm
      let st' := match op with | .cmp => st | _ => setReg8 st dst r
      some { st' with flags := fl }
  | .testRR .w64 lhs rhs =>
      some { st with flags := logicFlags (getReg64 st lhs &&& getReg64 st rhs) }
  | .testRR .w32 lhs rhs =>
      some { st with flags := logicFlags (getReg32 st lhs &&& getReg32 st rhs) }
  | .testRI .w64 lhs imm =>
      some { st with flags := logicFlags (getReg64 st lhs &&& imm) }
  | .testRI .w32 lhs imm =>
      some { st with flags := logicFlags (getReg32 st lhs &&& BitVec.extractLsb' 0 32 imm) }
  | .test8RR lhs rhs =>
      some { st with flags := logicFlags (getReg8 st lhs &&& getReg8 st rhs) }
  | .test8RI lhs imm =>
      some { st with flags := logicFlags (getReg8 st lhs &&& imm) }
  | .imul2 .w64 dst src =>
      let a := getReg64 st dst
      let b := getReg64 st src
      let r := a * b
      let ov := BitVec.signExtend 128 a * BitVec.signExtend 128 b != BitVec.signExtend 128 r
      some { setReg64 st dst r with flags := { zf := none, sf := none, of := some ov, cf := some ov } }
  | .imul2 .w32 dst src =>
      let a := getReg32 st dst
      let b := getReg32 st src
      let r := a * b
      let ov := BitVec.signExtend 64 a * BitVec.signExtend 64 b != BitVec.signExtend 64 r
      some { setReg32 st dst r with flags := { zf := none, sf := none, of := some ov, cf := some ov } }
  | .imul3 .w64 dst src imm =>
      let a := getReg64 st src
      let r := a * imm
      let ov := BitVec.signExtend 128 a * BitVec.signExtend 128 imm != BitVec.signExtend 128 r
      some { setReg64 st dst r with flags := { zf := none, sf := none, of := some ov, cf := some ov } }
  | .imul3 .w32 dst src imm =>
      let a := getReg32 st src
      let b := BitVec.extractLsb' 0 32 imm
      let r := a * b
      let ov := BitVec.signExtend 64 a * BitVec.signExtend 64 b != BitVec.signExtend 64 r
      some { setReg32 st dst r with flags := { zf := none, sf := none, of := some ov, cf := some ov } }
  | .neg .w64 dst =>
      let a := getReg64 st dst
      some { setReg64 st dst (0#64 - a) with flags := subFlags 0#64 a }
  | .neg .w32 dst =>
      let a := getReg32 st dst
      some { setReg32 st dst (0#32 - a) with flags := subFlags 0#32 a }
  | .neg8 dst =>
      let a := getReg8 st dst
      some { setReg8 st dst (0#8 - a) with flags := subFlags 0#8 a }
  | .not .w64 dst => some (setReg64 st dst (~~~getReg64 st dst))
  | .not .w32 dst => some (setReg32 st dst (~~~getReg32 st dst))
  | .not8 dst => some (setReg8 st dst (~~~getReg8 st dst))
  | .inc .w64 dst =>
      let a := getReg64 st dst
      let fl := addFlags a 1#64
      some { setReg64 st dst (a + 1#64) with flags := { fl with cf := st.flags.cf } }
  | .inc .w32 dst =>
      let a := getReg32 st dst
      let fl := addFlags a 1#32
      some { setReg32 st dst (a + 1#32) with flags := { fl with cf := st.flags.cf } }
  | .dec .w64 dst =>
      let a := getReg64 st dst
      let fl := subFlags a 1#64
      some { setReg64 st dst (a - 1#64) with flags := { fl with cf := st.flags.cf } }
  | .dec .w32 dst =>
      let a := getReg32 st dst
      let fl := subFlags a 1#32
      some { setReg32 st dst (a - 1#32) with flags := { fl with cf := st.flags.cf } }
  | .shift .w64 op dst cnt =>
      let (r, fl) := execShift64 op (getReg64 st dst) cnt st
      some { setReg64 st dst r with flags := fl }
  | .shift .w32 op dst cnt =>
      let (r, fl) := execShift32 op (getReg32 st dst) cnt st
      some { setReg32 st dst r with flags := fl }
  | .shift .w16 op dst cnt =>
      let (r, fl) := execShift16 op (getReg16 st dst) cnt st
      some { setReg16 st dst r with flags := fl }
  | .cmov .w64 cc dst src =>
      match evalCond cc st.flags with
      | some b => some (setReg64 st dst (cond b (getReg64 st src) (getReg64 st dst)))
      | none => none
  | .cmov .w32 cc dst src =>
      -- Intel SDM: 32-bit CMOVcc zero-extends upper 32 bits even when condition is false!
      match evalCond cc st.flags with
      | some b => some (setReg32 st dst (cond b (getReg32 st src) (getReg32 st dst)))
      | none => none
  | .setcc cc dst =>
      match evalCond cc st.flags with
      | some b => some (setReg8 st dst (cond b 1#8 0#8))
      | none => none
  | .push src =>
      match st.rspDirty, Nat.ble 64 st.stack.length with
      | false, false =>
          some { st with rsp := st.rsp - 8#64, stack := getReg64 st src :: st.stack }
      | _, _ => none
  | .pop dst =>
      match st.rspDirty, st.stack with
      | false, v :: rest =>
          let st1 := { st with rsp := st.rsp + 8#64, stack := rest }
          some (setReg64 st1 dst v)
      | _, _ => none
  | .nop => some st
  | .jcc _ _ => some st
  | .jmp _   => some st
  | .ret     => some st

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

/-- Skip a ModRM (+ optional SIB + optional disp8/disp32) sequence for multi-byte `0F 1F /0` NOPs.
Intel SDM Vol. 2B (`NOP`): ONLY `reg == 0` (`/0`) is architectural NOP; `/1`..`/7` fail closed (`none`). -/
@[simp] def skipModRM (bs : List UInt8) : Option (List UInt8) :=
  match bs with
  | m :: rest =>
      let mn := m.toNat
      let mod := mn / 64
      let reg3 := (mn / 8) % 8
      let rm3 := mn % 8
      if reg3 != 0 then none
      else if mod == 3 then some rest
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
              if has66 then none else
              match decodeRegModRM rexR rexB afterOp2 with
              | some (reg, rm, _, r) => mk (.imul2 sz reg rm) r
              | none => none
          | 0xB6 =>
              if has66 && !rexW then none else
              match decodeReg8ModRM hasRex rexR rexB afterOp2 with
              | some (_, rm8, reg3, r) =>
                  let dst := regOfNat ((if rexR then 8 else 0) + reg3)
                  mk (.movzx8 dst rm8) r
              | none => none
          | 0xB7 =>
              if has66 && !rexW then none else
              match decodeRegModRM rexR rexB afterOp2 with
              | some (reg, rm, _, r) => mk (.movzx16 reg rm) r
              | none => none
          | 0xBE =>
              if has66 && !rexW then none else
              match decodeReg8ModRM hasRex rexR rexB afterOp2 with
              | some (_, rm8, reg3, r) =>
                  let dst := regOfNat ((if rexR then 8 else 0) + reg3)
                  mk (.movsx8 sz dst rm8) r
              | none => none
          | 0xBF =>
              if has66 && !rexW then none else
              match decodeRegModRM rexR rexB afterOp2 with
              | some (reg, rm, _, r) => mk (.movsx16 sz reg rm) r
              | none => none
          | 0x1F =>
              match skipModRM afterOp2 with
              | some r => mk .nop r
              | none => none
          | _ =>
              if 0x40 <= op2 && op2 <= 0x4F then
                if has66 && !rexW then none else
                match condCodeOfNat (op2 - 0x40), decodeRegModRM rexR rexB afterOp2 with
                | some cc, some (reg, rm, _, r) => mk (.cmov sz cc reg rm) r
                | _, _ => none
              else if 0x90 <= op2 && op2 <= 0x9F then
                match condCodeOfNat (op2 - 0x90), decodeReg8ModRM hasRex rexR rexB afterOp2 with
                | some cc, some (_, rm, _, r) => mk (.setcc cc rm) r
                | _, _ => none
              else if 0x80 <= op2 && op2 <= 0x8F then
                if has66 then none else
                match condCodeOfNat (op2 - 0x80), readU32 afterOp2 with
                | some cc, some (d32, r) =>
                    let nextPc := pc + (bs.length - r.length)
                    match addRel32 nextPc d32 totalLen with
                    | some target => mk (.jcc cc target) r
                    | none => none
                | _, _ => none
              else none
    | 0xC3 =>
        if has66 then none else mk .ret afterOp
    | 0x90 =>
        -- Intel SDM Vol. 2B (`XCHG`/`NOP`): in 64-bit mode, `0x90` with `REX.B = 1`
        -- (`0x41 0x90`, `0x49 0x90`, ...) encodes `xchg r8d/r8/r8w, eax/rax/ax`, NOT `nop`.
        if rexB then none else mk .nop afterOp
    | 0xEB =>
        if has66 then none else
        match afterOp with
        | relB :: r =>
            let nextPc := pc + (bs.length - r.length)
            match addRel8 nextPc relB.toNat totalLen with
            | some target => mk (.jmp target) r
            | none => none
        | [] => none
    | 0xE9 =>
        if has66 then none else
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
          if has66 then none else
          mk (.push (regOfNat ((if rexB then 8 else 0) + (op - 0x50)))) afterOp
        else if 0x58 <= op && op <= 0x5F then
          if has66 then none else
          mk (.pop (regOfNat ((if rexB then 8 else 0) + (op - 0x58)))) afterOp
        else if 0x70 <= op && op <= 0x7F then
          if has66 then none else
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

/-! ## Control-Flow Program Execution & Top-Level System V ABI Entrypoints -/

@[simp] def findInstr (prog : List DecodedInstr) (pc : Nat) : Option DecodedInstr :=
  match prog with
  | [] => none
  | di :: rest =>
      match Nat.beq di.offset pc with
      | true  => some di
      | false => findInstr rest pc

/-- Execute a decoded program from byte offset `pc` with bounded step fuel.
Returns `some AbiPostState` ONLY when `ret` (`0xC3`) is reached with an empty
callee-save frame stack and uncorrupted `RSP`, and no instruction read a poison flag. -/
@[simp] def execLoop (fuel : Nat) (prog : List DecodedInstr) (pc : Nat)
    (retAddr : BitVec 64) (st : State) : Option AbiPostState :=
  match fuel with
  | 0 => none
  | f + 1 =>
      match findInstr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret =>
              match st.rspDirty, st.stack with
              | false, [] =>
                  some {
                    rax   := st.rax
                    rbx   := st.rbx
                    rbp   := st.rbp
                    r12   := st.r12
                    r13   := st.r13
                    r14   := st.r14
                    r15   := st.r15
                    rsp   := st.rsp + 8#64
                    retPc := retAddr
                    flags := st.flags
                  }
              | _, _ => none
          | .jmp target => execLoop f prog target retAddr st
          | .jcc cc target =>
              match evalCond cc st.flags with
              | none => none
              | some b =>
                  cond b
                    (execLoop f prog target retAddr st)
                    (execLoop f prog di.nextPc retAddr st)
          | other =>
              match execInstr st other with
              | none => none
              | some st' => execLoop f prog di.nextPc retAddr st'

@[simp] def fuelOfProg : List DecodedInstr → Nat
  | [] => Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero)))
  | _ :: xs => Nat.succ (Nat.succ (fuelOfProg xs))

/-- Execute a decoded `Option (List DecodedInstr)` against a full `AbiInitState`. -/
@[simp] def execDecodedAbi : Option (List DecodedInstr) → AbiInitState → Option AbiPostState
  | none, _ => none
  | some prog, init => execLoop (fuelOfProg prog) prog 0 init.retAddr (initStateFromAbi init)

/-- Top-level System V AMD64 execution semantics on raw `.text` machine bytes against
a universally quantified `AbiInitState`. -/
@[simp] def execX86Abi (bytes : List UInt8) (init : AbiInitState) : Option AbiPostState :=
  execDecodedAbi (decodeProgram bytes) init

/-- Full System V AMD64 ABI refinement specification: asserts that executing `bytes` from
`init` terminates cleanly at `ret` with:
- `RAX` matching `NobleSsaSem.evalProgram prog [init.rdi, init.rsi, init.rdx, init.rcx]`,
- all 6 callee-saved GPRs (`RBX, RBP, R12..R15`) preserved bit-for-bit,
- balanced caller stack (`RSP' = rsp0 + 8`) and unmodified return target (`retPc = retAddr`),
- zero poison flag reads and zero stack overflow/underflow. -/
@[simp] def abiRefines (bytes : List UInt8) (prog : NobleSsaSem.Program) (init : AbiInitState) : Prop :=
  ∃ post, execX86Abi bytes init = some post ∧
    post.rax = NobleSsaSem.evalProgram prog [init.rdi, init.rsi, init.rdx, init.rcx] ∧
    post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
    post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
    post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
    post.rsp = init.rsp0 + 8#64 ∧
    post.retPc = init.retAddr

/-- Helper for `execX86Bytes` so `btv_reduce` can substitute ground `decodeProgram bytes` cleanly. -/
@[simp] def execDecodedBytes (dec : Option (List DecodedInstr)) (a b c d : BitVec 64) :
    Option (BitVec 64) :=
  match execDecodedAbi dec (defaultAbiInit a b c d) with
  | some post => some post.rax
  | none => none

/-- Legacy 4-argument execution entrypoint delegating directly to `execX86Abi`
(with poison initial flags and strict stack-balance enforcement). -/
@[simp] def execX86Bytes (bytes : List UInt8) (a b c d : BitVec 64) : Option (BitVec 64) :=
  execDecodedBytes (decodeProgram bytes) a b c d

/-! ## Zero-Axiom Branch Normalization Lemmas -/

@[simp] theorem cond_some_some {α : Type} (c : Bool) (x y : α) :
    cond c (some x) (some y) = some (cond c x y) := by
  cases c <;> rfl

@[simp] theorem ite_some_some {α : Type} (c : Prop) [Decidable c] (x y : α) :
    (if c then some x else some y) = some (if c then x else y) := by
  split <;> rfl

@[simp] theorem cond_same {α : Type} (c : Bool) (x : α) :
    cond c x x = x := by
  cases c <;> rfl

@[simp] theorem cond_abiPost_rax (c : Bool) (x y : AbiPostState) :
    (cond c x y).rax = cond c x.rax y.rax := by cases c <;> rfl
@[simp] theorem cond_abiPost_rbx (c : Bool) (x y : AbiPostState) :
    (cond c x y).rbx = cond c x.rbx y.rbx := by cases c <;> rfl
@[simp] theorem cond_abiPost_rbp (c : Bool) (x y : AbiPostState) :
    (cond c x y).rbp = cond c x.rbp y.rbp := by cases c <;> rfl
@[simp] theorem cond_abiPost_r12 (c : Bool) (x y : AbiPostState) :
    (cond c x y).r12 = cond c x.r12 y.r12 := by cases c <;> rfl
@[simp] theorem cond_abiPost_r13 (c : Bool) (x y : AbiPostState) :
    (cond c x y).r13 = cond c x.r13 y.r13 := by cases c <;> rfl
@[simp] theorem cond_abiPost_r14 (c : Bool) (x y : AbiPostState) :
    (cond c x y).r14 = cond c x.r14 y.r14 := by cases c <;> rfl
@[simp] theorem cond_abiPost_r15 (c : Bool) (x y : AbiPostState) :
    (cond c x y).r15 = cond c x.r15 y.r15 := by cases c <;> rfl
@[simp] theorem cond_abiPost_rsp (c : Bool) (x y : AbiPostState) :
    (cond c x y).rsp = cond c x.rsp y.rsp := by cases c <;> rfl
@[simp] theorem cond_abiPost_retPc (c : Bool) (x y : AbiPostState) :
    (cond c x y).retPc = cond c x.retPc y.retPc := by cases c <;> rfl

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
          n == ``X86_64Sem.cond_some_some || n == ``X86_64Sem.ite_some_some ||
          n == ``X86_64Sem.cond_same then false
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
  -- Reduce concrete `cond true/false` branches directly.
  if fn.constName? == some ``cond && args.size == 4 then
    let c' ← reduceBtvTree args[1]!
    if c'.isConstOf ``Bool.true then
      return ← reduceBtvTree args[2]!
    else if c'.isConstOf ``Bool.false then
      return ← reduceBtvTree args[3]!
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

private def reduceExecAbi (bytesExpr initExpr : Expr) : MetaM Expr := do
  let decCall := mkApp (mkConst ``X86_64Sem.decodeProgram) bytesExpr
  let decVal ← Meta.reduce decCall (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  let execCall := mkApp2 (mkConst ``X86_64Sem.execDecodedAbi) decVal initExpr
  reduceBtvTree execCall

private def reduceBtvSide (e : Expr) : MetaM Expr := do
  -- Stage 1: Fully reduce ground `decodeProgram bytes` (zero free variables).
  let e ←
    if e.isAppOfArity ``X86_64Sem.execX86Abi 2 then
      let args := e.getAppArgs
      return ← reduceExecAbi args[0]! args[1]!
    else if e.isAppOfArity ``X86_64Sem.execX86Bytes 5 then
      let args := e.getAppArgs
      let decCall := mkApp (mkConst ``X86_64Sem.decodeProgram) args[0]!
      let decVal ← Meta.reduce decCall (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      pure (mkApp5 (mkConst ``X86_64Sem.execDecodedBytes) decVal args[1]! args[2]! args[3]! args[4]!)
    else
      pure e
  -- Stage 2: Head-only WHNF stopping at BitVec/Bool/cond primitives.
  reduceBtvTree e

/-- Definitional reduction tactic for both:
1. Full quantified System V ABI goals: `X86_64Sem.abiRefines [...] prog init`
   (or `∀ init, X86_64Sem.abiRefines [...] prog init`)
2. Equality goals: `X86_64Sem.execX86Abi [...] init = ...` or `X86_64Sem.execX86Bytes [...] a b c d = ...`

Emits zero extra axioms (pure definitional equality via `replaceTargetDefEq`), splits `AbiInitState`
into bare `BitVec 64` / `Option Bool` variables, pulls `Option.some` out of conditional branches,
discharges trivial preserved-register `rfl` subgoals, and leaves pure `BitVec 64` equalities for
`all_goals bv_decide`. -/
elab "btv_reduce" : tactic => do
  -- If goal starts with `∀ (init : AbiInitState), ...`, introduce it.
  let g0 ← getMainGoal
  let ty0 ← g0.withContext g0.getType
  if ty0.isForall then
    let dom := ty0.bindingDomain!
    if dom.isConstOf ``X86_64Sem.AbiInitState then
      evalTactic (← `(tactic| intro init))

  let g1 ← getMainGoal
  let isAbiRefines ← g1.withContext do
    let t ← g1.getType
    pure (t.isAppOfArity ``X86_64Sem.abiRefines 3)

  if isAbiRefines then
    -- Destruct `init : AbiInitState` if it is a free variable so `bv_decide` sees bare `BitVec 64` fvars.
    let fvarOpt? ← g1.withContext do
      let t ← g1.getType
      let initE := t.getAppArgs[2]!
      pure initE.fvarId?
    if let some fv := fvarOpt? then
      let subgoals ← g1.cases fv
      replaceMainGoal (subgoals.toList.map (·.mvarId))

    let g ← getMainGoal
    g.withContext do
      let target ← g.getType
      let args := target.getAppArgs
      let bytesE := args[0]!
      let progE := args[1]!
      let initE := args[2]!
      let execRed ← reduceExecAbi bytesE initE
      let rdiE ← reduceBtvTree (mkProj ``X86_64Sem.AbiInitState 0 initE)
      let rsiE ← reduceBtvTree (mkProj ``X86_64Sem.AbiInitState 1 initE)
      let rdxE ← reduceBtvTree (mkProj ``X86_64Sem.AbiInitState 2 initE)
      let rcxE ← reduceBtvTree (mkProj ``X86_64Sem.AbiInitState 3 initE)
      let rbx0E ← reduceBtvTree (mkProj ``X86_64Sem.AbiInitState 9 initE)
      let rbp0E ← reduceBtvTree (mkProj ``X86_64Sem.AbiInitState 10 initE)
      let r12_0E ← reduceBtvTree (mkProj ``X86_64Sem.AbiInitState 11 initE)
      let r13_0E ← reduceBtvTree (mkProj ``X86_64Sem.AbiInitState 12 initE)
      let r14_0E ← reduceBtvTree (mkProj ``X86_64Sem.AbiInitState 13 initE)
      let r15_0E ← reduceBtvTree (mkProj ``X86_64Sem.AbiInitState 14 initE)
      let rsp0E ← reduceBtvTree (mkProj ``X86_64Sem.AbiInitState 15 initE)
      let retAddrE ← reduceBtvTree (mkProj ``X86_64Sem.AbiInitState 16 initE)
      let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
      let nilBv := mkApp (mkConst ``List.nil [0]) bv64
      let argList :=
        mkApp3 (mkConst ``List.cons [0]) bv64 rdiE
          (mkApp3 (mkConst ``List.cons [0]) bv64 rsiE
            (mkApp3 (mkConst ``List.cons [0]) bv64 rdxE
              (mkApp3 (mkConst ``List.cons [0]) bv64 rcxE nilBv)))
      let specRed ← reduceBtvTree (mkApp2 (mkConst ``NobleSsaSem.evalProgram) progE argList)
      let postTy := mkConst ``X86_64Sem.AbiPostState
      let eightBv := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 8)
      let rspExp ← mkAppM ``HAdd.hAdd #[rsp0E, eightBv]
      let body ← withLocalDeclD `post postTy fun post => do
        let somePost := mkApp2 (mkConst ``Option.some [0]) postTy post
        let c0 ← mkEq execRed somePost
        let c1 ← mkEq (mkProj ``X86_64Sem.AbiPostState 0 post) specRed
        let c2 ← mkEq (mkProj ``X86_64Sem.AbiPostState 1 post) rbx0E
        let c3 ← mkEq (mkProj ``X86_64Sem.AbiPostState 2 post) rbp0E
        let c4 ← mkEq (mkProj ``X86_64Sem.AbiPostState 3 post) r12_0E
        let c5 ← mkEq (mkProj ``X86_64Sem.AbiPostState 4 post) r13_0E
        let c6 ← mkEq (mkProj ``X86_64Sem.AbiPostState 5 post) r14_0E
        let c7 ← mkEq (mkProj ``X86_64Sem.AbiPostState 6 post) r15_0E
        let c8 ← mkEq (mkProj ``X86_64Sem.AbiPostState 7 post) rspExp
        let c9 ← mkEq (mkProj ``X86_64Sem.AbiPostState 8 post) retAddrE
        let conj :=
          mkAnd c0 (mkAnd c1 (mkAnd c2 (mkAnd c3 (mkAnd c4 (mkAnd c5 (mkAnd c6 (mkAnd c7 (mkAnd c8 c9))))))))
        mkLambdaFVars #[post] conj
      let newTarget := mkApp2 (mkConst ``Exists [1]) postTy body
      let g' ← g.replaceTargetDefEq newTarget
      replaceMainGoal [g']

    evalTactic (← `(tactic|
      try simp only [X86_64Sem.cond_some_some, X86_64Sem.ite_some_some]))
    evalTactic (← `(tactic|
      try refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))
    evalTactic (← `(tactic|
      all_goals (try simp only [
        X86_64Sem.cond_abiPost_rax, X86_64Sem.cond_abiPost_rbx,
        X86_64Sem.cond_abiPost_rbp, X86_64Sem.cond_abiPost_r12,
        X86_64Sem.cond_abiPost_r13, X86_64Sem.cond_abiPost_r14,
        X86_64Sem.cond_abiPost_r15, X86_64Sem.cond_abiPost_rsp,
        X86_64Sem.cond_abiPost_retPc, X86_64Sem.cond_same])))
    evalTactic (← `(tactic| all_goals (try with_reducible rfl)))
  else
    let g ← getMainGoal
    g.withContext do
      let target ← g.getType
      let some (_, lhs, rhs) := target.eq?
        | throwError "btv_reduce expects an `abiRefines` or equality goal"
      let lhs' ← reduceBtvSide lhs
      let rhs' ← reduceBtvSide rhs
      let newTarget ← mkEq lhs' rhs'
      let g' ← g.replaceTargetDefEq newTarget
      replaceMainGoal [g']
    evalTactic (← `(tactic|
      try simp only [X86_64Sem.cond_some_some, X86_64Sem.ite_some_some, Option.some.injEq]))

/-- One-line end-to-end BTV proof tactic: reduces machine bytes & SSA AST definitionally (`btv_reduce`),
then discharges via `rfl`, fast LRAT-checked `bv_decide`, `grind` (for 64-bit polynomial factoring),
or full `bv_decide`. Uses ONLY standard axioms + `bv_decide` LRAT axiom. -/
macro "btv_prove" : tactic =>
  `(tactic| (btv_reduce; all_goals (first | (with_reducible rfl) | decide | bv_decide (config := { timeout := 2 }) | grind | bv_decide)))

end BtvTactic

/-! ## Core x86_64 Flag, Poison & System V ABI Soundness Theorems -/

/-- `CMP a, b` sets `SF != OF` iff `a <s b` (signed 64-bit less-than). -/
theorem cmp64_l_iff_slt (a b : BitVec 64) :
    evalCond .l (subFlags a b) = some (BitVec.slt a b) := by
  dsimp
  congr 1
  bv_decide

/-- `CMP a, b` sets `CF` iff `a <u b` (unsigned 64-bit less-than). -/
theorem cmp64_b_iff_ult (a b : BitVec 64) :
    evalCond .b (subFlags a b) = some (BitVec.ult a b) := by
  rfl

/-- `CMP a, b` sets `!ZF && (SF == OF)` iff `b <s a` (signed 64-bit greater-than). -/
theorem cmp64_g_iff_sgt (a b : BitVec 64) :
    evalCond .g (subFlags a b) = some (BitVec.slt b a) := by
  dsimp
  congr 1
  bv_decide

/-- `TEST a, a` sets `SF` iff `a <s 0`. -/
theorem test64_self_s_iff_slt_zero (a : BitVec 64) :
    evalCond .s (logicFlags (a &&& a)) = some (BitVec.slt a 0#64) := by
  dsimp
  congr 1
  bv_decide

/-- 32-bit `xorl %eax, %eax` zero-extends to `0#64` in `RAX` (legacy entrypoint). -/
theorem xorl_eax_eax_zeroes_rax (a b c d : BitVec 64) :
    execX86Bytes [0x31, 0xC0, 0xC3] a b c d = some 0#64 := by
  btv_reduce
  decide

/-- Full System V ABI proof: `xorl %eax, %eax; ret` refines `return 0` for all `AbiInitState`. -/
theorem xorl_eax_eax_abiRefines (init : AbiInitState) :
    abiRefines [0x31, 0xC0, 0xC3] ({ stmts := [], ret := .imm 0#64 } : NobleSsaSem.Program) init := by
  btv_reduce
  all_goals bv_decide

/-- Full System V ABI proof with callee-save `push %rbx; ...; pop %rbx; ret`. -/
theorem callee_save_push_pop_abiRefines (init : AbiInitState) :
    -- push %rbx (53); mov %rdi, %rbx (48 89 FB); add %rsi, %rbx (48 01 F3);
    -- mov %rbx, %rax (48 89 D8); pop %rbx (5B); ret (C3)
    abiRefines
      [0x53, 0x48, 0x89, 0xFB, 0x48, 0x01, 0xF3, 0x48, 0x89, 0xD8, 0x5B, 0xC3]
      ({ stmts := [.bin 4 .add (.var 0) (.var 1)], ret := .var 4 } : NobleSsaSem.Program)
      init := by
  btv_reduce
  all_goals bv_decide

/-! ## Negative Soundness Theorems (Hostile ABI & Poison-Flag Patterns Refuted) -/

/-- Negative (a): clobbering callee-saved `%rbx` (`mov $42, %ebx; mov %rdi, %rax; ret`)
is refuted under universally quantified `AbiInitState`. -/
theorem neg_rbx_clobber_refuted :
    ¬ (∀ init : AbiInitState,
        abiRefines
          [0xBB, 0x2A, 0x00, 0x00, 0x00, 0x48, 0x89, 0xF8, 0xC3]
          ({ stmts := [], ret := .var 0 } : NobleSsaSem.Program)
          init) := by
  intro h
  have h0 := h (defaultAbiInit 0#64 0#64 0#64 0#64)
  rcases h0 with ⟨post, hexec, _, hrbx, _⟩
  simp [execX86Abi, defaultAbiInit] at hexec
  rw [← hexec] at hrbx
  exact absurd hrbx (by decide)

/-- Negative (b): unbalanced `push %rbx; ret` fails closed (`execX86Abi = none`). -/
theorem neg_unbalanced_push_ret_refuted :
    ¬ (∀ init : AbiInitState,
        abiRefines
          [0x53, 0x48, 0x89, 0xF8, 0xC3]
          ({ stmts := [], ret := .var 0 } : NobleSsaSem.Program)
          init) := by
  intro h
  have h0 := h (defaultAbiInit 0#64 0#64 0#64 0#64)
  rcases h0 with ⟨post, hexec, _⟩
  simp [execX86Abi, defaultAbiInit] at hexec

/-- Negative (c): reading uninitialized caller-saved `%r8` (`add %r8, %rdi; mov %rdi, %rax; ret`)
is refuted under universally quantified `AbiInitState`. -/
theorem neg_uninit_r8_read_refuted :
    ¬ (∀ init : AbiInitState,
        abiRefines
          [0x4C, 0x01, 0xC7, 0x48, 0x89, 0xF8, 0xC3]
          ({ stmts := [], ret := .var 0 } : NobleSsaSem.Program)
          init) := by
  intro h
  have h0 := h { defaultAbiInit 0#64 0#64 0#64 0#64 with r8_0 := 1#64 }
  rcases h0 with ⟨post, hexec, hrax, _⟩
  simp [execX86Abi, defaultAbiInit] at hexec
  rw [← hexec] at hrax
  exact absurd hrax (by decide)

/-- Negative (d): reading poison `OF` after `shl $2, %rdi; cmovo %rsi, %rax; ret`
fails closed (`execX86Abi = none`). -/
theorem neg_poison_of_read_refuted :
    ¬ (∀ init : AbiInitState,
        abiRefines
          [0x48, 0xC1, 0xE7, 0x02, 0x48, 0x89, 0xF8, 0x48, 0x0F, 0x40, 0xC6, 0xC3]
          ({ stmts := [.bin 4 .shl (.var 0) (.imm 2#64)], ret := .var 4 } : NobleSsaSem.Program)
          init) := by
  intro h
  have h0 := h (defaultAbiInit 0#64 0#64 0#64 0#64)
  rcases h0 with ⟨post, hexec, _⟩
  simp [execX86Abi, defaultAbiInit] at hexec

/-! ## Decoder Prefix Hardening Theorems (`R37-P0-1`, Pure Kernel / 0 Extra Axioms) -/

/-- Negative (e): `0x41 0x90` (`xchg %r8d, %eax`, `REX.B = 1`) MUST be rejected, never decoded as `.nop`. -/
theorem neg_rexB_nop_41_90_rejected :
    decodeOne 0 2 [0x41, 0x90] = none := rfl

/-- Negative (f): `0x49 0x90` (`xchg %r8, %rax`, `REX.W = 1, REX.B = 1`) MUST be rejected, never decoded as `.nop`. -/
theorem neg_rexB_nop_49_90_rejected :
    decodeOne 0 2 [0x49, 0x90] = none := rfl

/-- Negative (g): `0x66 0x41 0x90` / `0x66 0x49 0x90` (`REX.B = 1` with `0x66`) MUST be rejected. -/
theorem neg_66_rexB_nop_rejected :
    decodeOne 0 3 [0x66, 0x41, 0x90] = none ∧
    decodeOne 0 3 [0x66, 0x49, 0x90] = none := ⟨rfl, rfl⟩

/-- Negative (h): full execution rejects `0x41 0x90 0xC3` and `0x49 0x90 0xC3` for every `AbiInitState`. -/
theorem neg_rexB_nop_exec_rejected (init : AbiInitState) :
    execX86Abi [0x41, 0x90, 0xC3] init = none ∧
    execX86Abi [0x49, 0x90, 0xC3] init = none := ⟨rfl, rfl⟩

/-- Negative (i): 16-bit operand-size override `0x66` on `push`/`pop` (`0x50..0x5F`) MUST be rejected. -/
theorem neg_66_push_pop_rejected :
    decodeOne 0 2 [0x66, 0x53] = none ∧
    decodeOne 0 2 [0x66, 0x5B] = none := ⟨rfl, rfl⟩

/-- Positive: true architectural NOP encodings `[0x90]`, `[0x66, 0x90]`, and `[0x48, 0x90]` (`REX.B = 0`)
decode cleanly to `.nop`. -/
theorem pos_true_nops_decode :
    decodeOne 0 1 [0x90] = some ({ offset := 0, nextPc := 1, instr := .nop }, []) ∧
    decodeOne 0 2 [0x66, 0x90] = some ({ offset := 0, nextPc := 2, instr := .nop }, []) ∧
    decodeOne 0 2 [0x48, 0x90] = some ({ offset := 0, nextPc := 2, instr := .nop }, []) :=
  ⟨rfl, rfl, rfl⟩

/-! ## Round-39 Regression Theorems (`R38-P1-4` 16-bit Shift CF & `R38-P2-1` `0F 1F /0`, Pure Kernel) -/

/-- `R38-P1-4` (imm): 16-bit `SHL` and `SHR` immediate counts `15`, `16`, `17` fed into `jb`:
count `15` defines `CF = some ...` and `jb` succeeds; counts `16` and `17` poison `CF = none`
and `jb` fails closed (`none`). `SAR` remains separate (`count = 16` still defines `CF`). -/
theorem r38_p1_4_shift16_imm_cf_boundary :
    -- shlw $15/$16/$17, %di; jb +2; xor %eax, %eax; ret (bit 1 of 0x0002 is shifted out at count 15 -> CF=true)
    ((execShift16 .shl 0x0002#16 (.imm 15) (initStateFromAbi (defaultAbiInit 0x0002#64 0#64 0#64 0#64))).2.cf = some true) ∧
    ((execX86Abi [0x66, 0xC1, 0xE7, 0x0F, 0x72, 0x02, 0x31, 0xC0, 0xC3]
        (defaultAbiInit 0x0002#64 0#64 0#64 0#64)).isSome = true) ∧
    ((execShift16 .shl 0x0002#16 (.imm 16) (initStateFromAbi (defaultAbiInit 0x0002#64 0#64 0#64 0#64))).2.cf = none) ∧
    (execX86Abi [0x66, 0xC1, 0xE7, 0x10, 0x72, 0x02, 0x31, 0xC0, 0xC3]
        (defaultAbiInit 0x0002#64 0#64 0#64 0#64) = none) ∧
    ((execShift16 .shl 0x0002#16 (.imm 17) (initStateFromAbi (defaultAbiInit 0x0002#64 0#64 0#64 0#64))).2.cf = none) ∧
    (execX86Abi [0x66, 0xC1, 0xE7, 0x11, 0x72, 0x02, 0x31, 0xC0, 0xC3]
        (defaultAbiInit 0x0002#64 0#64 0#64 0#64) = none) ∧
    -- shrw $15/$16/$17, %di; jb +2; xor %eax, %eax; ret (bit 14 of 0x4000 is shifted out at count 15 -> CF=true)
    ((execShift16 .shr 0x4000#16 (.imm 15) (initStateFromAbi (defaultAbiInit 0x4000#64 0#64 0#64 0#64))).2.cf = some true) ∧
    ((execX86Abi [0x66, 0xC1, 0xEF, 0x0F, 0x72, 0x02, 0x31, 0xC0, 0xC3]
        (defaultAbiInit 0x4000#64 0#64 0#64 0#64)).isSome = true) ∧
    ((execShift16 .shr 0x4000#16 (.imm 16) (initStateFromAbi (defaultAbiInit 0x4000#64 0#64 0#64 0#64))).2.cf = none) ∧
    (execX86Abi [0x66, 0xC1, 0xEF, 0x10, 0x72, 0x02, 0x31, 0xC0, 0xC3]
        (defaultAbiInit 0x4000#64 0#64 0#64 0#64) = none) ∧
    ((execShift16 .shr 0x4000#16 (.imm 17) (initStateFromAbi (defaultAbiInit 0x4000#64 0#64 0#64 0#64))).2.cf = none) ∧
    (execX86Abi [0x66, 0xC1, 0xEF, 0x11, 0x72, 0x02, 0x31, 0xC0, 0xC3]
        (defaultAbiInit 0x4000#64 0#64 0#64 0#64) = none) ∧
    -- sarw $16, %di remains defined (CF = sign bit)
    ((execShift16 .sar 0x8000#16 (.imm 16) (initStateFromAbi (defaultAbiInit 0x8000#64 0#64 0#64 0#64))).2.cf = some true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `R38-P1-4` (`CL`): 16-bit `SHL` and `SHR` via `%cl` for counts `15`, `16`, `17` fed into `jb`:
count `15` defines `CF = some ...` and `jb` succeeds; counts `16` and `17` poison `CF = none`
and `jb` fails closed (`none`). `SAR` remains separate (`count = 16` still defines `CF`). -/
theorem r38_p1_4_shift16_cl_cf_boundary :
    -- shlw %cl, %di; jb +2; xor %eax, %eax; ret
    ((execShift16 .shl 0x0002#16 .cl (initStateFromAbi (defaultAbiInit 0x0002#64 0#64 0#64 15#64))).2.cf = some true) ∧
    ((execX86Abi [0x66, 0xD3, 0xE7, 0x72, 0x02, 0x31, 0xC0, 0xC3]
        (defaultAbiInit 0x0002#64 0#64 0#64 15#64)).isSome = true) ∧
    ((execShift16 .shl 0x0002#16 .cl (initStateFromAbi (defaultAbiInit 0x0002#64 0#64 0#64 16#64))).2.cf = none) ∧
    (execX86Abi [0x66, 0xD3, 0xE7, 0x72, 0x02, 0x31, 0xC0, 0xC3]
        (defaultAbiInit 0x0002#64 0#64 0#64 16#64) = none) ∧
    ((execShift16 .shl 0x0002#16 .cl (initStateFromAbi (defaultAbiInit 0x0002#64 0#64 0#64 17#64))).2.cf = none) ∧
    (execX86Abi [0x66, 0xD3, 0xE7, 0x72, 0x02, 0x31, 0xC0, 0xC3]
        (defaultAbiInit 0x0002#64 0#64 0#64 17#64) = none) ∧
    -- shrw %cl, %di; jb +2; xor %eax, %eax; ret
    ((execShift16 .shr 0x4000#16 .cl (initStateFromAbi (defaultAbiInit 0x4000#64 0#64 0#64 15#64))).2.cf = some true) ∧
    ((execX86Abi [0x66, 0xD3, 0xEF, 0x72, 0x02, 0x31, 0xC0, 0xC3]
        (defaultAbiInit 0x4000#64 0#64 0#64 15#64)).isSome = true) ∧
    ((execShift16 .shr 0x4000#16 .cl (initStateFromAbi (defaultAbiInit 0x4000#64 0#64 0#64 16#64))).2.cf = none) ∧
    (execX86Abi [0x66, 0xD3, 0xEF, 0x72, 0x02, 0x31, 0xC0, 0xC3]
        (defaultAbiInit 0x4000#64 0#64 0#64 16#64) = none) ∧
    ((execShift16 .shr 0x4000#16 .cl (initStateFromAbi (defaultAbiInit 0x4000#64 0#64 0#64 17#64))).2.cf = none) ∧
    (execX86Abi [0x66, 0xD3, 0xEF, 0x72, 0x02, 0x31, 0xC0, 0xC3]
        (defaultAbiInit 0x4000#64 0#64 0#64 17#64) = none) ∧
    -- sarw %cl, %di with cl=16 remains defined
    ((execShift16 .sar 0x8000#16 .cl (initStateFromAbi (defaultAbiInit 0x8000#64 0#64 0#64 16#64))).2.cf = some true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `R38-P2-1`: Multi-byte NOP `0F 1F /0` requires ModRM `reg == 0`: `/1` encodings fail closed
(`none`), while true `/0` encodings decode to `.nop`. -/
theorem r38_p2_1_multibyte_nop_modrm_reg0 :
    decodeOne 0 3 [0x0F, 0x1F, 0x08] = none ∧
    decodeOne 0 4 [0x0F, 0x1F, 0x48, 0x00] = none ∧
    decodeOne 0 5 [0x66, 0x0F, 0x1F, 0x48, 0x00] = none ∧
    decodeOne 0 3 [0x0F, 0x1F, 0x00] = some ({ offset := 0, nextPc := 3, instr := .nop }, []) ∧
    decodeOne 0 5 [0x0F, 0x1F, 0x44, 0x00, 0x00] = some ({ offset := 0, nextPc := 5, instr := .nop }, []) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end X86_64Sem
