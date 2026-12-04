import Lean
import Std.Tactic.BVDecide
import NobleMemSem

/-!
# Formal x86_64 Byte-Addressed Memory, Frame-Condition & Loop Semantics (`GPU-HW-47A`)

Extends Noble's verified System V AMD64 machine-byte decoder & execution semantics
(`X86_64Sem`) to:
- **Byte-addressed caller memory** `mem : NobleMemSem.Mem` (`BitVec 64 → UInt8`) with
  little-endian 1/2/4/8-byte loads and stores.
- **Fail-closed frame-checked memory access**: every memory read must lie inside
  `init.readable ++ writable` (or the callee's allocated local stack scratch strictly below
  `init.rsp0`), and every memory write must lie inside `writable` (or local stack scratch).
  Any out-of-bounds or out-of-frame access sets a sticky `fault := true` flag so `ret`
  fails closed returning `none`, AND writes outside `writable` never mutate caller `mem`.
- **Universal caller-memory frame meta-theorem (`execX86MemAbi_frame_preserved`)**:
  for EVERY x86_64 program, ANY successful execution (`execX86MemAbi ... = some post`)
  automatically satisfies `NobleMemSem.memFramePreserved init.mem0 post.mem writable`.
- **Real LLVM 21 `-O3` + `llc -O2` memory & loop encodings**:
  - Byte/word/dword/qword loads & stores (`0F B6`, `0F B7`, `0F BE`, `0F BF`, `63`, `8A`, `8B`,
    `88`, `89`, `C6 /0`, `C7 /0`) with full ModRM + SIB + disp8/disp32 addressing.
  - Memory-operand ALU/test/inc/dec/not/neg/imul/cmov/setcc (`00..3B`, `80/81/83`, `84/85`,
    `F6/F7`, `FE/FF`, `0F AF`, `6B/69`, `0F 40..4F`, `0F 90..9F`).
  - Multi-byte NOPs including LLVM's `66 2E 0F 1F ...` (`nopw %cs:(%rax,%rax)`), `0F 1F ...`,
    `66 0F 1F ...`, `66 90`, `90`, and `endbr64` (`F3 0F 1E FA`).
  - Forward & backward loop branches (`70..7F`, `0F 80..8F`, `EB`, `E9`) with explicit step fuel.
  - Balanced local stack frames (`push`/`pop` + `sub $imm, %rsp` / `add $imm, %rsp` below `rsp0`).
- **Full `GPU-HW-45C` System V AMD64 & Intel SDM poison-flag invariants**:
  universally quantified `MemAbiInitState` (all 17 GPRs + 4 `Option Bool` poison flags +
  arbitrary `mem0 : BitVec 64 → UInt8` + `readable` slices), callee-saved `RBX/RBP/R12..R15`
  preservation, balanced `RSP' = RSP + 8`, intact `retAddr`, exact byte-level memory equivalence,
  and explicit caller-memory frame preservation.

Verified with zero `sorryAx` in pinned Lean 4.35.0.
-/

namespace X86_64MemSem

open NobleMemSem

/-! ## Registers, Operand Sizes, Condition Codes, and Memory Operands -/

inductive Reg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving Repr, DecidableEq

inductive Reg8 where
  | lo (r : Reg)
  | hi (r : Reg)
  deriving Repr, DecidableEq

inductive OpSize where
  | w32
  | w64
  deriving Repr, DecidableEq

inductive ShiftSize where
  | w16
  | w32
  | w64
  deriving Repr, DecidableEq

inductive CondCode where
  | o  | no | b  | ae | e  | ne | be | a
  | s  | ns | l  | ge | le | g
  deriving Repr, DecidableEq

inductive AluOp where
  | add | or | and | sub | xor | cmp
  deriving Repr, DecidableEq

inductive ShiftOp where
  | rol | ror | shl | shr | sar
  deriving Repr, DecidableEq

inductive ShiftCount where
  | imm (k : Nat)
  | cl
  deriving Repr, DecidableEq

/-- Effective address `[base + (index << scaleShift) + disp]` for `LEA` and memory operands. -/
structure MemAddr where
  base  : Option Reg
  index : Option (Reg × Nat)
  disp  : Option (BitVec 64)
  deriving Repr, DecidableEq

/-- Decoded x86_64 machine instructions (full scalar set + byte/word memory & loop ops). -/
inductive X86MemInstr where
  -- Register-register & register-immediate
  | movRR      (sz : OpSize) (dst src : Reg)
  | movImm     (sz : OpSize) (dst : Reg) (imm : BitVec 64)
  | mov8RR     (dst src : Reg8)
  | mov8Imm    (dst : Reg8) (imm : BitVec 8)
  | movzx8     (dst : Reg) (src : Reg8)
  | movzx16    (dst src : Reg)
  | movsx8     (sz : OpSize) (dst : Reg) (src : Reg8)
  | movsx16    (sz : OpSize) (dst : Reg) (src : Reg)
  | movsxd     (dst src : Reg)
  | lea        (sz : OpSize) (dst : Reg) (ea : MemAddr)
  | aluRR      (sz : OpSize) (op : AluOp) (dst src : Reg)
  | aluRI      (sz : OpSize) (op : AluOp) (dst : Reg) (imm : BitVec 64)
  | alu8RR     (op : AluOp) (dst src : Reg8)
  | alu8RI     (op : AluOp) (dst : Reg8) (imm : BitVec 8)
  | testRR     (sz : OpSize) (lhs rhs : Reg)
  | testRI     (sz : OpSize) (lhs : Reg) (imm : BitVec 64)
  | test8RR    (lhs rhs : Reg8)
  | test8RI    (lhs : Reg8) (imm : BitVec 8)
  | imul2      (sz : OpSize) (dst src : Reg)
  | imul3      (sz : OpSize) (dst src : Reg) (imm : BitVec 64)
  | neg        (sz : OpSize) (dst : Reg)
  | neg8       (dst : Reg8)
  | not        (sz : OpSize) (dst : Reg)
  | not8       (dst : Reg8)
  | inc        (sz : OpSize) (dst : Reg)
  | dec        (sz : OpSize) (dst : Reg)
  | inc8       (dst : Reg8)
  | dec8       (dst : Reg8)
  | shift      (sz : ShiftSize) (op : ShiftOp) (dst : Reg) (cnt : ShiftCount)
  | cmov       (sz : OpSize) (cc : CondCode) (dst src : Reg)
  | setcc      (cc : CondCode) (dst : Reg8)
  -- Memory loads
  | load       (sz : OpSize) (dst : Reg) (ea : MemAddr)
  | load16     (dst : Reg) (ea : MemAddr)
  | load8      (dst : Reg8) (ea : MemAddr)
  | loadZx8    (dst : Reg) (ea : MemAddr)
  | loadZx16   (dst : Reg) (ea : MemAddr)
  | loadSx8    (sz : OpSize) (dst : Reg) (ea : MemAddr)
  | loadSx16   (sz : OpSize) (dst : Reg) (ea : MemAddr)
  | loadSxd    (dst : Reg) (ea : MemAddr)
  -- Memory stores
  | store      (sz : OpSize) (ea : MemAddr) (src : Reg)
  | store16    (ea : MemAddr) (src : Reg)
  | store8     (ea : MemAddr) (src : Reg8)
  | storeImm   (sz : OpSize) (ea : MemAddr) (imm : BitVec 64)
  | store16Imm (ea : MemAddr) (imm : BitVec 16)
  | store8Imm  (ea : MemAddr) (imm : BitVec 8)
  -- Memory-operand ALU / Test / Inc / Dec / Neg / Not / Imul / Cmov / Setcc
  | aluRM      (sz : OpSize) (op : AluOp) (dst : Reg) (ea : MemAddr)
  | aluMR      (sz : OpSize) (op : AluOp) (ea : MemAddr) (src : Reg)
  | aluMI      (sz : OpSize) (op : AluOp) (ea : MemAddr) (imm : BitVec 64)
  | alu8RM     (op : AluOp) (dst : Reg8) (ea : MemAddr)
  | alu8MR     (op : AluOp) (ea : MemAddr) (src : Reg8)
  | alu8MI     (op : AluOp) (ea : MemAddr) (imm : BitVec 8)
  | testMR     (sz : OpSize) (ea : MemAddr) (src : Reg)
  | testMI     (sz : OpSize) (ea : MemAddr) (imm : BitVec 64)
  | test8MR    (ea : MemAddr) (src : Reg8)
  | test8MI    (ea : MemAddr) (imm : BitVec 8)
  | incM       (sz : OpSize) (ea : MemAddr)
  | decM       (sz : OpSize) (ea : MemAddr)
  | inc8M      (ea : MemAddr)
  | dec8M      (ea : MemAddr)
  | negM       (sz : OpSize) (ea : MemAddr)
  | neg8M      (ea : MemAddr)
  | notM       (sz : OpSize) (ea : MemAddr)
  | not8M      (ea : MemAddr)
  | imul2M     (sz : OpSize) (dst : Reg) (ea : MemAddr)
  | imul3M     (sz : OpSize) (dst : Reg) (ea : MemAddr) (imm : BitVec 64)
  | cmovM      (sz : OpSize) (cc : CondCode) (dst : Reg) (ea : MemAddr)
  | setccM     (cc : CondCode) (ea : MemAddr)
  -- Control flow & stack
  | jcc        (cc : CondCode) (targetPc : Nat)
  | jmp        (targetPc : Nat)
  | push       (src : Reg)
  | pop        (dst : Reg)
  | nop
  | ret
  deriving Repr, DecidableEq

structure DecodedMemInstr where
  offset : Nat
  nextPc : Nat
  instr  : X86MemInstr
  deriving Repr, DecidableEq

/-- Architectural condition flags (`none` = Intel SDM undefined/poison). -/
structure Flags where
  zf : Option Bool
  sf : Option Bool
  of : Option Bool
  cf : Option Bool
  deriving Repr, DecidableEq

/-- Universally quantified System V AMD64 initial state with arbitrary caller memory `mem0`
and explicitly permitted read-only slice regions `readable`. -/
structure MemAbiInitState where
  rdi      : BitVec 64
  rsi      : BitVec 64
  rdx      : BitVec 64
  rcx      : BitVec 64
  rax0     : BitVec 64
  r8_0     : BitVec 64
  r9_0     : BitVec 64
  r10_0    : BitVec 64
  r11_0    : BitVec 64
  rbx0     : BitVec 64
  rbp0     : BitVec 64
  r12_0    : BitVec 64
  r13_0    : BitVec 64
  r14_0    : BitVec 64
  r15_0    : BitVec 64
  rsp0     : BitVec 64
  retAddr  : BitVec 64
  zf0      : Option Bool
  sf0      : Option Bool
  of0      : Option Bool
  cf0      : Option Bool
  mem0     : Mem
  readable : List MemRange

/-- Observable System V AMD64 post-execution state upon cleanly returning via `ret` (`0xC3`). -/
structure MemAbiPostState where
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
  mem   : Mem

/-- Full architectural execution state with frame-checked caller memory & local stack scratch. -/
structure MemState where
  rax        : BitVec 64
  rcx        : BitVec 64
  rdx        : BitVec 64
  rbx        : BitVec 64
  rsp        : BitVec 64
  rbp        : BitVec 64
  rsi        : BitVec 64
  rdi        : BitVec 64
  r8         : BitVec 64
  r9         : BitVec 64
  r10        : BitVec 64
  r11        : BitVec 64
  r12        : BitVec 64
  r13        : BitVec 64
  r14        : BitVec 64
  r15        : BitVec 64
  flags      : Flags
  mem        : Mem
  stackMem   : Mem
  rsp0       : BitVec 64
  stackAlloc : Nat
  stack      : List (BitVec 64)
  rspDirty   : Bool
  fault      : Bool
  readable   : List MemRange
  writable   : List MemRange

@[simp] def emptyMem : Mem := fun _ => 0

@[simp] def initMemStateFromAbi (writable : List MemRange) (init : MemAbiInitState) : MemState :=
  { rax := init.rax0, rcx := init.rcx, rdx := init.rdx, rbx := init.rbx0,
    rsp := init.rsp0, rbp := init.rbp0, rsi := init.rsi, rdi := init.rdi,
    r8  := init.r8_0, r9  := init.r9_0, r10 := init.r10_0, r11 := init.r11_0,
    r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
    flags := { zf := init.zf0, sf := init.sf0, of := init.of0, cf := init.cf0 },
    mem := init.mem0,
    stackMem := emptyMem,
    rsp0 := init.rsp0,
    stackAlloc := 0,
    stack := [],
    rspDirty := false,
    fault := false,
    readable := init.readable,
    writable := writable }

/-- Initialize `MemState` from universally quantified `MemAbiInitState` AND arbitrary
initial local stack scratch memory `stackMem0 : Mem` (never hardcoded `emptyMem`),
preventing proofs that rely on uninitialized local stack slots being zero-filled. -/
@[simp] def initMemStateFromAbiWithStack (writable : List MemRange) (stackMem0 : Mem)
    (init : MemAbiInitState) : MemState :=
  { initMemStateFromAbi writable init with stackMem := stackMem0 }

/-- Current active local stack usage in bytes (`push` qwords plus `sub $N, %rsp` local scratch). -/
@[simp] def curStackBytes (st : MemState) : Nat :=
  st.stack.length * 8 + st.stackAlloc

/-- Convenience concrete `MemAbiInitState` (zeroed non-argument GPRs, poison initial flags). -/
@[simp] def defaultMemAbiInit (rdi rsi rdx rcx : BitVec 64)
    (mem0 : Mem := emptyMem) (readable : List MemRange := []) : MemAbiInitState :=
  { rdi := rdi, rsi := rsi, rdx := rdx, rcx := rcx,
    rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
    rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
    rsp0 := 0x00007FFFFFFFE000#64, retAddr := 0x0000000000401000#64,
    zf0 := none, sf0 := none, of0 := none, cf0 := none,
    mem0 := mem0, readable := readable }

/-! ## Register Accessors & Effective Address Calculation -/

@[simp] def getReg64 (st : MemState) : Reg → BitVec 64
  | .rax => st.rax | .rcx => st.rcx | .rdx => st.rdx | .rbx => st.rbx
  | .rsp => st.rsp | .rbp => st.rbp | .rsi => st.rsi | .rdi => st.rdi
  | .r8  => st.r8  | .r9  => st.r9  | .r10 => st.r10 | .r11 => st.r11
  | .r12 => st.r12 | .r13 => st.r13 | .r14 => st.r14 | .r15 => st.r15

@[simp] def setReg64 (st : MemState) (r : Reg) (v : BitVec 64) : MemState :=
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

@[simp] def getReg32 (st : MemState) (r : Reg) : BitVec 32 :=
  BitVec.extractLsb' 0 32 (getReg64 st r)

@[simp] def setReg32 (st : MemState) (r : Reg) (v : BitVec 32) : MemState :=
  setReg64 st r (BitVec.zeroExtend 64 v)

@[simp] def getReg16 (st : MemState) (r : Reg) : BitVec 16 :=
  BitVec.extractLsb' 0 16 (getReg64 st r)

@[simp] def setReg16 (st : MemState) (r : Reg) (v : BitVec 16) : MemState :=
  setReg64 st r ((getReg64 st r &&& 0xFFFFFFFFFFFF0000#64) ||| BitVec.zeroExtend 64 v)

@[simp] def getReg8 (st : MemState) : Reg8 → BitVec 8
  | .lo r => BitVec.extractLsb' 0 8 (getReg64 st r)
  | .hi r => BitVec.extractLsb' 8 8 (getReg64 st r)

@[simp] def setReg8 (st : MemState) (r : Reg8) (v : BitVec 8) : MemState :=
  match r with
  | .lo reg =>
      setReg64 st reg ((getReg64 st reg &&& 0xFFFFFFFFFFFFFF00#64) ||| BitVec.zeroExtend 64 v)
  | .hi reg =>
      setReg64 st reg ((getReg64 st reg &&& 0xFFFFFFFFFFFF00FF#64) ||| (BitVec.zeroExtend 64 v <<< 8#64))

@[simp] def evalMemAddr (st : MemState) (ea : MemAddr) : BitVec 64 :=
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

/-! ## Frame-Checked Memory Access Primitives -/

@[simp] def localStackRange (st : MemState) : MemRange :=
  (st.rsp, BitVec.ofNat 64 st.stackAlloc)

@[simp] def canReadCaller (st : MemState) (addr : BitVec 64) (w : Nat) : Bool :=
  inAnyRangeSpanB addr w st.readable || inAnyRangeSpanB addr w st.writable

@[simp] def readMem8Checked (st : MemState) (addr : BitVec 64) : BitVec 8 × MemState :=
  let inCaller := canReadCaller st addr 1
  match st.stackAlloc with
  | 0 =>
      (readU8Bv st.mem addr, { st with fault := st.fault || !inCaller })
  | _ =>
      let inStack := inRangeSpanB addr 1 (localStackRange st)
      let v := cond inCaller (readU8Bv st.mem addr) (readU8Bv st.stackMem addr)
      (v, { st with fault := st.fault || !(inCaller || inStack) })

@[simp] def readMem16Checked (st : MemState) (addr : BitVec 64) : BitVec 16 × MemState :=
  let inCaller := canReadCaller st addr 2
  match st.stackAlloc with
  | 0 =>
      (readU16 st.mem addr, { st with fault := st.fault || !inCaller })
  | _ =>
      let inStack := inRangeSpanB addr 2 (localStackRange st)
      let v := cond inCaller (readU16 st.mem addr) (readU16 st.stackMem addr)
      (v, { st with fault := st.fault || !(inCaller || inStack) })

@[simp] def readMem32Checked (st : MemState) (addr : BitVec 64) : BitVec 32 × MemState :=
  let inCaller := canReadCaller st addr 4
  match st.stackAlloc with
  | 0 =>
      (readU32 st.mem addr, { st with fault := st.fault || !inCaller })
  | _ =>
      let inStack := inRangeSpanB addr 4 (localStackRange st)
      let v := cond inCaller (readU32 st.mem addr) (readU32 st.stackMem addr)
      (v, { st with fault := st.fault || !(inCaller || inStack) })

@[simp] def readMem64Checked (st : MemState) (addr : BitVec 64) : BitVec 64 × MemState :=
  let inCaller := canReadCaller st addr 8
  match st.stackAlloc with
  | 0 =>
      (readU64 st.mem addr, { st with fault := st.fault || !inCaller })
  | _ =>
      let inStack := inRangeSpanB addr 8 (localStackRange st)
      let v := cond inCaller (readU64 st.mem addr) (readU64 st.stackMem addr)
      (v, { st with fault := st.fault || !(inCaller || inStack) })

@[simp] def writeMem8Checked (st : MemState) (addr : BitVec 64) (v : BitVec 8) : MemState :=
  let inCaller := inAnyRangeSpanB addr 1 st.writable
  let mem' := writeU8BvCond inCaller st.mem addr v
  match st.stackAlloc with
  | 0 =>
      { st with mem := mem', fault := st.fault || !inCaller }
  | _ =>
      let inStack := !inCaller && inRangeSpanB addr 1 (localStackRange st)
      let smem' := writeU8BvCond inStack st.stackMem addr v
      { st with mem := mem', stackMem := smem', fault := st.fault || !(inCaller || inStack) }

@[simp] def writeMem16Checked (st : MemState) (addr : BitVec 64) (v : BitVec 16) : MemState :=
  let inCaller := inAnyRangeSpanB addr 2 st.writable
  let mem' := writeU16Cond inCaller st.mem addr v
  match st.stackAlloc with
  | 0 =>
      { st with mem := mem', fault := st.fault || !inCaller }
  | _ =>
      let inStack := !inCaller && inRangeSpanB addr 2 (localStackRange st)
      let smem' := writeU16Cond inStack st.stackMem addr v
      { st with mem := mem', stackMem := smem', fault := st.fault || !(inCaller || inStack) }

@[simp] def writeMem32Checked (st : MemState) (addr : BitVec 64) (v : BitVec 32) : MemState :=
  let inCaller := inAnyRangeSpanB addr 4 st.writable
  let mem' := writeU32Cond inCaller st.mem addr v
  match st.stackAlloc with
  | 0 =>
      { st with mem := mem', fault := st.fault || !inCaller }
  | _ =>
      let inStack := !inCaller && inRangeSpanB addr 4 (localStackRange st)
      let smem' := writeU32Cond inStack st.stackMem addr v
      { st with mem := mem', stackMem := smem', fault := st.fault || !(inCaller || inStack) }

@[simp] def writeMem64Checked (st : MemState) (addr : BitVec 64) (v : BitVec 64) : MemState :=
  let inCaller := inAnyRangeSpanB addr 8 st.writable
  let mem' := writeU64Cond inCaller st.mem addr v
  match st.stackAlloc with
  | 0 =>
      { st with mem := mem', fault := st.fault || !inCaller }
  | _ =>
      let inStack := !inCaller && inRangeSpanB addr 8 (localStackRange st)
      let smem' := writeU64Cond inStack st.stackMem addr v
      { st with mem := mem', stackMem := smem', fault := st.fault || !(inCaller || inStack) }

/-! ## Flag, Poison & Shift Semantics (Exact Intel SDM Rules Preserved from `GPU-HW-45C`) -/

@[simp] def optCond {α : Type} (c : Bool) (t e : Option α) : Option α :=
  match t, e with
  | some a, some b => some (cond c a b)
  | _, _ => cond c t e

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

@[simp] def execShift64 (op : ShiftOp) (v : BitVec 64) (cnt : ShiftCount) (st : MemState) :
    BitVec 64 × Flags :=
  match cnt with
  | .imm k =>
      let m := Nat.mod k 64
      match m with
      | 0 => (v, st.flags)
      | 1 =>
          match op with
          | .shl =>
              let r := v <<< 1#64; let cf := v.msb
              (r, { zf := some (r == 0#64), sf := some r.msb, of := some (r.msb != cf), cf := some cf })
          | .shr =>
              let r := v >>> 1#64; let cf := v.getLsbD 0
              (r, { zf := some (r == 0#64), sf := some r.msb, of := some v.msb, cf := some cf })
          | .sar =>
              let r := BitVec.sshiftRight' v 1#64; let cf := v.getLsbD 0
              (r, { zf := some (r == 0#64), sf := some r.msb, of := some false, cf := some cf })
          | .rol =>
              let r := BitVec.rotateLeft v 1; let cf := r.getLsbD 0
              (r, { st.flags with of := some (r.msb != cf), cf := some cf })
          | .ror =>
              let r := BitVec.rotateRight v 1; let cf := r.msb
              (r, { st.flags with of := some (r.msb != r.getLsbD 62), cf := some cf })
      | _ =>
          let c := BitVec.ofNat 64 m
          match op with
          | .shl =>
              let r := v <<< c; let cf := (v >>> (64#64 - c)).getLsbD 0
              (r, { zf := some (r == 0#64), sf := some r.msb, of := none, cf := some cf })
          | .shr =>
              let r := v >>> c; let cf := (v >>> (c - 1#64)).getLsbD 0
              (r, { zf := some (r == 0#64), sf := some r.msb, of := none, cf := some cf })
          | .sar =>
              let r := BitVec.sshiftRight' v c; let cf := (v >>> (c - 1#64)).getLsbD 0
              (r, { zf := some (r == 0#64), sf := some r.msb, of := none, cf := some cf })
          | .rol =>
              let r := BitVec.rotateLeft v m; let cf := r.getLsbD 0
              (r, { st.flags with of := none, cf := some cf })
          | .ror =>
              let r := BitVec.rotateRight v m; let cf := r.msb
              (r, { st.flags with of := none, cf := some cf })
  | .cl =>
      let c : BitVec 64 := getReg64 st .rcx &&& 63#64
      let isZero := c == 0#64; let isOne := c == 1#64
      match op with
      | .shl =>
          let r := v <<< c; let cfBit := (v >>> (64#64 - c)).getLsbD 0
          (r, { zf := optCond isZero st.flags.zf (some (r == 0#64)),
                sf := optCond isZero st.flags.sf (some r.msb),
                of := optCond isZero st.flags.of (cond isOne (some (r.msb != cfBit)) none),
                cf := optCond isZero st.flags.cf (some cfBit) })
      | .shr =>
          let r := v >>> c; let cfBit := (v >>> (c - 1#64)).getLsbD 0
          (r, { zf := optCond isZero st.flags.zf (some (r == 0#64)),
                sf := optCond isZero st.flags.sf (some r.msb),
                of := optCond isZero st.flags.of (cond isOne (some v.msb) none),
                cf := optCond isZero st.flags.cf (some cfBit) })
      | .sar =>
          let r := BitVec.sshiftRight' v c; let cfBit := (v >>> (c - 1#64)).getLsbD 0
          (r, { zf := optCond isZero st.flags.zf (some (r == 0#64)),
                sf := optCond isZero st.flags.sf (some r.msb),
                of := optCond isZero st.flags.of (cond isOne (some false) none),
                cf := optCond isZero st.flags.cf (some cfBit) })
      | .rol =>
          let r := cond isZero v ((v <<< c) ||| (v >>> (64#64 - c))); let cfBit := r.getLsbD 0
          (r, { zf := st.flags.zf, sf := st.flags.sf,
                of := optCond isZero st.flags.of (cond isOne (some (r.msb != cfBit)) none),
                cf := optCond isZero st.flags.cf (some cfBit) })
      | .ror =>
          let r := cond isZero v ((v >>> c) ||| (v <<< (64#64 - c))); let cfBit := r.msb
          (r, { zf := st.flags.zf, sf := st.flags.sf,
                of := optCond isZero st.flags.of (cond isOne (some (r.msb != r.getLsbD 62)) none),
                cf := optCond isZero st.flags.cf (some cfBit) })

@[simp] def execShift32 (op : ShiftOp) (v : BitVec 32) (cnt : ShiftCount) (st : MemState) :
    BitVec 32 × Flags :=
  match cnt with
  | .imm k =>
      let m := Nat.mod k 32
      match m with
      | 0 => (v, st.flags)
      | 1 =>
          match op with
          | .shl =>
              let r := v <<< 1#32; let cf := v.msb
              (r, { zf := some (r == 0#32), sf := some r.msb, of := some (r.msb != cf), cf := some cf })
          | .shr =>
              let r := v >>> 1#32; let cf := v.getLsbD 0
              (r, { zf := some (r == 0#32), sf := some r.msb, of := some v.msb, cf := some cf })
          | .sar =>
              let r := BitVec.sshiftRight' v 1#32; let cf := v.getLsbD 0
              (r, { zf := some (r == 0#32), sf := some r.msb, of := some false, cf := some cf })
          | .rol =>
              let r := BitVec.rotateLeft v 1; let cf := r.getLsbD 0
              (r, { st.flags with of := some (r.msb != cf), cf := some cf })
          | .ror =>
              let r := BitVec.rotateRight v 1; let cf := r.msb
              (r, { st.flags with of := some (r.msb != r.getLsbD 30), cf := some cf })
      | _ =>
          let c := BitVec.ofNat 32 m
          match op with
          | .shl =>
              let r := v <<< c; let cf := (v >>> (32#32 - c)).getLsbD 0
              (r, { zf := some (r == 0#32), sf := some r.msb, of := none, cf := some cf })
          | .shr =>
              let r := v >>> c; let cf := (v >>> (c - 1#32)).getLsbD 0
              (r, { zf := some (r == 0#32), sf := some r.msb, of := none, cf := some cf })
          | .sar =>
              let r := BitVec.sshiftRight' v c; let cf := (v >>> (c - 1#32)).getLsbD 0
              (r, { zf := some (r == 0#32), sf := some r.msb, of := none, cf := some cf })
          | .rol =>
              let r := BitVec.rotateLeft v m; let cf := r.getLsbD 0
              (r, { st.flags with of := none, cf := some cf })
          | .ror =>
              let r := BitVec.rotateRight v m; let cf := r.msb
              (r, { st.flags with of := none, cf := some cf })
  | .cl =>
      let c : BitVec 32 := getReg32 st .rcx &&& 31#32
      let isZero := c == 0#32; let isOne := c == 1#32
      match op with
      | .shl =>
          let r := v <<< c; let cfBit := (v >>> (32#32 - c)).getLsbD 0
          (r, { zf := optCond isZero st.flags.zf (some (r == 0#32)),
                sf := optCond isZero st.flags.sf (some r.msb),
                of := optCond isZero st.flags.of (cond isOne (some (r.msb != cfBit)) none),
                cf := optCond isZero st.flags.cf (some cfBit) })
      | .shr =>
          let r := v >>> c; let cfBit := (v >>> (c - 1#32)).getLsbD 0
          (r, { zf := optCond isZero st.flags.zf (some (r == 0#32)),
                sf := optCond isZero st.flags.sf (some r.msb),
                of := optCond isZero st.flags.of (cond isOne (some v.msb) none),
                cf := optCond isZero st.flags.cf (some cfBit) })
      | .sar =>
          let r := BitVec.sshiftRight' v c; let cfBit := (v >>> (c - 1#32)).getLsbD 0
          (r, { zf := optCond isZero st.flags.zf (some (r == 0#32)),
                sf := optCond isZero st.flags.sf (some r.msb),
                of := optCond isZero st.flags.of (cond isOne (some false) none),
                cf := optCond isZero st.flags.cf (some cfBit) })
      | .rol =>
          let r := cond isZero v ((v <<< c) ||| (v >>> (32#32 - c))); let cfBit := r.getLsbD 0
          (r, { zf := st.flags.zf, sf := st.flags.sf,
                of := optCond isZero st.flags.of (cond isOne (some (r.msb != cfBit)) none),
                cf := optCond isZero st.flags.cf (some cfBit) })
      | .ror =>
          let r := cond isZero v ((v >>> c) ||| (v <<< (32#32 - c))); let cfBit := r.msb
          (r, { zf := st.flags.zf, sf := st.flags.sf,
                of := optCond isZero st.flags.of (cond isOne (some (r.msb != r.getLsbD 30)) none),
                cf := optCond isZero st.flags.cf (some cfBit) })

@[simp] def execShift16 (op : ShiftOp) (v : BitVec 16) (cnt : ShiftCount) (st : MemState) :
    BitVec 16 × Flags :=
  match cnt with
  | .imm k =>
      let m := Nat.mod k 32
      match m with
      | 0 => (v, st.flags)
      | 1 =>
          match op with
          | .shl =>
              let r := v <<< 1#16; let cf := v.msb
              (r, { zf := some (r == 0#16), sf := some r.msb, of := some (r.msb != cf), cf := some cf })
          | .shr =>
              let r := v >>> 1#16; let cf := v.getLsbD 0
              (r, { zf := some (r == 0#16), sf := some r.msb, of := some v.msb, cf := some cf })
          | .sar =>
              let r := BitVec.sshiftRight' v 1#16; let cf := v.getLsbD 0
              (r, { zf := some (r == 0#16), sf := some r.msb, of := some false, cf := some cf })
          | .rol =>
              let r := BitVec.rotateLeft v 1; let cf := r.getLsbD 0
              (r, { st.flags with of := some (r.msb != cf), cf := some cf })
          | .ror =>
              let r := BitVec.rotateRight v 1; let cf := r.msb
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
              let r := BitVec.rotateLeft v (Nat.mod m 16); let cf := r.getLsbD 0
              (r, { st.flags with of := none, cf := some cf })
          | .ror =>
              let r := BitVec.rotateRight v (Nat.mod m 16); let cf := r.msb
              (r, { st.flags with of := none, cf := some cf })
  | .cl =>
      let c : BitVec 16 := BitVec.extractLsb' 0 16 (getReg64 st .rcx) &&& 31#16
      let isZero := c == 0#16; let isOne := c == 1#16
      match op with
      | .shl =>
          let r := v <<< c; let cfBit := (v >>> (16#16 - c)).getLsbD 0
          let cfDef := cond (BitVec.ult c 16#16) (some cfBit) none
          (r, { zf := optCond isZero st.flags.zf (some (r == 0#16)),
                sf := optCond isZero st.flags.sf (some r.msb),
                of := optCond isZero st.flags.of (cond isOne (some (r.msb != cfBit)) none),
                cf := optCond isZero st.flags.cf cfDef })
      | .shr =>
          let r := v >>> c; let cfBit := (v >>> (c - 1#16)).getLsbD 0
          let cfDef := cond (BitVec.ult c 16#16) (some cfBit) none
          (r, { zf := optCond isZero st.flags.zf (some (r == 0#16)),
                sf := optCond isZero st.flags.sf (some r.msb),
                of := optCond isZero st.flags.of (cond isOne (some v.msb) none),
                cf := optCond isZero st.flags.cf cfDef })
      | .sar =>
          let r := BitVec.sshiftRight' v c; let cfBit := (v >>> (c - 1#16)).getLsbD 0
          let cfDef := cond (BitVec.ule c 16#16) (some cfBit) none
          (r, { zf := optCond isZero st.flags.zf (some (r == 0#16)),
                sf := optCond isZero st.flags.sf (some r.msb),
                of := optCond isZero st.flags.of (cond isOne (some false) none),
                cf := optCond isZero st.flags.cf cfDef })
      | .rol =>
          let c16 := c &&& 15#16
          let r := cond (c16 == 0#16) v ((v <<< c16) ||| (v >>> (16#16 - c16)))
          let cfBit := r.getLsbD 0
          (r, { zf := st.flags.zf, sf := st.flags.sf,
                of := optCond isZero st.flags.of (cond isOne (some (r.msb != cfBit)) none),
                cf := optCond isZero st.flags.cf (some cfBit) })
      | .ror =>
          let c16 := c &&& 15#16
          let r := cond (c16 == 0#16) v ((v >>> c16) ||| (v <<< (16#16 - c16)))
          let cfBit := r.msb
          (r, { zf := st.flags.zf, sf := st.flags.sf,
                of := optCond isZero st.flags.of (cond isOne (some (r.msb != r.getLsbD 14)) none),
                cf := optCond isZero st.flags.cf (some cfBit) })

/-! ## Single-Instruction Execution Semantics -/

/-- Structural equality on `Reg` (reduces in 1 `whnf` step without unfolding `BEq`). -/
def regEqb : Reg → Reg → Bool
  | .rax, .rax | .rcx, .rcx | .rdx, .rdx | .rbx, .rbx
  | .rsp, .rsp | .rbp, .rbp | .rsi, .rsi | .rdi, .rdi
  | .r8,  .r8  | .r9,  .r9  | .r10, .r10 | .r11, .r11
  | .r12, .r12 | .r13, .r13 | .r14, .r14 | .r15, .r15 => true
  | _, _ => false

/-- Execute one non-branch instruction on `MemState`.
- Supports balanced `sub $N, %rsp` / `add $N, %rsp` local stack frames (capped at 4096 bytes)
  when `st.stack.isEmpty` and `!st.rspDirty`.
- All memory accesses are frame-checked; out-of-bounds accesses set sticky `fault := true`
  and never mutate caller `mem`. -/
@[simp] def execMemInstr (st : MemState) (ins : X86MemInstr) : Option MemState :=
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
  | .lea .w64 dst ea => some (setReg64 st dst (evalMemAddr st ea))
  | .lea .w32 dst ea => some (setReg32 st dst (BitVec.extractLsb' 0 32 (evalMemAddr st ea)))
  | .aluRR .w64 .xor dst src =>
      match regEqb dst src with
      | true =>
          some { setReg64 st dst 0#64 with
                 flags := { zf := some true, sf := some false, of := some false, cf := some false } }
      | false =>
          let (r, fl) := aluEval .xor (getReg64 st dst) (getReg64 st src)
          some { setReg64 st dst r with flags := fl }
  | .aluRR .w64 .sub dst src =>
      match regEqb dst src with
      | true =>
          some { setReg64 st dst 0#64 with
                 flags := { zf := some true, sf := some false, of := some false, cf := some false } }
      | false =>
          let (r, fl) := aluEval .sub (getReg64 st dst) (getReg64 st src)
          some { setReg64 st dst r with flags := fl }
  | .aluRR .w64 op dst src =>
      let (r, fl) := aluEval op (getReg64 st dst) (getReg64 st src)
      let st' := match op with | .cmp => st | _ => setReg64 st dst r
      some { st' with flags := fl }
  | .aluRR .w32 .xor dst src =>
      match regEqb dst src with
      | true =>
          some { setReg64 st dst 0#64 with
                 flags := { zf := some true, sf := some false, of := some false, cf := some false } }
      | false =>
          let (r, fl) := aluEval .xor (getReg32 st dst) (getReg32 st src)
          some { setReg32 st dst r with flags := fl }
  | .aluRR .w32 .sub dst src =>
      match regEqb dst src with
      | true =>
          some { setReg64 st dst 0#64 with
                 flags := { zf := some true, sf := some false, of := some false, cf := some false } }
      | false =>
          let (r, fl) := aluEval .sub (getReg32 st dst) (getReg32 st src)
          some { setReg32 st dst r with flags := fl }
  | .aluRR .w32 op dst src =>
      let (r, fl) := aluEval op (getReg32 st dst) (getReg32 st src)
      let st' := match op with | .cmp => st | _ => setReg32 st dst r
      some { st' with flags := fl }
  | .aluRI .w64 .sub .rsp imm =>
      let n := imm.toNat
      let (r, fl) := aluEval .sub st.rsp imm
      if !st.rspDirty && st.stack.isEmpty && Nat.ble (st.stackAlloc + n) 4096 then
        some { st with rsp := r, stackAlloc := st.stackAlloc + n, flags := fl }
      else
        some { setReg64 st .rsp r with flags := fl }
  | .aluRI .w64 .add .rsp imm =>
      let n := imm.toNat
      let (r, fl) := aluEval .add st.rsp imm
      if !st.rspDirty && st.stack.isEmpty && Nat.ble n st.stackAlloc then
        some { st with rsp := r, stackAlloc := st.stackAlloc - n, flags := fl }
      else
        some { setReg64 st .rsp r with flags := fl }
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
      let a := getReg64 st dst; let b := getReg64 st src; let r := a * b
      let ov := BitVec.signExtend 128 a * BitVec.signExtend 128 b != BitVec.signExtend 128 r
      some { setReg64 st dst r with flags := { zf := none, sf := none, of := some ov, cf := some ov } }
  | .imul2 .w32 dst src =>
      let a := getReg32 st dst; let b := getReg32 st src; let r := a * b
      let ov := BitVec.signExtend 64 a * BitVec.signExtend 64 b != BitVec.signExtend 64 r
      some { setReg32 st dst r with flags := { zf := none, sf := none, of := some ov, cf := some ov } }
  | .imul3 .w64 dst src imm =>
      let a := getReg64 st src; let r := a * imm
      let ov := BitVec.signExtend 128 a * BitVec.signExtend 128 imm != BitVec.signExtend 128 r
      some { setReg64 st dst r with flags := { zf := none, sf := none, of := some ov, cf := some ov } }
  | .imul3 .w32 dst src imm =>
      let a := getReg32 st src; let b := BitVec.extractLsb' 0 32 imm; let r := a * b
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
      let a := getReg64 st dst; let fl := addFlags a 1#64
      some { setReg64 st dst (a + 1#64) with flags := { fl with cf := st.flags.cf } }
  | .inc .w32 dst =>
      let a := getReg32 st dst; let fl := addFlags a 1#32
      some { setReg32 st dst (a + 1#32) with flags := { fl with cf := st.flags.cf } }
  | .dec .w64 dst =>
      let a := getReg64 st dst; let fl := subFlags a 1#64
      some { setReg64 st dst (a - 1#64) with flags := { fl with cf := st.flags.cf } }
  | .dec .w32 dst =>
      let a := getReg32 st dst; let fl := subFlags a 1#32
      some { setReg32 st dst (a - 1#32) with flags := { fl with cf := st.flags.cf } }
  | .inc8 dst =>
      let a := getReg8 st dst; let fl := addFlags a 1#8
      some { setReg8 st dst (a + 1#8) with flags := { fl with cf := st.flags.cf } }
  | .dec8 dst =>
      let a := getReg8 st dst; let fl := subFlags a 1#8
      some { setReg8 st dst (a - 1#8) with flags := { fl with cf := st.flags.cf } }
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
      match evalCond cc st.flags with
      | some b => some (setReg32 st dst (cond b (getReg32 st src) (getReg32 st dst)))
      | none => none
  | .setcc cc dst =>
      match evalCond cc st.flags with
      | some b => some (setReg8 st dst (cond b 1#8 0#8))
      | none => none
  -- Memory loads
  | .load .w64 dst ea =>
      let (v, st1) := readMem64Checked st (evalMemAddr st ea)
      some (setReg64 st1 dst v)
  | .load .w32 dst ea =>
      let (v, st1) := readMem32Checked st (evalMemAddr st ea)
      some (setReg32 st1 dst v)
  | .load16 dst ea =>
      let (v, st1) := readMem16Checked st (evalMemAddr st ea)
      some (setReg16 st1 dst v)
  | .load8 dst ea =>
      let (v, st1) := readMem8Checked st (evalMemAddr st ea)
      some (setReg8 st1 dst v)
  | .loadZx8 dst ea =>
      let (v, st1) := readMem8Checked st (evalMemAddr st ea)
      some (setReg64 st1 dst (BitVec.zeroExtend 64 v))
  | .loadZx16 dst ea =>
      let (v, st1) := readMem16Checked st (evalMemAddr st ea)
      some (setReg64 st1 dst (BitVec.zeroExtend 64 v))
  | .loadSx8 .w64 dst ea =>
      let (v, st1) := readMem8Checked st (evalMemAddr st ea)
      some (setReg64 st1 dst (BitVec.signExtend 64 v))
  | .loadSx8 .w32 dst ea =>
      let (v, st1) := readMem8Checked st (evalMemAddr st ea)
      some (setReg32 st1 dst (BitVec.signExtend 32 v))
  | .loadSx16 .w64 dst ea =>
      let (v, st1) := readMem16Checked st (evalMemAddr st ea)
      some (setReg64 st1 dst (BitVec.signExtend 64 v))
  | .loadSx16 .w32 dst ea =>
      let (v, st1) := readMem16Checked st (evalMemAddr st ea)
      some (setReg32 st1 dst (BitVec.signExtend 32 v))
  | .loadSxd dst ea =>
      let (v, st1) := readMem32Checked st (evalMemAddr st ea)
      some (setReg64 st1 dst (BitVec.signExtend 64 v))
  -- Memory stores
  | .store .w64 ea src =>
      some (writeMem64Checked st (evalMemAddr st ea) (getReg64 st src))
  | .store .w32 ea src =>
      some (writeMem32Checked st (evalMemAddr st ea) (getReg32 st src))
  | .store16 ea src =>
      some (writeMem16Checked st (evalMemAddr st ea) (getReg16 st src))
  | .store8 ea src =>
      some (writeMem8Checked st (evalMemAddr st ea) (getReg8 st src))
  | .storeImm .w64 ea imm =>
      some (writeMem64Checked st (evalMemAddr st ea) imm)
  | .storeImm .w32 ea imm =>
      some (writeMem32Checked st (evalMemAddr st ea) (BitVec.extractLsb' 0 32 imm))
  | .store16Imm ea imm =>
      some (writeMem16Checked st (evalMemAddr st ea) imm)
  | .store8Imm ea imm =>
      some (writeMem8Checked st (evalMemAddr st ea) imm)
  -- Memory-operand ALU / Test / Inc / Dec / Neg / Not / Imul / Cmov / Setcc
  | .aluRM .w64 op dst ea =>
      let (mv, st1) := readMem64Checked st (evalMemAddr st ea)
      let (r, fl) := aluEval op (getReg64 st1 dst) mv
      let st2 := match op with | .cmp => st1 | _ => setReg64 st1 dst r
      some { st2 with flags := fl }
  | .aluRM .w32 op dst ea =>
      let (mv, st1) := readMem32Checked st (evalMemAddr st ea)
      let (r, fl) := aluEval op (getReg32 st1 dst) mv
      let st2 := match op with | .cmp => st1 | _ => setReg32 st1 dst r
      some { st2 with flags := fl }
  | .aluMR .w64 op ea src =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem64Checked st addr
      let (r, fl) := aluEval op mv (getReg64 st1 src)
      let st2 := match op with | .cmp => st1 | _ => writeMem64Checked st1 addr r
      some { st2 with flags := fl }
  | .aluMR .w32 op ea src =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem32Checked st addr
      let (r, fl) := aluEval op mv (getReg32 st1 src)
      let st2 := match op with | .cmp => st1 | _ => writeMem32Checked st1 addr r
      some { st2 with flags := fl }
  | .aluMI .w64 op ea imm =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem64Checked st addr
      let (r, fl) := aluEval op mv imm
      let st2 := match op with | .cmp => st1 | _ => writeMem64Checked st1 addr r
      some { st2 with flags := fl }
  | .aluMI .w32 op ea imm =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem32Checked st addr
      let (r, fl) := aluEval op mv (BitVec.extractLsb' 0 32 imm)
      let st2 := match op with | .cmp => st1 | _ => writeMem32Checked st1 addr r
      some { st2 with flags := fl }
  | .alu8RM op dst ea =>
      let (mv, st1) := readMem8Checked st (evalMemAddr st ea)
      let (r, fl) := aluEval op (getReg8 st1 dst) mv
      let st2 := match op with | .cmp => st1 | _ => setReg8 st1 dst r
      some { st2 with flags := fl }
  | .alu8MR op ea src =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem8Checked st addr
      let (r, fl) := aluEval op mv (getReg8 st1 src)
      let st2 := match op with | .cmp => st1 | _ => writeMem8Checked st1 addr r
      some { st2 with flags := fl }
  | .alu8MI op ea imm =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem8Checked st addr
      let (r, fl) := aluEval op mv imm
      let st2 := match op with | .cmp => st1 | _ => writeMem8Checked st1 addr r
      some { st2 with flags := fl }
  | .testMR .w64 ea src =>
      let (mv, st1) := readMem64Checked st (evalMemAddr st ea)
      some { st1 with flags := logicFlags (mv &&& getReg64 st1 src) }
  | .testMR .w32 ea src =>
      let (mv, st1) := readMem32Checked st (evalMemAddr st ea)
      some { st1 with flags := logicFlags (mv &&& getReg32 st1 src) }
  | .testMI .w64 ea imm =>
      let (mv, st1) := readMem64Checked st (evalMemAddr st ea)
      some { st1 with flags := logicFlags (mv &&& imm) }
  | .testMI .w32 ea imm =>
      let (mv, st1) := readMem32Checked st (evalMemAddr st ea)
      some { st1 with flags := logicFlags (mv &&& BitVec.extractLsb' 0 32 imm) }
  | .test8MR ea src =>
      let (mv, st1) := readMem8Checked st (evalMemAddr st ea)
      some { st1 with flags := logicFlags (mv &&& getReg8 st1 src) }
  | .test8MI ea imm =>
      let (mv, st1) := readMem8Checked st (evalMemAddr st ea)
      some { st1 with flags := logicFlags (mv &&& imm) }
  | .incM .w64 ea =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem64Checked st addr
      let fl := addFlags mv 1#64
      some { writeMem64Checked st1 addr (mv + 1#64) with flags := { fl with cf := st1.flags.cf } }
  | .incM .w32 ea =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem32Checked st addr
      let fl := addFlags mv 1#32
      some { writeMem32Checked st1 addr (mv + 1#32) with flags := { fl with cf := st1.flags.cf } }
  | .decM .w64 ea =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem64Checked st addr
      let fl := subFlags mv 1#64
      some { writeMem64Checked st1 addr (mv - 1#64) with flags := { fl with cf := st1.flags.cf } }
  | .decM .w32 ea =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem32Checked st addr
      let fl := subFlags mv 1#32
      some { writeMem32Checked st1 addr (mv - 1#32) with flags := { fl with cf := st1.flags.cf } }
  | .inc8M ea =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem8Checked st addr
      let fl := addFlags mv 1#8
      some { writeMem8Checked st1 addr (mv + 1#8) with flags := { fl with cf := st1.flags.cf } }
  | .dec8M ea =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem8Checked st addr
      let fl := subFlags mv 1#8
      some { writeMem8Checked st1 addr (mv - 1#8) with flags := { fl with cf := st1.flags.cf } }
  | .negM .w64 ea =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem64Checked st addr
      some { writeMem64Checked st1 addr (0#64 - mv) with flags := subFlags 0#64 mv }
  | .negM .w32 ea =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem32Checked st addr
      some { writeMem32Checked st1 addr (0#32 - mv) with flags := subFlags 0#32 mv }
  | .neg8M ea =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem8Checked st addr
      some { writeMem8Checked st1 addr (0#8 - mv) with flags := subFlags 0#8 mv }
  | .notM .w64 ea =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem64Checked st addr
      some (writeMem64Checked st1 addr (~~~mv))
  | .notM .w32 ea =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem32Checked st addr
      some (writeMem32Checked st1 addr (~~~mv))
  | .not8M ea =>
      let addr := evalMemAddr st ea
      let (mv, st1) := readMem8Checked st addr
      some (writeMem8Checked st1 addr (~~~mv))
  | .imul2M .w64 dst ea =>
      let (mv, st1) := readMem64Checked st (evalMemAddr st ea)
      let a := getReg64 st1 dst; let r := a * mv
      let ov := BitVec.signExtend 128 a * BitVec.signExtend 128 mv != BitVec.signExtend 128 r
      some { setReg64 st1 dst r with flags := { zf := none, sf := none, of := some ov, cf := some ov } }
  | .imul2M .w32 dst ea =>
      let (mv, st1) := readMem32Checked st (evalMemAddr st ea)
      let a := getReg32 st1 dst; let r := a * mv
      let ov := BitVec.signExtend 64 a * BitVec.signExtend 64 mv != BitVec.signExtend 64 r
      some { setReg32 st1 dst r with flags := { zf := none, sf := none, of := some ov, cf := some ov } }
  | .imul3M .w64 dst ea imm =>
      let (mv, st1) := readMem64Checked st (evalMemAddr st ea)
      let r := mv * imm
      let ov := BitVec.signExtend 128 mv * BitVec.signExtend 128 imm != BitVec.signExtend 128 r
      some { setReg64 st1 dst r with flags := { zf := none, sf := none, of := some ov, cf := some ov } }
  | .imul3M .w32 dst ea imm =>
      let (mv, st1) := readMem32Checked st (evalMemAddr st ea)
      let b := BitVec.extractLsb' 0 32 imm; let r := mv * b
      let ov := BitVec.signExtend 64 mv * BitVec.signExtend 64 b != BitVec.signExtend 64 r
      some { setReg32 st1 dst r with flags := { zf := none, sf := none, of := some ov, cf := some ov } }
  | .cmovM .w64 cc dst ea =>
      -- Intel SDM: CMOVcc ALWAYS performs the memory read before checking condition!
      let (mv, st1) := readMem64Checked st (evalMemAddr st ea)
      match evalCond cc st1.flags with
      | some b => some (setReg64 st1 dst (cond b mv (getReg64 st1 dst)))
      | none => none
  | .cmovM .w32 cc dst ea =>
      let (mv, st1) := readMem32Checked st (evalMemAddr st ea)
      match evalCond cc st1.flags with
      | some b => some (setReg32 st1 dst (cond b mv (getReg32 st1 dst)))
      | none => none
  | .setccM cc ea =>
      match evalCond cc st.flags with
      | some b => some (writeMem8Checked st (evalMemAddr st ea) (cond b 1#8 0#8))
      | none => none
  | .push src =>
      match st.rspDirty, st.stackAlloc, Nat.ble 64 st.stack.length with
      | false, 0, false =>
          let newRsp := st.rsp - 8#64
          some { st with
            rsp := newRsp
            stackMem := writeU64 st.stackMem newRsp (getReg64 st src)
            stack := 0#64 :: st.stack }
      | _, _, _ => none
  | .pop dst =>
      match st.rspDirty, st.stackAlloc, st.stack with
      | false, 0, _ :: rest =>
          let v := readU64 st.stackMem st.rsp
          let st1 := { st with rsp := st.rsp + 8#64, stack := rest }
          some (setReg64 st1 dst v)
      | _, _, _ => none
  | .nop     => some st
  | .jcc _ _ => some st
  | .jmp _   => some st
  | .ret     => some st

/-! ## Raw x86_64 Machine-Byte Decoder (Full ModRM/SIB/disp8/disp32 + Multi-Byte NOPs) -/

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
    | 4 => .hi .rax | 5 => .hi .rcx | 6 => .hi .rdx | _ => .hi .rbx
  else
    .lo (regOfNat ((if rexBit then 8 else 0) + c))

@[simp] def condCodeOfNat (n : Nat) : Option CondCode :=
  match n % 16 with
  | 0  => some .o  | 1  => some .no | 2  => some .b  | 3  => some .ae
  | 4  => some .e  | 5  => some .ne | 6  => some .be | 7  => some .a
  | 8  => some .s  | 9  => some .ns | 12 => some .l  | 13 => some .ge
  | 14 => some .le | 15 => some .g  | _  => none

@[simp] def aluOpOfExt (ext : Nat) : Option AluOp :=
  match ext % 8 with
  | 0 => some .add | 1 => some .or  | 4 => some .and
  | 5 => some .sub | 6 => some .xor | 7 => some .cmp | _ => none

@[simp] def shiftOpOfExt (ext : Nat) : Option ShiftOp :=
  match ext % 8 with
  | 0 => some .rol | 1 => some .ror | 4 => some .shl
  | 5 => some .shr | 7 => some .sar | _ => none

@[simp] def signExt8To64 (n : Nat) : BitVec 64 :=
  let b := n % 256
  if b < 128 then BitVec.ofNat 64 b
  else BitVec.ofNat 64 (18446744073709551616 - (256 - b))

@[simp] def signExt32To64 (n : Nat) : BitVec 64 :=
  let u := n % 4294967296
  if u < 2147483648 then BitVec.ofNat 64 u
  else BitVec.ofNat 64 (18446744073709551616 - (4294967296 - u))

@[simp] def readU16Imm (bs : List UInt8) : Option (Nat × List UInt8) :=
  match bs with
  | b0 :: b1 :: rest => some (b0.toNat + b1.toNat * 256, rest)
  | _ => none

@[simp] def readU32Imm (bs : List UInt8) : Option (Nat × List UInt8) :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: rest =>
      some (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216, rest)
  | _ => none

@[simp] def readU64Imm (bs : List UInt8) : Option (Nat × List UInt8) :=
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

/-- Unified ModRM + SIB + disp8/disp32 decoder supporting BOTH register (`mod == 3`) and
memory (`mod != 3`) operands. Returns `(reg3, rm_reg_or_memAddr, bytesConsumed, remainingBytes)`
in strict O(1) time (zero `List.length` traversals).
Fails closed (`none`) on RIP-relative addressing (`mod == 0 && rm3 == 5`). -/
def decodeModRM (rexX rexB : Bool) (bs : List UInt8) :
    Option (Nat × Sum Nat MemAddr × Nat × List UInt8) :=
  match bs with
  | m :: rest =>
      let mn := m.toNat
      let mod := mn / 64
      let reg3 := (mn / 8) % 8
      let rm3 := mn % 8
      if mod == 3 then
        some (reg3, .inl rm3, 1, rest)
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
              match readU32Imm rest1 with
              | some (d32, rest2) =>
                  let disp := if d32 == 0 then none else some (signExt32To64 d32)
                  some (reg3, .inr { base := none, index := idxOpt, disp := disp }, 6, rest2)
              | none => none
            else
              let baseOpt := some (regOfNat base4)
              match mod with
              | 0 =>
                  some (reg3, .inr { base := baseOpt, index := idxOpt, disp := none }, 2, rest1)
              | 1 =>
                  match rest1 with
                  | d8 :: rest2 =>
                      let disp := if d8.toNat == 0 then none else some (signExt8To64 d8.toNat)
                      some (reg3, .inr { base := baseOpt, index := idxOpt, disp := disp }, 3, rest2)
                  | [] => none
              | _ =>
                  match readU32Imm rest1 with
                  | some (d32, rest2) =>
                      let disp := if d32 == 0 then none else some (signExt32To64 d32)
                      some (reg3, .inr { base := baseOpt, index := idxOpt, disp := disp }, 6, rest2)
                  | none => none
        | [] => none
      else if mod == 0 && rm3 == 5 then
        none -- RIP-relative addressing: fail closed
      else
        let baseOpt := some (regOfNat ((if rexB then 8 else 0) + rm3))
        match mod with
        | 0 => some (reg3, .inr { base := baseOpt, index := none, disp := none }, 1, rest)
        | 1 =>
            match rest with
            | d8 :: rest1 =>
                let disp := if d8.toNat == 0 then none else some (signExt8To64 d8.toNat)
                some (reg3, .inr { base := baseOpt, index := none, disp := disp }, 2, rest1)
            | [] => none
        | _ =>
            match readU32Imm rest with
            | some (d32, rest1) =>
                let disp := if d32 == 0 then none else some (signExt32To64 d32)
                some (reg3, .inr { base := baseOpt, index := none, disp := disp }, 5, rest1)
            | none => none
  | [] => none

/-- Skip a ModRM (+ optional SIB + disp8/disp32) for multi-byte `0F 1F /0` NOP encodings in O(1).
Intel SDM Vol. 2B (`NOP`): ONLY `reg == 0` (`/0`) is architectural NOP; `/1`..`/7` fail closed (`none`). -/
def skipModRM (bs : List UInt8) : Option (Nat × List UInt8) :=
  match bs with
  | m :: rest =>
      let mn := m.toNat
      let mod := mn / 64
      let reg3 := (mn / 8) % 8
      let rm3 := mn % 8
      if reg3 != 0 then none
      else if mod == 3 then some (1, rest)
      else if rm3 == 4 then
        match rest with
        | sib :: rest1 =>
            let base3 := sib.toNat % 8
            if mod == 0 && base3 == 5 then
              match readU32Imm rest1 with | some (_, r2) => some (6, r2) | none => none
            else match mod with
            | 0 => some (2, rest1)
            | 1 => match rest1 with | _ :: r2 => some (3, r2) | [] => none
            | _ => match readU32Imm rest1 with | some (_, r2) => some (6, r2) | none => none
        | [] => none
      else if mod == 0 && rm3 == 5 then
        match readU32Imm rest with | some (_, r1) => some (5, r1) | none => none
      else match mod with
      | 0 => some (1, rest)
      | 1 => match rest with | _ :: r1 => some (2, r1) | [] => none
      | _ => match readU32Imm rest with | some (_, r1) => some (5, r1) | none => none
  | [] => none

/-- Strip leading `0x66` prefixes for multi-byte NOPs (up to 4 bytes), returning count stripped. -/
def strip66ForNop : Nat → Nat → List UInt8 → Nat × List UInt8
  | 0, acc, bs => (acc, bs)
  | k + 1, acc, 0x66 :: rest => strip66ForNop k (acc + 1) rest
  | _, acc, bs => (acc, bs)

/-- Helper to recognize `endbr64` and Intel/LLVM multi-byte NOP prefixes (`66* [2E] 0F 1F ...`, `66* 90`) in O(1). -/
def decodeNopPrefix (pc : Nat) (bs : List UInt8) :
    Option (DecodedMemInstr × List UInt8) :=
  match bs with
  | 0xF3 :: 0x0F :: 0x1E :: 0xFA :: rest =>
      some ({ offset := pc, nextPc := pc + 4, instr := .nop }, rest)
  | _ =>
      let (n66, bs1) := strip66ForNop 4 0 bs
      match bs1 with
      | 0x2E :: 0x0F :: 0x1F :: rest =>
          match skipModRM rest with
          | some (mlen, r) => some ({ offset := pc, nextPc := pc + n66 + 3 + mlen, instr := .nop }, r)
          | none => none
      | 0x0F :: 0x1F :: rest =>
          match skipModRM rest with
          | some (mlen, r) => some ({ offset := pc, nextPc := pc + n66 + 2 + mlen, instr := .nop }, r)
          | none => none
      | 0x90 :: rest =>
          some ({ offset := pc, nextPc := pc + n66 + 1, instr := .nop }, rest)
      | _ => none

/-- Helper to decode two-byte `0x0F` escape opcodes in O(1) time. -/
def decodeOp0F (pc totalLen pfxLen : Nat) (has66 hasRex rexW rexR rexX rexB : Bool)
    (afterOp : List UInt8) : Option (DecodedMemInstr × List UInt8) :=
  let sz : OpSize := if rexW then .w64 else .w32
  let mkReg (rexBit : Bool) (c3 : Nat) : Reg := regOfNat ((if rexBit then 8 else 0) + c3)
  let mk (ins : X86MemInstr) (extra : Nat) (rest : List UInt8) : Option (DecodedMemInstr × List UInt8) :=
    some ({ offset := pc, nextPc := pc + pfxLen + 2 + extra, instr := ins }, rest)
  match afterOp with
  | [] => none
  | op2B :: afterOp2 =>
    let op2 := op2B.toNat
    match op2 with
    | 0xAF =>
        if has66 then none else
        match decodeModRM rexX rexB afterOp2 with
        | some (reg3, .inl rm3, m, r) => mk (.imul2 sz (mkReg rexR reg3) (mkReg rexB rm3)) m r
        | some (reg3, .inr ea, m, r)  => mk (.imul2M sz (mkReg rexR reg3) ea) m r
        | none => none
    | 0xB6 =>
        if has66 && !rexW then none else
        match decodeModRM rexX rexB afterOp2 with
        | some (reg3, .inl rm3, m, r) => mk (.movzx8 (mkReg rexR reg3) (reg8Of hasRex rexB rm3)) m r
        | some (reg3, .inr ea, m, r)  => mk (.loadZx8 (mkReg rexR reg3) ea) m r
        | none => none
    | 0xB7 =>
        if has66 && !rexW then none else
        match decodeModRM rexX rexB afterOp2 with
        | some (reg3, .inl rm3, m, r) => mk (.movzx16 (mkReg rexR reg3) (mkReg rexB rm3)) m r
        | some (reg3, .inr ea, m, r)  => mk (.loadZx16 (mkReg rexR reg3) ea) m r
        | none => none
    | 0xBE =>
        if has66 && !rexW then none else
        match decodeModRM rexX rexB afterOp2 with
        | some (reg3, .inl rm3, m, r) => mk (.movsx8 sz (mkReg rexR reg3) (reg8Of hasRex rexB rm3)) m r
        | some (reg3, .inr ea, m, r)  => mk (.loadSx8 sz (mkReg rexR reg3) ea) m r
        | none => none
    | 0xBF =>
        if has66 && !rexW then none else
        match decodeModRM rexX rexB afterOp2 with
        | some (reg3, .inl rm3, m, r) => mk (.movsx16 sz (mkReg rexR reg3) (mkReg rexB rm3)) m r
        | some (reg3, .inr ea, m, r)  => mk (.loadSx16 sz (mkReg rexR reg3) ea) m r
        | none => none
    | 0x1F =>
        match skipModRM afterOp2 with | some (m, r) => mk .nop m r | none => none
    | _ =>
        if 0x40 <= op2 && op2 <= 0x4F then
          if has66 && !rexW then none else
          match condCodeOfNat (op2 - 0x40), decodeModRM rexX rexB afterOp2 with
          | some cc, some (reg3, .inl rm3, m, r) => mk (.cmov sz cc (mkReg rexR reg3) (mkReg rexB rm3)) m r
          | some cc, some (reg3, .inr ea, m, r)  => mk (.cmovM sz cc (mkReg rexR reg3) ea) m r
          | _, _ => none
        else if 0x90 <= op2 && op2 <= 0x9F then
          match condCodeOfNat (op2 - 0x90), decodeModRM rexX rexB afterOp2 with
          | some cc, some (_, .inl rm3, m, r) => mk (.setcc cc (reg8Of hasRex rexB rm3)) m r
          | some cc, some (_, .inr ea, m, r)  => mk (.setccM cc ea) m r
          | _, _ => none
        else if 0x80 <= op2 && op2 <= 0x8F then
          if has66 then none else
          match condCodeOfNat (op2 - 0x80), readU32Imm afterOp2 with
          | some cc, some (d32, r) =>
              let nextPc := pc + pfxLen + 6
              match addRel32 nextPc d32 totalLen with
              | some target => mk (.jcc cc target) 4 r
              | none => none
          | _, _ => none
        else none

/-- Decode a single x86_64 instruction starting at byte offset `pc` out of `totalLen` bytes in O(1). -/
def decodeOne (pc totalLen : Nat) (bs : List UInt8) :
    Option (DecodedMemInstr × List UInt8) :=
  match decodeNopPrefix pc bs with
  | some res => some res
  | none =>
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
  let pfxLen : Nat := (if has66 then 1 else 0) + (if hasRex then 1 else 0)
  let sz : OpSize := if rexW then .w64 else .w32
  let shSz : ShiftSize := if rexW then .w64 else if has66 then .w16 else .w32
  let mkReg (rexBit : Bool) (c3 : Nat) : Reg := regOfNat ((if rexBit then 8 else 0) + c3)
  let mk (ins : X86MemInstr) (extra : Nat) (rest : List UInt8) : Option (DecodedMemInstr × List UInt8) :=
    some ({ offset := pc, nextPc := pc + pfxLen + 1 + extra, instr := ins }, rest)
  match bs2 with
  | [] => none
  | opB :: afterOp =>
    let op := opB.toNat
    match op with
    | 0x0F => decodeOp0F pc totalLen pfxLen has66 hasRex rexW rexR rexX rexB afterOp
    | 0xC3 => if has66 then none else mk .ret 0 afterOp
    | 0x90 =>
        -- Intel SDM Vol. 2B (`XCHG`/`NOP`): in 64-bit mode, `0x90` with `REX.B = 1`
        -- (`0x41 0x90`, `0x49 0x90`, ...) encodes `xchg r8d/r8/r8w, eax/rax/ax`, NOT `nop`.
        if rexB then none else mk .nop 0 afterOp
    | 0xEB =>
        if has66 then none else
        match afterOp with
        | relB :: r =>
            let nextPc := pc + pfxLen + 2
            match addRel8 nextPc relB.toNat totalLen with
            | some target => mk (.jmp target) 1 r
            | none => none
        | [] => none
    | 0xE9 =>
        if has66 then none else
        match readU32Imm afterOp with
        | some (d32, r) =>
            let nextPc := pc + pfxLen + 5
            match addRel32 nextPc d32 totalLen with
            | some target => mk (.jmp target) 4 r
            | none => none
        | none => none
    | 0x8D =>
        if has66 then none else
        match decodeModRM rexX rexB afterOp with
        | some (reg3, .inr ea, m, r) => mk (.lea sz (mkReg rexR reg3) ea) m r
        | _ => none
    | 0x89 =>
        match decodeModRM rexX rexB afterOp with
        | some (reg3, .inl rm3, m, r) =>
            if has66 && !rexW then none else mk (.movRR sz (mkReg rexB rm3) (mkReg rexR reg3)) m r
        | some (reg3, .inr ea, m, r) =>
            if has66 && !rexW then mk (.store16 ea (mkReg rexR reg3)) m r
            else mk (.store sz ea (mkReg rexR reg3)) m r
        | none => none
    | 0x8B =>
        match decodeModRM rexX rexB afterOp with
        | some (reg3, .inl rm3, m, r) =>
            if has66 && !rexW then none else mk (.movRR sz (mkReg rexR reg3) (mkReg rexB rm3)) m r
        | some (reg3, .inr ea, m, r) =>
            if has66 && !rexW then mk (.load16 (mkReg rexR reg3) ea) m r
            else mk (.load sz (mkReg rexR reg3) ea) m r
        | none => none
    | 0x88 =>
        match decodeModRM rexX rexB afterOp with
        | some (reg3, .inl rm3, m, r) => mk (.mov8RR (reg8Of hasRex rexB rm3) (reg8Of hasRex rexR reg3)) m r
        | some (reg3, .inr ea, m, r)  => mk (.store8 ea (reg8Of hasRex rexR reg3)) m r
        | none => none
    | 0x8A =>
        match decodeModRM rexX rexB afterOp with
        | some (reg3, .inl rm3, m, r) => mk (.mov8RR (reg8Of hasRex rexR reg3) (reg8Of hasRex rexB rm3)) m r
        | some (reg3, .inr ea, m, r)  => mk (.load8 (reg8Of hasRex rexR reg3) ea) m r
        | none => none
    | 0xC6 =>
        match decodeModRM rexX rexB afterOp with
        | some (0, .inl rm3, m, immB :: r) => mk (.mov8Imm (reg8Of hasRex rexB rm3) (BitVec.ofNat 8 immB.toNat)) (m + 1) r
        | some (0, .inr ea, m, immB :: r)  => mk (.store8Imm ea (BitVec.ofNat 8 immB.toNat)) (m + 1) r
        | _ => none
    | 0xC7 =>
        match decodeModRM rexX rexB afterOp with
        | some (0, .inl rm3, m, afterM) =>
            if has66 && !rexW then none else
            match readU32Imm afterM with
            | some (u32, r) => mk (.movImm sz (mkReg rexB rm3) (signExt32To64 u32)) (m + 4) r
            | none => none
        | some (0, .inr ea, m, afterM) =>
            if has66 && !rexW then
              match readU16Imm afterM with
              | some (u16, r) => mk (.store16Imm ea (BitVec.ofNat 16 u16)) (m + 2) r
              | none => none
            else
              match readU32Imm afterM with
              | some (u32, r) => mk (.storeImm sz ea (signExt32To64 u32)) (m + 4) r
              | none => none
        | _ => none
    | 0x63 =>
        if !rexW then none else
        match decodeModRM rexX rexB afterOp with
        | some (reg3, .inl rm3, m, r) => mk (.movsxd (mkReg rexR reg3) (mkReg rexB rm3)) m r
        | some (reg3, .inr ea, m, r)  => mk (.loadSxd (mkReg rexR reg3) ea) m r
        | none => none
    | 0x6B =>
        if has66 then none else
        match decodeModRM rexX rexB afterOp with
        | some (reg3, .inl rm3, m, immB :: r) =>
            mk (.imul3 sz (mkReg rexR reg3) (mkReg rexB rm3) (signExt8To64 immB.toNat)) (m + 1) r
        | some (reg3, .inr ea, m, immB :: r) =>
            mk (.imul3M sz (mkReg rexR reg3) ea (signExt8To64 immB.toNat)) (m + 1) r
        | _ => none
    | 0x69 =>
        if has66 then none else
        match decodeModRM rexX rexB afterOp with
        | some (reg3, .inl rm3, m, afterM) =>
            match readU32Imm afterM with
            | some (u32, r) => mk (.imul3 sz (mkReg rexR reg3) (mkReg rexB rm3) (signExt32To64 u32)) (m + 4) r
            | none => none
        | some (reg3, .inr ea, m, afterM) =>
            match readU32Imm afterM with
            | some (u32, r) => mk (.imul3M sz (mkReg rexR reg3) ea (signExt32To64 u32)) (m + 4) r
            | none => none
        | none => none
    | 0x01 | 0x09 | 0x21 | 0x29 | 0x31 | 0x39 =>
        if has66 then none else
        match aluOpOfExt (op / 8), decodeModRM rexX rexB afterOp with
        | some aop, some (reg3, .inl rm3, m, r) => mk (.aluRR sz aop (mkReg rexB rm3) (mkReg rexR reg3)) m r
        | some aop, some (reg3, .inr ea, m, r)  => mk (.aluMR sz aop ea (mkReg rexR reg3)) m r
        | _, _ => none
    | 0x03 | 0x0B | 0x23 | 0x2B | 0x33 | 0x3B =>
        if has66 then none else
        match aluOpOfExt (op / 8), decodeModRM rexX rexB afterOp with
        | some aop, some (reg3, .inl rm3, m, r) => mk (.aluRR sz aop (mkReg rexR reg3) (mkReg rexB rm3)) m r
        | some aop, some (reg3, .inr ea, m, r)  => mk (.aluRM sz aop (mkReg rexR reg3) ea) m r
        | _, _ => none
    | 0x05 | 0x0D | 0x25 | 0x2D | 0x35 | 0x3D =>
        if has66 then none else
        match aluOpOfExt (op / 8), readU32Imm afterOp with
        | some aop, some (u32, r) => mk (.aluRI sz aop .rax (signExt32To64 u32)) 4 r
        | _, _ => none
    | 0x00 | 0x08 | 0x20 | 0x28 | 0x30 | 0x38 =>
        match aluOpOfExt (op / 8), decodeModRM rexX rexB afterOp with
        | some aop, some (reg3, .inl rm3, m, r) =>
            mk (.alu8RR aop (reg8Of hasRex rexB rm3) (reg8Of hasRex rexR reg3)) m r
        | some aop, some (reg3, .inr ea, m, r) =>
            mk (.alu8MR aop ea (reg8Of hasRex rexR reg3)) m r
        | _, _ => none
    | 0x02 | 0x0A | 0x22 | 0x2A | 0x32 | 0x3A =>
        match aluOpOfExt (op / 8), decodeModRM rexX rexB afterOp with
        | some aop, some (reg3, .inl rm3, m, r) =>
            mk (.alu8RR aop (reg8Of hasRex rexR reg3) (reg8Of hasRex rexB rm3)) m r
        | some aop, some (reg3, .inr ea, m, r) =>
            mk (.alu8RM aop (reg8Of hasRex rexR reg3) ea) m r
        | _, _ => none
    | 0x04 | 0x0C | 0x24 | 0x2C | 0x34 | 0x3C =>
        match aluOpOfExt (op / 8), afterOp with
        | some aop, immB :: r => mk (.alu8RI aop (.lo .rax) (BitVec.ofNat 8 immB.toNat)) 1 r
        | _, _ => none
    | 0x80 =>
        match decodeModRM rexX rexB afterOp with
        | some (ext, .inl rm3, m, immB :: r) =>
            match aluOpOfExt ext with
            | some aop => mk (.alu8RI aop (reg8Of hasRex rexB rm3) (BitVec.ofNat 8 immB.toNat)) (m + 1) r
            | none => none
        | some (ext, .inr ea, m, immB :: r) =>
            match aluOpOfExt ext with
            | some aop => mk (.alu8MI aop ea (BitVec.ofNat 8 immB.toNat)) (m + 1) r
            | none => none
        | _ => none
    | 0x81 =>
        if has66 then none else
        match decodeModRM rexX rexB afterOp with
        | some (ext, .inl rm3, m, afterM) =>
            match aluOpOfExt ext, readU32Imm afterM with
            | some aop, some (u32, r) => mk (.aluRI sz aop (mkReg rexB rm3) (signExt32To64 u32)) (m + 4) r
            | _, _ => none
        | some (ext, .inr ea, m, afterM) =>
            match aluOpOfExt ext, readU32Imm afterM with
            | some aop, some (u32, r) => mk (.aluMI sz aop ea (signExt32To64 u32)) (m + 4) r
            | _, _ => none
        | none => none
    | 0x83 =>
        if has66 then none else
        match decodeModRM rexX rexB afterOp with
        | some (ext, .inl rm3, m, immB :: r) =>
            match aluOpOfExt ext with
            | some aop => mk (.aluRI sz aop (mkReg rexB rm3) (signExt8To64 immB.toNat)) (m + 1) r
            | none => none
        | some (ext, .inr ea, m, immB :: r) =>
            match aluOpOfExt ext with
            | some aop => mk (.aluMI sz aop ea (signExt8To64 immB.toNat)) (m + 1) r
            | none => none
        | _ => none
    | 0x84 =>
        match decodeModRM rexX rexB afterOp with
        | some (reg3, .inl rm3, m, r) =>
            mk (.test8RR (reg8Of hasRex rexB rm3) (reg8Of hasRex rexR reg3)) m r
        | some (reg3, .inr ea, m, r) =>
            mk (.test8MR ea (reg8Of hasRex rexR reg3)) m r
        | none => none
    | 0x85 =>
        if has66 then none else
        match decodeModRM rexX rexB afterOp with
        | some (reg3, .inl rm3, m, r) => mk (.testRR sz (mkReg rexB rm3) (mkReg rexR reg3)) m r
        | some (reg3, .inr ea, m, r)  => mk (.testMR sz ea (mkReg rexR reg3)) m r
        | none => none
    | 0xA8 =>
        match afterOp with
        | immB :: r => mk (.test8RI (.lo .rax) (BitVec.ofNat 8 immB.toNat)) 1 r
        | [] => none
    | 0xA9 =>
        if has66 then none else
        match readU32Imm afterOp with
        | some (u32, r) => mk (.testRI sz .rax (signExt32To64 u32)) 4 r
        | none => none
    | 0xF6 =>
        match decodeModRM rexX rexB afterOp with
        | some (0, .inl rm3, m, immB :: r) => mk (.test8RI (reg8Of hasRex rexB rm3) (BitVec.ofNat 8 immB.toNat)) (m + 1) r
        | some (2, .inl rm3, m, r)         => mk (.not8 (reg8Of hasRex rexB rm3)) m r
        | some (3, .inl rm3, m, r)         => mk (.neg8 (reg8Of hasRex rexB rm3)) m r
        | some (0, .inr ea, m, immB :: r)  => mk (.test8MI ea (BitVec.ofNat 8 immB.toNat)) (m + 1) r
        | some (2, .inr ea, m, r)          => mk (.not8M ea) m r
        | some (3, .inr ea, m, r)          => mk (.neg8M ea) m r
        | _ => none
    | 0xF7 =>
        if has66 then none else
        match decodeModRM rexX rexB afterOp with
        | some (0, .inl rm3, m, afterM) =>
            match readU32Imm afterM with
            | some (u32, r) => mk (.testRI sz (mkReg rexB rm3) (signExt32To64 u32)) (m + 4) r
            | none => none
        | some (2, .inl rm3, m, r) => mk (.not sz (mkReg rexB rm3)) m r
        | some (3, .inl rm3, m, r) => mk (.neg sz (mkReg rexB rm3)) m r
        | some (0, .inr ea, m, afterM) =>
            match readU32Imm afterM with
            | some (u32, r) => mk (.testMI sz ea (signExt32To64 u32)) (m + 4) r
            | none => none
        | some (2, .inr ea, m, r) => mk (.notM sz ea) m r
        | some (3, .inr ea, m, r) => mk (.negM sz ea) m r
        | _ => none
    | 0xFE =>
        match decodeModRM rexX rexB afterOp with
        | some (0, .inl rm3, m, r) => mk (.inc8 (reg8Of hasRex rexB rm3)) m r
        | some (1, .inl rm3, m, r) => mk (.dec8 (reg8Of hasRex rexB rm3)) m r
        | some (0, .inr ea, m, r)  => mk (.inc8M ea) m r
        | some (1, .inr ea, m, r)  => mk (.dec8M ea) m r
        | _ => none
    | 0xFF =>
        if has66 then none else
        match decodeModRM rexX rexB afterOp with
        | some (0, .inl rm3, m, r) => mk (.inc sz (mkReg rexB rm3)) m r
        | some (1, .inl rm3, m, r) => mk (.dec sz (mkReg rexB rm3)) m r
        | some (0, .inr ea, m, r)  => mk (.incM sz ea) m r
        | some (1, .inr ea, m, r)  => mk (.decM sz ea) m r
        | _ => none
    | 0xC1 =>
        match decodeModRM rexX rexB afterOp with
        | some (ext, .inl rm3, m, immB :: r) =>
            match shiftOpOfExt ext with
            | some sop => mk (.shift shSz sop (mkReg rexB rm3) (.imm immB.toNat)) (m + 1) r
            | none => none
        | _ => none
    | 0xD1 =>
        match decodeModRM rexX rexB afterOp with
        | some (ext, .inl rm3, m, r) =>
            match shiftOpOfExt ext with
            | some sop => mk (.shift shSz sop (mkReg rexB rm3) (.imm 1)) m r
            | none => none
        | _ => none
    | 0xD3 =>
        match decodeModRM rexX rexB afterOp with
        | some (ext, .inl rm3, m, r) =>
            match shiftOpOfExt ext with
            | some sop => mk (.shift shSz sop (mkReg rexB rm3) .cl) m r
            | none => none
        | _ => none
    | _ =>
        if 0x50 <= op && op <= 0x57 then
          if has66 then none else
          mk (.push (regOfNat ((if rexB then 8 else 0) + (op - 0x50)))) 0 afterOp
        else if 0x58 <= op && op <= 0x5F then
          if has66 then none else
          mk (.pop (regOfNat ((if rexB then 8 else 0) + (op - 0x58)))) 0 afterOp
        else if 0x70 <= op && op <= 0x7F then
          if has66 then none else
          match condCodeOfNat (op - 0x70), afterOp with
          | some cc, relB :: r =>
              let nextPc := pc + pfxLen + 2
              match addRel8 nextPc relB.toNat totalLen with
              | some target => mk (.jcc cc target) 1 r
              | none => none
          | _, _ => none
        else if 0xB0 <= op && op <= 0xB7 then
          match afterOp with
          | immB :: r => mk (.mov8Imm (reg8Of hasRex rexB (op - 0xB0)) (BitVec.ofNat 8 immB.toNat)) 1 r
          | [] => none
        else if 0xB8 <= op && op <= 0xBF then
          if has66 && !rexW then none else
          let dst := regOfNat ((if rexB then 8 else 0) + (op - 0xB8))
          if rexW then
            match readU64Imm afterOp with
            | some (u64, r) => mk (.movImm .w64 dst (BitVec.ofNat 64 u64)) 8 r
            | none => none
          else
            match readU32Imm afterOp with
            | some (u32, r) => mk (.movImm .w32 dst (BitVec.ofNat 64 u32)) 4 r
            | none => none
        else none

@[simp] def decodeLoop (fuel pc totalLen : Nat) (bs : List UInt8) :
    Option (List DecodedMemInstr) :=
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

@[simp] def decodeProgram (bytes : List UInt8) : Option (List DecodedMemInstr) :=
  decodeLoop bytes.length 0 bytes.length bytes

@[simp] def decodeAll (bytes : List UInt8) : Option (List X86MemInstr) :=
  match decodeProgram bytes with
  | none => none
  | some prog => some (prog.map DecodedMemInstr.instr)

/-! ## Bounded Control-Flow Execution & Top-Level Memory+ABI Refinement -/

@[simp] def findInstr (prog : List DecodedMemInstr) (pc : Nat) : Option DecodedMemInstr :=
  match prog with
  | [] => none
  | di :: rest =>
      match Nat.beq di.offset pc with
      | true  => some di
      | false => findInstr rest pc

/-- Execute a decoded memory+loop x86_64 program with explicit step `fuel`.
Returns `some MemAbiPostState` ONLY if `ret` (`0xC3`) is reached with:
- `st.fault == false` (zero out-of-bounds or out-of-frame memory accesses),
- `st.rspDirty == false`, `st.stack == []`, `st.stackAlloc == 0` (balanced stack),
- zero poison flag reads. -/
@[simp] def execMemLoop (fuel : Nat) (prog : List DecodedMemInstr) (pc : Nat)
    (retAddr : BitVec 64) (st : MemState) : Option MemAbiPostState :=
  match fuel with
  | 0 => none
  | f + 1 =>
      match findInstr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret =>
              match st.rspDirty, st.stack, st.stackAlloc with
              | false, [], 0 =>
                  let post : MemAbiPostState := {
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
                    mem   := st.mem
                  }
                  cond st.fault none (some post)
              | _, _, _ => none
          | .jmp target => execMemLoop f prog target retAddr st
          | .jcc cc target =>
              match evalCond cc st.flags with
              | none => none
              | some b =>
                  cond b
                    (execMemLoop f prog target retAddr st)
                    (execMemLoop f prog di.nextPc retAddr st)
          | other =>
              match execMemInstr st other with
              | none => none
              | some st' => execMemLoop f prog di.nextPc retAddr st'

@[simp] def execDecodedMemAbi : Option (List DecodedMemInstr) → List MemRange → Nat →
    MemAbiInitState → Option MemAbiPostState
  | none, _, _, _ => none
  | some prog, writable, fuel, init =>
      execMemLoop fuel prog 0 init.retAddr (initMemStateFromAbi writable init)

/-- Top-level System V AMD64 execution semantics for raw `.text` bytes with byte-addressed
memory, caller-memory frame enforcement, Intel SDM poison flags, and bounded step `fuel`. -/
@[simp] def execX86MemAbi (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  execDecodedMemAbi (decodeProgram bytes) writable fuel init

/-- Full System V AMD64 Memory + Loop + Frame-Condition Refinement Specification:
asserts that executing `bytes` from universally quantified `init` within `fuel` steps
terminates cleanly at `ret` with:
1. `RAX` matching `NobleMemSem.evalMemProgram prog [rdi, rsi, rdx, rcx, r8_0, r9_0] init.mem0`,
2. exact byte-for-byte memory equivalence `∀ addr, post.mem addr = spec.mem addr`,
3. explicit caller-memory frame preservation `memFramePreserved init.mem0 post.mem writable`,
4. all 6 callee-saved GPRs (`RBX, RBP, R12..R15`) preserved bit-for-bit,
5. balanced caller stack (`RSP' = rsp0 + 8`) and unmodified return address (`retPc = retAddr`),
6. zero out-of-bounds/out-of-frame memory accesses and zero poison flag reads. -/
@[simp] def memAbiRefines (bytes : List UInt8) (prog : MemProgram)
    (writable : List (BitVec 64 × BitVec 64)) (fuel : Nat) (init : MemAbiInitState) : Prop :=
  let spec := evalMemProgram prog
    [init.rdi, init.rsi, init.rdx, init.rcx, init.r8_0, init.r9_0] init.mem0
  ∃ post, execX86MemAbi bytes writable fuel init = some post ∧
    post.rax = spec.retVal ∧
    (∀ addr : BitVec 64, post.mem addr = spec.mem addr) ∧
    memFramePreserved init.mem0 post.mem writable ∧
    post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
    post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
    post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
    post.rsp = init.rsp0 + 8#64 ∧
    post.retPc = init.retAddr

/-- Execute a decoded memory+loop x86_64 program while dynamically tracking peak stack usage
in bytes (`Nat.max` over `st.stack.length * 8 + st.stackAlloc` at every executed instruction,
covering both `push` qwords and `sub $N, %rsp` local scratch frames).
Returns `some (post, peakStackBytes)` ONLY if `ret` (`0xC3`) is reached with `st.fault == false`,
`st.rspDirty == false`, `st.stack == []`, `st.stackAlloc == 0`, and zero poison flag reads. -/
@[simp] def execMemLoopWithPeakAux (fuel : Nat) (prog : List DecodedMemInstr) (pc : Nat)
    (retAddr : BitVec 64) (st : MemState) (curPeak : Nat) : Option (MemAbiPostState × Nat) :=
  match fuel with
  | 0 => none
  | f + 1 =>
      match findInstr prog pc with
      | none => none
      | some di =>
          match di.instr with
          | .ret =>
              match st.rspDirty, st.stack, st.stackAlloc with
              | false, [], 0 =>
                  let post : MemAbiPostState := {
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
                    mem   := st.mem
                  }
                  cond st.fault none (some (post, curPeak))
              | _, _, _ => none
          | .jmp target => execMemLoopWithPeakAux f prog target retAddr st curPeak
          | .jcc cc target =>
              match evalCond cc st.flags with
              | none => none
              | some b =>
                  cond b
                    (execMemLoopWithPeakAux f prog target retAddr st curPeak)
                    (execMemLoopWithPeakAux f prog di.nextPc retAddr st curPeak)
          | other =>
              match execMemInstr st other with
              | none => none
              | some st' =>
                  execMemLoopWithPeakAux f prog di.nextPc retAddr st'
                    (Nat.max curPeak (curStackBytes st'))

/-- Entrypoint wrapper matching the 5-argument `execMemLoop` signature, returning
`some (post, peakStackBytes)` on clean `ret`. -/
@[simp] def execMemLoopWithPeak (fuel : Nat) (prog : List DecodedMemInstr) (pc : Nat)
    (retAddr : BitVec 64) (st : MemState) : Option (MemAbiPostState × Nat) :=
  execMemLoopWithPeakAux fuel prog pc retAddr st (curStackBytes st)

@[simp] def execDecodedMemAbiWithStack : Option (List DecodedMemInstr) → List MemRange → Nat →
    Mem → MemAbiInitState → Option (MemAbiPostState × Nat)
  | none, _, _, _, _ => none
  | some prog, writable, fuel, stackMem0, init =>
      execMemLoopWithPeak fuel prog 0 init.retAddr
        (initMemStateFromAbiWithStack writable stackMem0 init)

/-- Stack-aware top-level System V AMD64 execution semantics for raw `.text` bytes over
universally quantified arbitrary initial local stack memory `stackMem0 : Mem`, returning
`some (post, peakStackBytes)` on clean `ret`. -/
@[simp] def execX86MemAbiWithStack (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (stackMem0 : Mem) (init : MemAbiInitState) : Option (MemAbiPostState × Nat) :=
  execDecodedMemAbiWithStack (decodeProgram bytes) writable fuel stackMem0 init

/-- Stack-aware System V AMD64 Memory + Loop + Frame-Condition + Peak-Stack Refinement:
asserts that executing `bytes` from universally quantified `init` AND arbitrary initial local
stack scratch memory `stackMem0 : Mem` within `fuel` steps terminates cleanly at `ret` with:
1. dynamic `peakStack ≤ stackBound` (covering every `push` and `sub $N, %rsp`),
2. `RAX` matching `NobleMemSem.evalMemProgram prog [rdi, rsi, rdx, rcx, r8_0, r9_0] init.mem0`,
3. exact byte-for-byte memory equivalence `∀ addr, post.mem addr = spec.mem addr`,
4. explicit caller-memory frame preservation `memFramePreserved init.mem0 post.mem writable`,
5. all 6 callee-saved GPRs (`RBX, RBP, R12..R15`) preserved bit-for-bit,
6. balanced caller stack (`RSP' = rsp0 + 8`) and unmodified return address (`retPc = retAddr`),
7. zero out-of-bounds/out-of-frame memory accesses and zero poison flag reads. -/
@[simp] def memAbiRefinesStackAware (bytes : List UInt8) (prog : MemProgram)
    (writable : List (BitVec 64 × BitVec 64)) (stackBound : Nat) (fuel : Nat)
    (stackMem0 : Mem) (init : MemAbiInitState) : Prop :=
  let spec := evalMemProgram prog
    [init.rdi, init.rsi, init.rdx, init.rcx, init.r8_0, init.r9_0] init.mem0
  ∃ post peakStack,
    execX86MemAbiWithStack bytes writable fuel stackMem0 init = some (post, peakStack) ∧
    peakStack ≤ stackBound ∧
    post.rax = spec.retVal ∧
    (∀ addr : BitVec 64, post.mem addr = spec.mem addr) ∧
    memFramePreserved init.mem0 post.mem writable ∧
    post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
    post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
    post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
    post.rsp = init.rsp0 + 8#64 ∧
    post.retPc = init.retAddr

/-! ## Universal Caller-Memory Frame Preservation Meta-Theorem (0 `sorryAx`) -/

private theorem writeMem8Checked_preserves_frame (st : MemState) (addr : BitVec 64) (v : BitVec 8) :
    memFramePreserved st.mem (writeMem8Checked st addr v).mem st.writable ∧
    (writeMem8Checked st addr v).writable = st.writable := by
  have hm := writeU8BvCond_preserves_frame st.mem addr v st.writable
  unfold writeMem8Checked
  cases st.stackAlloc <;> exact ⟨hm, rfl⟩

private theorem writeMem16Checked_preserves_frame (st : MemState) (addr : BitVec 64) (v : BitVec 16) :
    memFramePreserved st.mem (writeMem16Checked st addr v).mem st.writable ∧
    (writeMem16Checked st addr v).writable = st.writable := by
  have hm := writeU16Cond_preserves_frame st.mem addr v st.writable
  unfold writeMem16Checked
  cases st.stackAlloc <;> exact ⟨hm, rfl⟩

private theorem writeMem32Checked_preserves_frame (st : MemState) (addr : BitVec 64) (v : BitVec 32) :
    memFramePreserved st.mem (writeMem32Checked st addr v).mem st.writable ∧
    (writeMem32Checked st addr v).writable = st.writable := by
  have hm := writeU32Cond_preserves_frame st.mem addr v st.writable
  unfold writeMem32Checked
  cases st.stackAlloc <;> exact ⟨hm, rfl⟩

private theorem writeMem64Checked_preserves_frame (st : MemState) (addr : BitVec 64) (v : BitVec 64) :
    memFramePreserved st.mem (writeMem64Checked st addr v).mem st.writable ∧
    (writeMem64Checked st addr v).writable = st.writable := by
  have hm := writeU64Cond_preserves_frame st.mem addr v st.writable
  unfold writeMem64Checked
  cases st.stackAlloc <;> exact ⟨hm, rfl⟩

private theorem setReg64_mem_writable (st : MemState) (r : Reg) (v : BitVec 64) :
    (setReg64 st r v).mem = st.mem ∧ (setReg64 st r v).writable = st.writable := by
  cases r <;> exact ⟨rfl, rfl⟩

private theorem setReg32_mem_writable (st : MemState) (r : Reg) (v : BitVec 32) :
    (setReg32 st r v).mem = st.mem ∧ (setReg32 st r v).writable = st.writable :=
  setReg64_mem_writable st r _

private theorem setReg16_mem_writable (st : MemState) (r : Reg) (v : BitVec 16) :
    (setReg16 st r v).mem = st.mem ∧ (setReg16 st r v).writable = st.writable :=
  setReg64_mem_writable st r _

private theorem setReg8_mem_writable (st : MemState) (r : Reg8) (v : BitVec 8) :
    (setReg8 st r v).mem = st.mem ∧ (setReg8 st r v).writable = st.writable := by
  cases r <;> exact setReg64_mem_writable st _ _

private theorem readMem8Checked_mem_writable (st : MemState) (addr : BitVec 64) :
    (readMem8Checked st addr).2.mem = st.mem ∧ (readMem8Checked st addr).2.writable = st.writable := by
  unfold readMem8Checked
  cases st.stackAlloc <;> exact ⟨rfl, rfl⟩

private theorem readMem16Checked_mem_writable (st : MemState) (addr : BitVec 64) :
    (readMem16Checked st addr).2.mem = st.mem ∧ (readMem16Checked st addr).2.writable = st.writable := by
  unfold readMem16Checked
  cases st.stackAlloc <;> exact ⟨rfl, rfl⟩

private theorem readMem32Checked_mem_writable (st : MemState) (addr : BitVec 64) :
    (readMem32Checked st addr).2.mem = st.mem ∧ (readMem32Checked st addr).2.writable = st.writable := by
  unfold readMem32Checked
  cases st.stackAlloc <;> exact ⟨rfl, rfl⟩

private theorem readMem64Checked_mem_writable (st : MemState) (addr : BitVec 64) :
    (readMem64Checked st addr).2.mem = st.mem ∧ (readMem64Checked st addr).2.writable = st.writable := by
  unfold readMem64Checked
  cases st.stackAlloc <;> exact ⟨rfl, rfl⟩

/-- Every single instruction preserves caller memory outside `st.writable` (and leaves `st.writable`
unchanged). -/
theorem execMemInstr_frame_preserved (st st' : MemState) (ins : X86MemInstr)
    (h : execMemInstr st ins = some st') :
    memFramePreserved st.mem st'.mem st.writable ∧ st'.writable = st.writable := by
  cases ins with
  | movRR sz dst src =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · exact ⟨by rw [(setReg32_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg32_mem_writable ..).2⟩
      · exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | movImm sz dst imm =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · exact ⟨by rw [(setReg32_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg32_mem_writable ..).2⟩
      · exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | mov8RR dst src =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      exact ⟨by rw [(setReg8_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg8_mem_writable ..).2⟩
  | mov8Imm dst imm =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      exact ⟨by rw [(setReg8_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg8_mem_writable ..).2⟩
  | movzx8 dst src =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | movzx16 dst src =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | movsx8 sz dst src =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · exact ⟨by rw [(setReg32_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg32_mem_writable ..).2⟩
      · exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | movsx16 sz dst src =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · exact ⟨by rw [(setReg32_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg32_mem_writable ..).2⟩
      · exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | movsxd dst src =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | lea sz dst ea =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · exact ⟨by rw [(setReg32_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg32_mem_writable ..).2⟩
      · exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | aluRR sz op dst src =>
      cases sz <;> cases op <;> simp only [execMemInstr] at h <;>
        (try split at h) <;> simp only [Option.some.injEq] at h <;> subst h <;>
        first
        | exact ⟨memFramePreserved_refl _ _, rfl⟩
        | exact ⟨by rw [(setReg32_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg32_mem_writable ..).2⟩
        | exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | aluRI sz op dst imm =>
      cases sz <;> cases op <;> cases dst <;> simp only [execMemInstr] at h <;>
        (try split at h) <;> simp only [Option.some.injEq] at h <;> subst h <;>
        exact ⟨memFramePreserved_refl _ _, rfl⟩
  | alu8RR op dst src =>
      cases op <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      all_goals first
        | exact ⟨memFramePreserved_refl _ _, rfl⟩
        | exact ⟨by rw [(setReg8_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg8_mem_writable ..).2⟩
  | alu8RI op dst imm =>
      cases op <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      all_goals first
        | exact ⟨memFramePreserved_refl _ _, rfl⟩
        | exact ⟨by rw [(setReg8_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg8_mem_writable ..).2⟩
  | testRR sz _ _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h <;>
        exact ⟨memFramePreserved_refl _ _, rfl⟩
  | testRI sz _ _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h <;>
        exact ⟨memFramePreserved_refl _ _, rfl⟩
  | test8RR _ _ =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      exact ⟨memFramePreserved_refl _ _, rfl⟩
  | test8RI _ _ =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      exact ⟨memFramePreserved_refl _ _, rfl⟩
  | imul2 sz dst _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · exact ⟨by rw [(setReg32_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg32_mem_writable ..).2⟩
      · exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | imul3 sz dst _ _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · exact ⟨by rw [(setReg32_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg32_mem_writable ..).2⟩
      · exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | neg sz dst =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · exact ⟨by rw [(setReg32_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg32_mem_writable ..).2⟩
      · exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | neg8 dst =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      exact ⟨by rw [(setReg8_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg8_mem_writable ..).2⟩
  | not sz dst =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · exact ⟨by rw [(setReg32_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg32_mem_writable ..).2⟩
      · exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | not8 dst =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      exact ⟨by rw [(setReg8_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg8_mem_writable ..).2⟩
  | inc sz dst =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · exact ⟨by rw [(setReg32_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg32_mem_writable ..).2⟩
      · exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | dec sz dst =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · exact ⟨by rw [(setReg32_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg32_mem_writable ..).2⟩
      · exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | inc8 dst =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      exact ⟨by rw [(setReg8_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg8_mem_writable ..).2⟩
  | dec8 dst =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      exact ⟨by rw [(setReg8_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg8_mem_writable ..).2⟩
  | shift sz _ dst _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · exact ⟨by rw [(setReg16_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg16_mem_writable ..).2⟩
      · exact ⟨by rw [(setReg32_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg32_mem_writable ..).2⟩
      · exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | cmov sz cc dst _ =>
      cases sz <;> simp only [execMemInstr] at h
      · cases hc : evalCond cc st.flags <;> simp only [hc, Option.some.injEq] at h
        · cases h
        · subst h; exact ⟨by rw [(setReg32_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg32_mem_writable ..).2⟩
      · cases hc : evalCond cc st.flags <;> simp only [hc, Option.some.injEq] at h
        · cases h
        · subst h; exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | setcc cc dst =>
      simp only [execMemInstr] at h
      cases hc : evalCond cc st.flags <;> simp only [hc, Option.some.injEq] at h
      · cases h
      · subst h; exact ⟨by rw [(setReg8_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg8_mem_writable ..).2⟩
  | load sz dst ea =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · have hr := readMem32Checked_mem_writable st (evalMemAddr st ea)
        exact ⟨by rw [(setReg32_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
               by rw [(setReg32_mem_writable ..).2, hr.2]⟩
      · have hr := readMem64Checked_mem_writable st (evalMemAddr st ea)
        exact ⟨by rw [(setReg64_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
               by rw [(setReg64_mem_writable ..).2, hr.2]⟩
  | load16 dst ea =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem16Checked_mem_writable st (evalMemAddr st ea)
      exact ⟨by rw [(setReg16_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
             by rw [(setReg16_mem_writable ..).2, hr.2]⟩
  | load8 dst ea =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem8Checked_mem_writable st (evalMemAddr st ea)
      exact ⟨by rw [(setReg8_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
             by rw [(setReg8_mem_writable ..).2, hr.2]⟩
  | loadZx8 dst ea =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem8Checked_mem_writable st (evalMemAddr st ea)
      exact ⟨by rw [(setReg64_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
             by rw [(setReg64_mem_writable ..).2, hr.2]⟩
  | loadZx16 dst ea =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem16Checked_mem_writable st (evalMemAddr st ea)
      exact ⟨by rw [(setReg64_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
             by rw [(setReg64_mem_writable ..).2, hr.2]⟩
  | loadSx8 sz dst ea =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · have hr := readMem8Checked_mem_writable st (evalMemAddr st ea)
        exact ⟨by rw [(setReg32_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
               by rw [(setReg32_mem_writable ..).2, hr.2]⟩
      · have hr := readMem8Checked_mem_writable st (evalMemAddr st ea)
        exact ⟨by rw [(setReg64_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
               by rw [(setReg64_mem_writable ..).2, hr.2]⟩
  | loadSx16 sz dst ea =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · have hr := readMem16Checked_mem_writable st (evalMemAddr st ea)
        exact ⟨by rw [(setReg32_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
               by rw [(setReg32_mem_writable ..).2, hr.2]⟩
      · have hr := readMem16Checked_mem_writable st (evalMemAddr st ea)
        exact ⟨by rw [(setReg64_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
               by rw [(setReg64_mem_writable ..).2, hr.2]⟩
  | loadSxd dst ea =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem32Checked_mem_writable st (evalMemAddr st ea)
      exact ⟨by rw [(setReg64_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
             by rw [(setReg64_mem_writable ..).2, hr.2]⟩
  | store sz ea src =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · exact writeMem32Checked_preserves_frame st _ _
      · exact writeMem64Checked_preserves_frame st _ _
  | store16 ea src =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      exact writeMem16Checked_preserves_frame st _ _
  | store8 ea src =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      exact writeMem8Checked_preserves_frame st _ _
  | storeImm sz ea imm =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · exact writeMem32Checked_preserves_frame st _ _
      · exact writeMem64Checked_preserves_frame st _ _
  | store16Imm ea imm =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      exact writeMem16Checked_preserves_frame st _ _
  | store8Imm ea imm =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      exact writeMem8Checked_preserves_frame st _ _
  | aluRM sz op dst ea =>
      cases sz <;> cases op <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      all_goals first
        | (have hr := readMem32Checked_mem_writable st (evalMemAddr st ea)
           first
           | exact ⟨by rw [hr.1]; exact memFramePreserved_refl _ _, hr.2⟩
           | exact ⟨by rw [(setReg32_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
                    by rw [(setReg32_mem_writable ..).2, hr.2]⟩)
        | (have hr := readMem64Checked_mem_writable st (evalMemAddr st ea)
           first
           | exact ⟨by rw [hr.1]; exact memFramePreserved_refl _ _, hr.2⟩
           | exact ⟨by rw [(setReg64_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
                    by rw [(setReg64_mem_writable ..).2, hr.2]⟩)
  | aluMR sz op ea src =>
      cases sz <;> cases op <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      all_goals first
        | (have hr := readMem32Checked_mem_writable st (evalMemAddr st ea)
           first
           | exact ⟨by rw [hr.1]; exact memFramePreserved_refl _ _, hr.2⟩
           | (rw [← hr.1, ← hr.2]; exact writeMem32Checked_preserves_frame _ _ _))
        | (have hr := readMem64Checked_mem_writable st (evalMemAddr st ea)
           first
           | exact ⟨by rw [hr.1]; exact memFramePreserved_refl _ _, hr.2⟩
           | (rw [← hr.1, ← hr.2]; exact writeMem64Checked_preserves_frame _ _ _))
  | aluMI sz op ea imm =>
      cases sz <;> cases op <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      all_goals first
        | (have hr := readMem32Checked_mem_writable st (evalMemAddr st ea)
           first
           | exact ⟨by rw [hr.1]; exact memFramePreserved_refl _ _, hr.2⟩
           | (rw [← hr.1, ← hr.2]; exact writeMem32Checked_preserves_frame _ _ _))
        | (have hr := readMem64Checked_mem_writable st (evalMemAddr st ea)
           first
           | exact ⟨by rw [hr.1]; exact memFramePreserved_refl _ _, hr.2⟩
           | (rw [← hr.1, ← hr.2]; exact writeMem64Checked_preserves_frame _ _ _))
  | alu8RM op dst ea =>
      cases op <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      all_goals
        have hr := readMem8Checked_mem_writable st (evalMemAddr st ea)
        first
        | exact ⟨by rw [hr.1]; exact memFramePreserved_refl _ _, hr.2⟩
        | exact ⟨by rw [(setReg8_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
                 by rw [(setReg8_mem_writable ..).2, hr.2]⟩
  | alu8MR op ea src =>
      cases op <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      all_goals
        have hr := readMem8Checked_mem_writable st (evalMemAddr st ea)
        first
        | exact ⟨by rw [hr.1]; exact memFramePreserved_refl _ _, hr.2⟩
        | (rw [← hr.1, ← hr.2]; exact writeMem8Checked_preserves_frame _ _ _)
  | alu8MI op ea imm =>
      cases op <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      all_goals
        have hr := readMem8Checked_mem_writable st (evalMemAddr st ea)
        first
        | exact ⟨by rw [hr.1]; exact memFramePreserved_refl _ _, hr.2⟩
        | (rw [← hr.1, ← hr.2]; exact writeMem8Checked_preserves_frame _ _ _)
  | testMR sz ea _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · have hr := readMem32Checked_mem_writable st (evalMemAddr st ea)
        exact ⟨by rw [hr.1]; exact memFramePreserved_refl _ _, hr.2⟩
      · have hr := readMem64Checked_mem_writable st (evalMemAddr st ea)
        exact ⟨by rw [hr.1]; exact memFramePreserved_refl _ _, hr.2⟩
  | testMI sz ea _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · have hr := readMem32Checked_mem_writable st (evalMemAddr st ea)
        exact ⟨by rw [hr.1]; exact memFramePreserved_refl _ _, hr.2⟩
      · have hr := readMem64Checked_mem_writable st (evalMemAddr st ea)
        exact ⟨by rw [hr.1]; exact memFramePreserved_refl _ _, hr.2⟩
  | test8MR ea _ =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem8Checked_mem_writable st (evalMemAddr st ea)
      exact ⟨by rw [hr.1]; exact memFramePreserved_refl _ _, hr.2⟩
  | test8MI ea _ =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem8Checked_mem_writable st (evalMemAddr st ea)
      exact ⟨by rw [hr.1]; exact memFramePreserved_refl _ _, hr.2⟩
  | incM sz ea =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · have hr := readMem32Checked_mem_writable st (evalMemAddr st ea)
        rw [← hr.1, ← hr.2]; exact writeMem32Checked_preserves_frame _ _ _
      · have hr := readMem64Checked_mem_writable st (evalMemAddr st ea)
        rw [← hr.1, ← hr.2]; exact writeMem64Checked_preserves_frame _ _ _
  | decM sz ea =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · have hr := readMem32Checked_mem_writable st (evalMemAddr st ea)
        rw [← hr.1, ← hr.2]; exact writeMem32Checked_preserves_frame _ _ _
      · have hr := readMem64Checked_mem_writable st (evalMemAddr st ea)
        rw [← hr.1, ← hr.2]; exact writeMem64Checked_preserves_frame _ _ _
  | inc8M ea =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem8Checked_mem_writable st (evalMemAddr st ea)
      rw [← hr.1, ← hr.2]; exact writeMem8Checked_preserves_frame _ _ _
  | dec8M ea =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem8Checked_mem_writable st (evalMemAddr st ea)
      rw [← hr.1, ← hr.2]; exact writeMem8Checked_preserves_frame _ _ _
  | negM sz ea =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · have hr := readMem32Checked_mem_writable st (evalMemAddr st ea)
        rw [← hr.1, ← hr.2]; exact writeMem32Checked_preserves_frame _ _ _
      · have hr := readMem64Checked_mem_writable st (evalMemAddr st ea)
        rw [← hr.1, ← hr.2]; exact writeMem64Checked_preserves_frame _ _ _
  | neg8M ea =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem8Checked_mem_writable st (evalMemAddr st ea)
      rw [← hr.1, ← hr.2]; exact writeMem8Checked_preserves_frame _ _ _
  | notM sz ea =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · have hr := readMem32Checked_mem_writable st (evalMemAddr st ea)
        rw [← hr.1, ← hr.2]; exact writeMem32Checked_preserves_frame _ _ _
      · have hr := readMem64Checked_mem_writable st (evalMemAddr st ea)
        rw [← hr.1, ← hr.2]; exact writeMem64Checked_preserves_frame _ _ _
  | not8M ea =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      have hr := readMem8Checked_mem_writable st (evalMemAddr st ea)
      rw [← hr.1, ← hr.2]; exact writeMem8Checked_preserves_frame _ _ _
  | imul2M sz dst ea =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · have hr := readMem32Checked_mem_writable st (evalMemAddr st ea)
        exact ⟨by rw [(setReg32_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
               by rw [(setReg32_mem_writable ..).2, hr.2]⟩
      · have hr := readMem64Checked_mem_writable st (evalMemAddr st ea)
        exact ⟨by rw [(setReg64_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
               by rw [(setReg64_mem_writable ..).2, hr.2]⟩
  | imul3M sz dst ea _ =>
      cases sz <;> simp only [execMemInstr, Option.some.injEq] at h <;> subst h
      · have hr := readMem32Checked_mem_writable st (evalMemAddr st ea)
        exact ⟨by rw [(setReg32_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
               by rw [(setReg32_mem_writable ..).2, hr.2]⟩
      · have hr := readMem64Checked_mem_writable st (evalMemAddr st ea)
        exact ⟨by rw [(setReg64_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
               by rw [(setReg64_mem_writable ..).2, hr.2]⟩
  | cmovM sz cc dst ea =>
      cases sz <;> simp only [execMemInstr] at h
      · have hr := readMem32Checked_mem_writable st (evalMemAddr st ea)
        cases hc : evalCond cc (readMem32Checked st (evalMemAddr st ea)).2.flags <;>
          simp only [hc, Option.some.injEq] at h
        · cases h
        · subst h
          exact ⟨by rw [(setReg32_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
                 by rw [(setReg32_mem_writable ..).2, hr.2]⟩
      · have hr := readMem64Checked_mem_writable st (evalMemAddr st ea)
        cases hc : evalCond cc (readMem64Checked st (evalMemAddr st ea)).2.flags <;>
          simp only [hc, Option.some.injEq] at h
        · cases h
        · subst h
          exact ⟨by rw [(setReg64_mem_writable ..).1, hr.1]; exact memFramePreserved_refl _ _,
                 by rw [(setReg64_mem_writable ..).2, hr.2]⟩
  | setccM cc ea =>
      simp only [execMemInstr] at h
      cases hc : evalCond cc st.flags <;> simp only [hc, Option.some.injEq] at h
      · cases h
      · subst h; exact writeMem8Checked_preserves_frame st _ _
  | push src =>
      simp only [execMemInstr] at h
      cases hd : st.rspDirty <;> cases ha : st.stackAlloc <;> cases hb : Nat.ble 64 st.stack.length <;>
        simp only [hd, ha, hb] at h
      all_goals try cases h
      exact ⟨memFramePreserved_refl _ _, rfl⟩
  | pop dst =>
      simp only [execMemInstr] at h
      cases hd : st.rspDirty <;> cases ha : st.stackAlloc <;> cases hs : st.stack <;>
        simp only [hd, ha, hs] at h
      all_goals try cases h
      exact ⟨by rw [(setReg64_mem_writable ..).1]; exact memFramePreserved_refl _ _, (setReg64_mem_writable ..).2⟩
  | nop | jcc _ _ | jmp _ | ret =>
      simp only [execMemInstr, Option.some.injEq] at h; subst h
      exact ⟨memFramePreserved_refl _ _, rfl⟩

/-- Universal caller-memory frame preservation across arbitrary fuel & control flow. -/
theorem execMemLoop_frame_preserved (fuel : Nat) (prog : List DecodedMemInstr)
    (pc : Nat) (retAddr : BitVec 64) (st : MemState) (post : MemAbiPostState)
    (h : execMemLoop fuel prog pc retAddr st = some post) :
    memFramePreserved st.mem post.mem st.writable := by
  induction fuel generalizing pc st with
  | zero => simp [execMemLoop] at h
  | succ f ih =>
      unfold execMemLoop at h
      split at h
      · cases h
      · rename_i di _
        split at h
        · split at h
          · cases hf : st.fault <;> simp only [hf, Bool.cond_true, Bool.cond_false] at h
            · cases h; exact memFramePreserved_refl _ _
            · cases h
          · cases h
        · rename_i target _; exact ih target st h
        · rename_i cc target _
          split at h
          · cases h
          · rename_i b _
            cases b
            · exact ih di.nextPc st (by simpa using h)
            · exact ih target st (by simpa using h)
        · split at h
          · cases h
          · rename_i st' hex
            have h1 := execMemInstr_frame_preserved st st' _ hex
            have h2 := ih di.nextPc st' h
            rw [h1.2] at h2
            exact memFramePreserved_trans h1.1 h2

/-- Top-level universal frame-preservation theorem for `execX86MemAbi`. -/
theorem execX86MemAbi_frame_preserved {bytes : List UInt8} {writable : List MemRange}
    {fuel : Nat} {init : MemAbiInitState} {post : MemAbiPostState}
    (h : execX86MemAbi bytes writable fuel init = some post) :
    memFramePreserved init.mem0 post.mem writable := by
  simp only [execX86MemAbi] at h
  cases hdec : decodeProgram bytes with
  | none => rw [hdec] at h; simp at h
  | some prog =>
      rw [hdec] at h
      exact execMemLoop_frame_preserved fuel prog 0 init.retAddr
        (initMemStateFromAbi writable init) post h

/-- Functional projection equivalence: `execMemLoopWithPeakAux` produces the exact same
`MemAbiPostState` (or `none`) as `execMemLoop` for every fuel, program, state, and peak accumulator. -/
theorem execMemLoopWithPeakAux_fst_eq_execMemLoop (fuel : Nat) (prog : List DecodedMemInstr)
    (pc : Nat) (retAddr : BitVec 64) (st : MemState) (curPeak : Nat) :
    (execMemLoopWithPeakAux fuel prog pc retAddr st curPeak).map Prod.fst =
    execMemLoop fuel prog pc retAddr st := by
  induction fuel generalizing pc st curPeak with
  | zero => rfl
  | succ f ih =>
      unfold execMemLoopWithPeakAux execMemLoop
      cases findInstr prog pc with
      | none => rfl
      | some di =>
          dsimp only
          split
          · cases st.rspDirty <;> cases st.stack <;> cases st.stackAlloc <;> try rfl
            cases st.fault <;> rfl
          · exact ih _ st curPeak
          · cases evalCond _ st.flags with
            | none => rfl
            | some b =>
                cases b
                · exact ih di.nextPc st curPeak
                · exact ih _ st curPeak
          · cases execMemInstr st _ with
            | none => rfl
            | some st' => exact ih di.nextPc st' (Nat.max curPeak (curStackBytes st'))

/-- Universal caller-memory frame preservation for stack-aware `execMemLoopWithPeakAux`. -/
theorem execMemLoopWithPeakAux_frame_preserved (fuel : Nat) (prog : List DecodedMemInstr)
    (pc : Nat) (retAddr : BitVec 64) (st : MemState) (curPeak : Nat)
    (post : MemAbiPostState) (peakStack : Nat)
    (h : execMemLoopWithPeakAux fuel prog pc retAddr st curPeak = some (post, peakStack)) :
    memFramePreserved st.mem post.mem st.writable := by
  have h1 := execMemLoopWithPeakAux_fst_eq_execMemLoop fuel prog pc retAddr st curPeak
  rw [h] at h1
  exact execMemLoop_frame_preserved fuel prog pc retAddr st post h1.symm

/-- Top-level universal frame-preservation theorem for `execX86MemAbiWithStack`. -/
theorem execX86MemAbiWithStack_frame_preserved {bytes : List UInt8} {writable : List MemRange}
    {fuel : Nat} {stackMem0 : Mem} {init : MemAbiInitState}
    {post : MemAbiPostState} {peakStack : Nat}
    (h : execX86MemAbiWithStack bytes writable fuel stackMem0 init = some (post, peakStack)) :
    memFramePreserved init.mem0 post.mem writable := by
  simp only [execX86MemAbiWithStack] at h
  cases hdec : decodeProgram bytes with
  | none => rw [hdec] at h; simp at h
  | some prog =>
      rw [hdec] at h
      exact execMemLoopWithPeakAux_frame_preserved fuel prog 0 init.retAddr
        (initMemStateFromAbiWithStack writable stackMem0 init) 0 post peakStack h

/-! ## Branch & Fault Normalization Lemmas (Zero Extra Axioms) -/

@[simp] theorem cond_some_some {α : Type} (c : Bool) (x y : α) :
    cond c (some x) (some y) = some (cond c x y) := by
  cases c <;> rfl

@[simp] theorem ite_some_some {α : Type} (c : Prop) [Decidable c] (x y : α) :
    (if c then some x else some y) = some (if c then x else y) := by
  split <;> rfl

@[simp] theorem cond_same {α : Type} (c : Bool) (x : α) :
    cond c x x = x := by
  cases c <;> rfl

@[simp] theorem cond_fault_merge {α : Type} (c fT fF : Bool) (pT pF : α) :
    cond c (cond fT none (some pT)) (cond fF none (some pF)) =
    cond (cond c fT fF) none (some (cond c pT pF)) := by
  cases c <;> cases fT <;> cases fF <;> rfl

@[simp] theorem cond_fault_some_left {α : Type} (c fF : Bool) (pT pF : α) :
    cond c (some pT) (cond fF none (some pF)) =
    cond (cond c false fF) none (some (cond c pT pF)) := by
  cases c <;> cases fF <;> rfl

@[simp] theorem cond_fault_some_right {α : Type} (c fT : Bool) (pT pF : α) :
    cond c (cond fT none (some pT)) (some pF) =
    cond (cond c fT false) none (some (cond c pT pF)) := by
  cases c <;> cases fT <;> rfl

theorem cond_none_some_eq_some {α : Type} {f : Bool} {x : α} (hf : f = false) :
    cond f none (some x) = some x := by
  rw [hf]; rfl

@[simp] theorem cond_memAbiPost_rax (c : Bool) (x y : MemAbiPostState) :
    (cond c x y).rax = cond c x.rax y.rax := by cases c <;> rfl
@[simp] theorem cond_memAbiPost_rbx (c : Bool) (x y : MemAbiPostState) :
    (cond c x y).rbx = cond c x.rbx y.rbx := by cases c <;> rfl
@[simp] theorem cond_memAbiPost_rbp (c : Bool) (x y : MemAbiPostState) :
    (cond c x y).rbp = cond c x.rbp y.rbp := by cases c <;> rfl
@[simp] theorem cond_memAbiPost_r12 (c : Bool) (x y : MemAbiPostState) :
    (cond c x y).r12 = cond c x.r12 y.r12 := by cases c <;> rfl
@[simp] theorem cond_memAbiPost_r13 (c : Bool) (x y : MemAbiPostState) :
    (cond c x y).r13 = cond c x.r13 y.r13 := by cases c <;> rfl
@[simp] theorem cond_memAbiPost_r14 (c : Bool) (x y : MemAbiPostState) :
    (cond c x y).r14 = cond c x.r14 y.r14 := by cases c <;> rfl
@[simp] theorem cond_memAbiPost_r15 (c : Bool) (x y : MemAbiPostState) :
    (cond c x y).r15 = cond c x.r15 y.r15 := by cases c <;> rfl
@[simp] theorem cond_memAbiPost_rsp (c : Bool) (x y : MemAbiPostState) :
    (cond c x y).rsp = cond c x.rsp y.rsp := by cases c <;> rfl
@[simp] theorem cond_memAbiPost_retPc (c : Bool) (x y : MemAbiPostState) :
    (cond c x y).retPc = cond c x.retPc y.retPc := by cases c <;> rfl
@[simp] theorem cond_memAbiPost_mem (c : Bool) (x y : MemAbiPostState) (addr : BitVec 64) :
    (cond c x y).mem addr = cond c (x.mem addr) (y.mem addr) := by cases c <;> rfl

@[simp] theorem cond_prod_mk {α β : Type} (c : Bool) (a1 a2 : α) (b1 b2 : β) :
    cond c (a1, b1) (a2, b2) = (cond c a1 a2, cond c b1 b2) := by cases c <;> rfl

@[simp] theorem cond_prod_fst {α β : Type} (c : Bool) (x y : α × β) :
    (cond c x y).1 = cond c x.1 y.1 := by cases c <;> rfl

@[simp] theorem cond_prod_snd {α β : Type} (c : Bool) (x y : α × β) :
    (cond c x y).2 = cond c x.2 y.2 := by cases c <;> rfl

theorem cond_le_of_le (c : Bool) {a b bound : Nat} (ha : a ≤ bound) (hb : b ≤ bound) :
    cond c a b ≤ bound := by cases c <;> assumption

/-- Helper to combine `execX86MemAbi = some post` with the automatic frame-preservation proof. -/
theorem memAbiRefines_intro {bytes : List UInt8} {prog : MemProgram}
    {writable : List MemRange} {fuel : Nat} {init : MemAbiInitState}
    {post : MemAbiPostState}
    (hexec : execX86MemAbi bytes writable fuel init = some post)
    (hrax : post.rax = (evalMemProgram prog [init.rdi, init.rsi, init.rdx, init.rcx, init.r8_0, init.r9_0] init.mem0).retVal)
    (hmem : ∀ addr : BitVec 64, post.mem addr = (evalMemProgram prog [init.rdi, init.rsi, init.rdx, init.rcx, init.r8_0, init.r9_0] init.mem0).mem addr)
    (hrbx : post.rbx = init.rbx0)
    (hrbp : post.rbp = init.rbp0)
    (hr12 : post.r12 = init.r12_0)
    (hr13 : post.r13 = init.r13_0)
    (hr14 : post.r14 = init.r14_0)
    (hr15 : post.r15 = init.r15_0)
    (hrsp : post.rsp = init.rsp0 + 8#64)
    (hret : post.retPc = init.retAddr) :
    memAbiRefines bytes prog writable fuel init :=
  ⟨post, hexec, hrax, hmem, execX86MemAbi_frame_preserved hexec,
   hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩

/-- Helper to combine `execX86MemAbiWithStack = some (post, peakStack)` with `peakStack ≤ stackBound`
and the automatic universal frame-preservation proof (`execX86MemAbiWithStack_frame_preserved`). -/
theorem memAbiRefinesStackAware_intro {bytes : List UInt8} {prog : MemProgram}
    {writable : List MemRange} {stackBound fuel : Nat} {stackMem0 : Mem}
    {init : MemAbiInitState} {post : MemAbiPostState} {peakStack : Nat}
    (hexec : execX86MemAbiWithStack bytes writable fuel stackMem0 init = some (post, peakStack))
    (hpeak : peakStack ≤ stackBound)
    (hrax : post.rax = (evalMemProgram prog [init.rdi, init.rsi, init.rdx, init.rcx, init.r8_0, init.r9_0] init.mem0).retVal)
    (hmem : ∀ addr : BitVec 64, post.mem addr = (evalMemProgram prog [init.rdi, init.rsi, init.rdx, init.rcx, init.r8_0, init.r9_0] init.mem0).mem addr)
    (hrbx : post.rbx = init.rbx0)
    (hrbp : post.rbp = init.rbp0)
    (hr12 : post.r12 = init.r12_0)
    (hr13 : post.r13 = init.r13_0)
    (hr14 : post.r14 = init.r14_0)
    (hr15 : post.r15 = init.r15_0)
    (hrsp : post.rsp = init.rsp0 + 8#64)
    (hret : post.retPc = init.retAddr) :
    memAbiRefinesStackAware bytes prog writable stackBound fuel stackMem0 init :=
  ⟨post, peakStack, hexec, hpeak, hrax, hmem,
   execX86MemAbiWithStack_frame_preserved hexec,
   hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩

/-- Canonical address normalization helper for `bv_decide` UF matching on `mem0`. -/
theorem bv64_add_ofNat_assoc (x : BitVec 64) (a b : Nat) :
    (x + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

/-- Strip identical 64-bit constant multipliers (e.g. FNV prime `1099511628211#64`) before SAT
so `bv_decide` does not bit-blast unnecessary 64×64 multipliers. -/
theorem bv64_mul_congr_left {a b c : BitVec 64} (h : a = b) : a * c = b * c := by
  rw [h]

theorem bv64_mul_congr_comm {a b c : BitVec 64} (h : a = b) : c * a = b * c := by
  rw [h, BitVec.mul_comm]

theorem bv64_mul_congr_comm_r {a b c : BitVec 64} (h : a = b) : a * c = c * b := by
  rw [h, BitVec.mul_comm]

theorem bv64_mul_const_left (k : Nat) (x : BitVec 64) :
    BitVec.ofNat 64 k * x = x * BitVec.ofNat 64 k :=
  BitVec.mul_comm _ _

theorem bv64_cond_mul_left (c : Bool) (k x y : BitVec 64) :
    cond c (k * x) (k * y) = k * cond c x y := by
  cases c <;> rfl

theorem bv64_cond_mul_right (c : Bool) (k x y : BitVec 64) :
    cond c (x * k) (y * k) = cond c x y * k := by
  cases c <;> rfl

theorem bv64_xor_congr_same_left {x a b : BitVec 64} (h : a = b) : x ^^^ a = x ^^^ b := by
  rw [h]

theorem bv64_xor_congr_same_right {x a b : BitVec 64} (h : a = b) : a ^^^ x = b ^^^ x := by
  rw [h]

theorem bv64_xor_congr_swap_lr {x a b : BitVec 64} (h : a = b) : x ^^^ a = b ^^^ x := by
  rw [h, BitVec.xor_comm]

theorem bv64_xor_congr_swap_rl {x a b : BitVec 64} (h : a = b) : a ^^^ x = x ^^^ b := by
  rw [h, BitVec.xor_comm]

theorem inRangeSpanB_base (base : BitVec 64) (w len : Nat)
    (hw : w ≤ len) (hlen : len < 18446744073709551616) :
    inRangeSpanB base w (base, BitVec.ofNat 64 len) = true := by
  unfold inRangeSpanB
  rw [BitVec.sub_self]
  have h1 : BitVec.ule (BitVec.ofNat 64 w) (BitVec.ofNat 64 len) = true := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hw hlen), Nat.mod_eq_of_lt hlen]
    exact hw
  have h2 : BitVec.ule 0#64 (BitVec.ofNat 64 len - BitVec.ofNat 64 w) = true := by
    simp [BitVec.ule]
  simp [h1, h2]

theorem inRangeSpanB_base_off (base : BitVec 64) (off w len : Nat)
    (hfit : off + w ≤ len) (hlen : len < 18446744073709551616) :
    inRangeSpanB (base + BitVec.ofNat 64 off) w (base, BitVec.ofNat 64 len) = true := by
  unfold inRangeSpanB
  have hsub : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub]
  have hw_lt : w < 18446744073709551616 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left w off) hfit) hlen
  have hoff_lt : off < 18446744073709551616 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right off w) hfit) hlen
  have h1 : BitVec.ule (BitVec.ofNat 64 w) (BitVec.ofNat 64 len) = true := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt hw_lt, Nat.mod_eq_of_lt hlen]
    exact Nat.le_trans (Nat.le_add_left w off) hfit
  have h2 : BitVec.ule (BitVec.ofNat 64 off) (BitVec.ofNat 64 len - BitVec.ofNat 64 w) = true := by
    have hdiff : BitVec.ofNat 64 len - BitVec.ofNat 64 w = BitVec.ofNat 64 (len - w) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hw_lt, Nat.mod_eq_of_lt hlen,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le len w) hlen)]
      have hw_le : w ≤ len := Nat.le_trans (Nat.le_add_left w off) hfit
      have hmod : 2 ^ 64 - w + len = 2 ^ 64 + (len - w) := by omega
      rw [hmod, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hdiff]
    simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt hoff_lt, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le len w) hlen)]
    omega
  simp [h1, h2]

theorem rangesDisjointB_symm (r1 r2 : MemRange) (h : rangesDisjointB r1 r2 = true) :
    rangesDisjointB r2 r1 = true := by
  unfold rangesDisjointB at h ⊢
  revert h
  bv_decide

theorem readU64_writeU64_ranges_disjoint (m : Mem) (r1 r2 : MemRange) (p q v : BitVec 64)
    (hw1 : noWrapB r1 = true) (hw2 : noWrapB r2 = true) (hdisj : rangesDisjointB r1 r2 = true)
    (hp : inRangeSpanB p 8 r1 = true) (hq : inRangeSpanB q 8 r2 = true) :
    readU64 (writeU64 m p v) q = readU64 m q :=
  readU64_writeU64Cond_ranges_disjoint true m r1 r2 p q v hw1 hw2 hdisj hp hq

theorem readU8Bv_writeU8Bv_ranges_disjoint (m : Mem) (r1 r2 : MemRange) (p q : BitVec 64) (v : BitVec 8)
    (hw1 : noWrapB r1 = true) (hw2 : noWrapB r2 = true) (hdisj : rangesDisjointB r1 r2 = true)
    (hp : inRangeSpanB p 1 r1 = true) (hq : inRangeSpanB q 1 r2 = true) :
    readU8Bv (writeU8Bv m p v) q = readU8Bv m q :=
  readU8Bv_writeU8BvCond_ranges_disjoint true m r1 r2 p q v hw1 hw2 hdisj hp hq

/-! ## Pure-Kernel Unified `st.stackMem` Read/Write & Pointer Lemmas (`R38-P0-1`, 0 Extra Axioms) -/

@[simp] theorem readU64_writeU64_same (m : Mem) (a v : BitVec 64) :
    readU64 (writeU64 m a v) a = v :=
  NobleMemSem.readU64_writeU64_same m a v

theorem readU64_writeU64_disjoint (m : Mem) (p q v : BitVec 64)
    (h : (BitVec.ule 8#64 (q - p) && BitVec.ule 8#64 (p - q)) = true) :
    readU64 (writeU64 m p v) q = readU64 m q :=
  NobleMemSem.readU64_writeU64Cond_disjoint true m p q v h

@[simp] theorem bv64_sub_sub_ofNat (x : BitVec 64) (a b : Nat) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt
  omega

theorem bv64_sub_add_ofNat_le (x : BitVec 64) (a b : Nat) (h : b ≤ a) :
    (x - BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt
  omega

/-- Any two distinct 8-byte stack slots `a - 8*k1` and `a - 8*k2` (`k1 ≠ k2`, `k1, k2 ≤ 64`)
are unconditionally byte-disjoint in `BitVec 64` for EVERY `a : BitVec 64` (pure kernel, 0 `bv_decide`). -/
theorem readU64_writeU64_sub_disjoint_8 (m : Mem) (a v : BitVec 64) (k1 k2 : Nat)
    (hne : k1 ≠ k2) (h1 : k1 ≤ 64) (h2 : k2 ≤ 64) :
    readU64 (writeU64 m (a - BitVec.ofNat 64 (8 * k1)) v) (a - BitVec.ofNat 64 (8 * k2)) =
    readU64 m (a - BitVec.ofNat 64 (8 * k2)) := by
  apply readU64_writeU64_disjoint
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have ha := a.isLt
  omega

/-- Reading `a` past a push at `a - 8*k` (`1 ≤ k ≤ 64`) is unconditionally unaffected (pure kernel). -/
@[simp] theorem readU64_writeU64_disjoint_8 (m : Mem) (a v : BitVec 64) (k : Nat)
    (h1 : 1 ≤ k) (h2 : k ≤ 64) :
    readU64 (writeU64 m (a - BitVec.ofNat 64 (8 * k)) v) a = readU64 m a := by
  have h := readU64_writeU64_sub_disjoint_8 m a v k 0 (by omega) h2 (by omega)
  simpa [BitVec.sub_zero] using h

/-- Peel matching 64-bit stores on `hmem` goals into independent word-level subgoals,
avoiding 64-layer byte-level `cond` bit-blasting in SAT. -/
theorem writeU64Cond_eq_writeU64_congr {ok : Bool} {m1 m2 : Mem} {p1 p2 v1 v2 addr : BitVec 64}
    (hok : ok = true) (hp : p1 = p2) (hv : v1 = v2) (hm : m1 addr = m2 addr) :
    writeU64Cond ok m1 p1 v1 addr = writeU64 m2 p2 v2 addr := by
  subst hok; subst hp; subst hv
  simp [writeU64Cond, writeU64, writeU8BvCond, writeU8Bv, hm]

/-- Peel matching 8-bit stores on `hmem` goals into independent byte-level subgoals. -/
theorem writeU8BvCond_eq_writeU8Bv_congr {ok : Bool} {m1 m2 : Mem} {p1 p2 addr : BitVec 64} {v1 v2 : BitVec 8}
    (hok : ok = true) (hp : p1 = p2) (hv : v1 = v2) (hm : m1 addr = m2 addr) :
    writeU8BvCond ok m1 p1 v1 addr = writeU8Bv m2 p2 v2 addr := by
  subst hok; subst hp; subst hv
  simp [writeU8BvCond, writeU8Bv, hm]

/-- Push `cond` into `writeU64Cond` when both branches store to the same address with the same ok-check. -/
theorem cond_writeU64Cond_same_addr (c ok : Bool) (m1 m2 : Mem) (p v1 v2 : BitVec 64) (addr : BitVec 64) :
    cond c (writeU64Cond ok m1 p v1 addr) (writeU64Cond ok m2 p v2 addr) =
    writeU64Cond ok (condMem c m1 m2) p (cond c v1 v2) addr := by
  cases c <;> rfl

/-- Push `cond` into `writeU64` when both branches store to the same address. -/
theorem cond_writeU64_same_addr (c : Bool) (m1 m2 : Mem) (p v1 v2 : BitVec 64) (addr : BitVec 64) :
    cond c (writeU64 m1 p v1 addr) (writeU64 m2 p v2 addr) =
    writeU64 (condMem c m1 m2) p (cond c v1 v2) addr := by
  cases c <;> rfl

theorem cond_writeU8Bv_same_addr (c : Bool) (m1 m2 : Mem) (p : BitVec 64) (v1 v2 : BitVec 8) (addr : BitVec 64) :
    cond c (writeU8Bv m1 p v1 addr) (writeU8Bv m2 p v2 addr) =
    writeU8Bv (condMem c m1 m2) p (cond c v1 v2) addr := by
  cases c <;> rfl

/-- Peel matching `writeU64` stores on `hmem` goals into independent word-level subgoals. -/
theorem writeU64_eq_writeU64_congr {m1 m2 : Mem} {p1 p2 v1 v2 addr : BitVec 64}
    (hp : p1 = p2) (hv : v1 = v2) (hm : m1 addr = m2 addr) :
    writeU64 m1 p1 v1 addr = writeU64 m2 p2 v2 addr := by
  subst hp; subst hv
  simp [writeU64, writeU8Bv, hm]

/-- Peel matching `writeU8Bv` stores on `hmem` goals into independent byte-level subgoals. -/
theorem writeU8Bv_eq_writeU8Bv_congr {m1 m2 : Mem} {p1 p2 addr : BitVec 64} {v1 v2 : BitVec 8}
    (hp : p1 = p2) (hv : v1 = v2) (hm : m1 addr = m2 addr) :
    writeU8Bv m1 p1 v1 addr = writeU8Bv m2 p2 v2 addr := by
  subst hp; subst hv
  simp [writeU8Bv, hm]

/-- Uninterpreted-function wrapper for large 64-bit constant multipliers (e.g. FNV-1a prime
`1099511628211#64`) so `bv_decide` proves congruence via EUF without bit-blasting 64×64 multipliers. -/
def mulByConst64 (k x : BitVec 64) : BitVec 64 := x * k

theorem bv64_mul_eq_mulByConst (x k : BitVec 64) : x * k = mulByConst64 k x := rfl

theorem cond_mem_apply (c : Bool) (m1 m2 : Mem) (addr : BitVec 64) :
    cond c m1 m2 addr = cond c (m1 addr) (m2 addr) := by
  cases c <;> rfl

theorem condMem_same (c : Bool) (m : Mem) :
    condMem c m m = m := by
  funext a; cases c <;> rfl

theorem bv32_xor_self (x : BitVec 32) : x ^^^ x = 0#32 := BitVec.xor_self
theorem bv64_xor_self (x : BitVec 64) : x ^^^ x = 0#64 := BitVec.xor_self
theorem bv64_zext_zero32 : BitVec.zeroExtend 64 0#32 = 0#64 := rfl
theorem writeU8BvCond_true (m : Mem) (p : BitVec 64) (v : BitVec 8) : writeU8BvCond true m p v = writeU8Bv m p v := rfl
theorem writeU16Cond_true (m : Mem) (p : BitVec 64) (v : BitVec 16) : writeU16Cond true m p v = writeU16 m p v := rfl
theorem writeU32Cond_true (m : Mem) (p : BitVec 64) (v : BitVec 32) : writeU32Cond true m p v = writeU32 m p v := rfl
theorem writeU64Cond_true (m : Mem) (p : BitVec 64) (v : BitVec 64) : writeU64Cond true m p v = writeU64 m p v := rfl

/-! ## Fast Zero-Axiom Memory+Loop BTV Reduction & Proof Tactics (`mem_btv_reduce`, `mem_btv_prove`) -/

section MemBtvTactic
open Lean Meta Elab Tactic

private def isAllowedMemBtvStep (c : ConstantInfo) : Bool :=
  let n := c.name
  let root := n.getRoot
  if root == `BitVec || root == `Bool || root == `Fin || root == `UInt8 then false
  else if n == ``HAdd.hAdd || n == ``HSub.hSub || n == ``HMul.hMul ||
          n == ``HAnd.hAnd || n == ``HOr.hOr || n == ``HXor.hXor ||
          n == ``HShiftLeft.hShiftLeft || n == ``HShiftRight.hShiftRight ||
          n == ``Complement.complement || n == ``Neg.neg ||
          n == ``BEq.beq || n == ``bne || n == ``cond || n == ``ite ||
          n == ``X86_64MemSem.execMemLoop ||
          n == ``X86_64MemSem.execMemLoopWithPeakAux ||
          n == ``X86_64MemSem.execMemLoopWithPeak ||
          n == ``NobleMemSem.evalMemStmts ||
          n == ``NobleMemSem.evalMemForLoopAux ||
          n == ``NobleMemSem.condVals ||
          n == ``NobleMemSem.readU8 || n == ``NobleMemSem.readU8Bv ||
          n == ``NobleMemSem.readU8Zext64 || n == ``NobleMemSem.readU16 ||
          n == ``NobleMemSem.readU32 || n == ``NobleMemSem.readU64 ||
          n == ``NobleMemSem.writeU8 || n == ``NobleMemSem.writeU8Bv ||
          n == ``NobleMemSem.writeU16 || n == ``NobleMemSem.writeU32 ||
          n == ``NobleMemSem.writeU64 || n == ``NobleMemSem.writeU8Cond ||
          n == ``NobleMemSem.writeU8BvCond || n == ``NobleMemSem.writeU16Cond ||
          n == ``NobleMemSem.writeU32Cond || n == ``NobleMemSem.writeU64Cond ||
          n == ``NobleMemSem.condMem ||
          n == ``NobleMemSem.inRangeB || n == ``NobleMemSem.inRangeSpanB ||
          n == ``NobleMemSem.inAnyRangeB || n == ``NobleMemSem.inAnyRangeSpanB ||
          n == ``NobleMemSem.noWrapB || n == ``NobleMemSem.rangesDisjointB ||
          n == ``X86_64MemSem.cond_some_some || n == ``X86_64MemSem.ite_some_some ||
          n == ``X86_64MemSem.cond_same || n == ``X86_64MemSem.cond_fault_merge then false
  else true

private def normBitVecLit (e : Expr) : Expr :=
  if e.isAppOfArity ``BitVec.ofFin 2 then
    let w := e.getAppArgs[0]!
    let finE := e.getAppArgs[1]!
    if finE.isAppOfArity ``Fin.mk 3 then
      mkApp2 (mkConst ``BitVec.ofNat) w finE.getAppArgs[1]!
    else e
  else e

private def isGroundReducibleType (ty : Expr) : Bool :=
  ty.isConstOf ``Bool || ty.isConstOf ``Nat || ty.isAppOfArity ``BitVec 1

private abbrev ReduceCache := IO.Ref (Std.HashMap Expr Expr)

private partial def reduceMemTreeAux (cache : ReduceCache) (e : Expr) : MetaM Expr := do
  if e.isFVar || e.isLit || e.isBVar then
    return e
  if let some hit := (← cache.get).get? e then
    return hit
  let res ← reduceMemTreeCore cache e
  cache.modify (fun m => m.insert e res)
  return res
where
  reduceMemTreeCore (cache : ReduceCache) (e : Expr) : MetaM Expr := do
    let e := normBitVecLit e
    let fn0 := e.getAppFn
    if fn0.constName? == some ``BitVec.ofNat && e.getAppArgs.size == 2 then
      let args := e.getAppArgs
      if !args[1]!.hasFVar then
        let n' ← Meta.reduce args[1]! (explicitOnly := false) (skipTypes := true) (skipProofs := true)
        return mkApp2 fn0 args[0]! n'
      return e
    if fn0.constName? == some ``OfNat.ofNat then
      return e
    -- Ground-term fast path: evaluate closed Bool / Nat / BitVec / `findInstr` expressions directly!
    if fn0.constName? == some ``X86_64MemSem.findInstr && !e.hasFVar then
      return ← Meta.reduce e (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    if !e.hasFVar then
      let ty ← inferType e
      if isGroundReducibleType ty then
        let r ← Meta.reduce e (explicitOnly := false) (skipTypes := true) (skipProofs := true)
        return normBitVecLit r
    let e ← withCanUnfoldPred (fun _ c => pure (isAllowedMemBtvStep c)) do
      whnf e
    if let .proj sName idx sExpr := e then
      let sExpr' ← reduceMemTreeAux cache sExpr
      if sExpr' != sExpr then
        return ← reduceMemTreeAux cache (Expr.proj sName idx sExpr')
      return e
    let e := normBitVecLit e
    let fn := e.getAppFn
    if fn.constName? == some ``BitVec.ofNat && e.getAppArgs.size == 2 then
      let args := e.getAppArgs
      if !args[1]!.hasFVar then
        let n' ← Meta.reduce args[1]! (explicitOnly := false) (skipTypes := true) (skipProofs := true)
        return mkApp2 fn args[0]! n'
      return e
    if fn.constName? == some ``OfNat.ofNat then
      return e
    if fn.constName? == some ``X86_64MemSem.findInstr && !e.hasFVar then
      return ← Meta.reduce e (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    if !e.hasFVar then
      let ty ← inferType e
      if isGroundReducibleType ty then
        let r ← Meta.reduce e (explicitOnly := false) (skipTypes := true) (skipProofs := true)
        return normBitVecLit r
    let args := e.getAppArgs
    if args.isEmpty then
      return e
    -- Single-step `execMemLoop`: flatten `MemState` after EVERY instruction so `st` stays depth-1
    -- instead of building an exponential chain of nested `execMemInstr` updates!
    if fn.constName? == some ``X86_64MemSem.execMemLoop && args.size == 5 then
      let fuelE := args[0]!
      let progE := args[1]!
      let pcE := args[2]!
      let retAddrE := args[3]!
      let stE ← reduceMemTreeAux cache args[4]!
      let fuelRed ← Meta.reduce fuelE (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      if fuelRed.isConstOf ``Nat.zero || fuelRed == mkNatLit 0 then
        return mkApp (mkConst ``Option.none [0]) (mkConst ``X86_64MemSem.MemAbiPostState)
      let fPrev ← Meta.reduce (mkApp2 (mkConst ``Nat.sub) fuelRed (mkNatLit 1))
        (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      let diOpt ← Meta.reduce (mkApp2 (mkConst ``X86_64MemSem.findInstr) progE pcE)
        (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      if diOpt.isAppOfArity ``Option.none 1 then
        return mkApp (mkConst ``Option.none [0]) (mkConst ``X86_64MemSem.MemAbiPostState)
      let some diE := (if diOpt.isAppOfArity ``Option.some 2 then some diOpt.getAppArgs[1]! else none)
        | return e
      let nextPcE ← Meta.reduce (mkProj ``X86_64MemSem.DecodedMemInstr 1 diE)
        (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      let insE ← Meta.reduce (mkProj ``X86_64MemSem.DecodedMemInstr 2 diE)
        (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      let insFn := insE.getAppFn.constName?
      if insFn == some ``X86_64MemSem.X86MemInstr.ret then
        let oneStep := mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fuelRed progE pcE retAddrE stE
        let unfolded ← withCanUnfoldPred (fun _ c => pure (c.name == ``X86_64MemSem.execMemLoop || isAllowedMemBtvStep c)) do
          whnf oneStep
        return ← reduceMemTreeAux cache unfolded
      else if insFn == some ``X86_64MemSem.X86MemInstr.jmp then
        let targetE := insE.getAppArgs[0]!
        return ← reduceMemTreeAux cache (mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fPrev progE targetE retAddrE stE)
      else if insFn == some ``X86_64MemSem.X86MemInstr.jcc then
        let ccE := insE.getAppArgs[0]!
        let targetE := insE.getAppArgs[1]!
        let flagsE := mkProj ``X86_64MemSem.MemState 16 stE
        let condOpt ← reduceMemTreeAux cache (mkApp2 (mkConst ``X86_64MemSem.evalCond) ccE flagsE)
        if condOpt.isAppOfArity ``Option.none 1 then
          return mkApp (mkConst ``Option.none [0]) (mkConst ``X86_64MemSem.MemAbiPostState)
        else if condOpt.isAppOfArity ``Option.some 2 then
          let bE := condOpt.getAppArgs[1]!
          if bE.isConstOf ``Bool.true then
            return ← reduceMemTreeAux cache (mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fPrev progE targetE retAddrE stE)
          else if bE.isConstOf ``Bool.false then
            return ← reduceMemTreeAux cache (mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fPrev progE nextPcE retAddrE stE)
          else
            let tRes ← reduceMemTreeAux cache (mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fPrev progE targetE retAddrE stE)
            let eRes ← reduceMemTreeAux cache (mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fPrev progE nextPcE retAddrE stE)
            let optPost := mkApp (mkConst ``Option [0]) (mkConst ``X86_64MemSem.MemAbiPostState)
            return mkApp4 (mkConst ``cond [1]) optPost bE tRes eRes
        else
          return e
      else
        let nextOpt ← reduceMemTreeAux cache (mkApp2 (mkConst ``X86_64MemSem.execMemInstr) stE insE)
        if nextOpt.isAppOfArity ``Option.none 1 then
          return mkApp (mkConst ``Option.none [0]) (mkConst ``X86_64MemSem.MemAbiPostState)
        else if nextOpt.isAppOfArity ``Option.some 2 then
          let st' := nextOpt.getAppArgs[1]!
          return ← reduceMemTreeAux cache (mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fPrev progE nextPcE retAddrE st')
        else
          return e
    -- Single-step `NobleMemSem.evalMemStmts`: flatten `MemExecState` after EVERY statement
    -- so `st.env` stays a flat concrete cons-list and `evalMemOperand` never re-evaluates!
    if fn.constName? == some ``NobleMemSem.evalMemStmts && args.size == 2 then
      let stE ← reduceMemTreeAux cache args[0]!
      let stmtsE ← withCanUnfoldPred (fun _ c => pure (isAllowedMemBtvStep c)) do
        whnf args[1]!
      if stmtsE.isAppOfArity ``List.nil 1 then
        return stE
      else if stmtsE.isAppOfArity ``List.cons 3 then
        let sArgs := stmtsE.getAppArgs
        let st1 ← reduceMemTreeAux cache (mkApp2 (mkConst ``NobleMemSem.evalMemStmt) stE sArgs[1]!)
        return ← reduceMemTreeAux cache (mkApp2 fn st1 sArgs[2]!)
      else
        return mkApp2 fn stE stmtsE
    -- Single-step `NobleMemSem.evalMemForLoopAux`: check `active := BitVec.slt idx bound` FIRST
    -- and drop unused unroll iterations immediately without evaluating `step`!
    if fn.constName? == some ``NobleMemSem.evalMemForLoopAux && args.size == 6 then
      let stepE := args[0]!
      let boundE ← reduceMemTreeAux cache args[1]!
      let idxE ← Meta.reduce args[2]! (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      let accValsE ← reduceMemTreeAux cache args[3]!
      let memE ← reduceMemTreeAux cache args[4]!
      let remE ← Meta.reduce args[5]! (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
      let listBv64 := mkApp (mkConst ``List [0]) bv64
      let memTy := mkConst ``NobleMemSem.Mem
      let curPair := mkApp4 (mkConst ``Prod.mk [0, 0]) listBv64 memTy accValsE memE
      if remE.isConstOf ``Nat.zero || remE == mkNatLit 0 then
        return curPair
      let remPrev ← Meta.reduce (mkApp2 (mkConst ``Nat.sub) remE (mkNatLit 1))
        (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      let iBv := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) idxE
      let activeE ← reduceMemTreeAux cache (mkApp3 (mkConst ``BitVec.slt) (mkNatLit 64) iBv boundE)
      if activeE.isConstOf ``Bool.false then
        return curPair
      let nextPair ← reduceMemTreeAux cache (mkApp2 stepE iBv curPair)
      let nextAcc ← reduceMemTreeAux cache (mkProj ``Prod 0 nextPair)
      let nextMem ← reduceMemTreeAux cache (mkProj ``Prod 1 nextPair)
      let nextIdx ← Meta.reduce (mkApp2 (mkConst ``Nat.add) idxE (mkNatLit 1))
        (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      let recCall := mkApp6 fn stepE boundE nextIdx nextAcc nextMem remPrev
      if activeE.isConstOf ``Bool.true then
        return ← reduceMemTreeAux cache recCall
      else
        let recRes ← reduceMemTreeAux cache recCall
        let prodTy := mkApp2 (mkConst ``Prod [0, 0]) listBv64 memTy
        return mkApp4 (mkConst ``cond [1]) prodTy activeE recRes curPair
    -- Short-circuit `NobleMemSem.condVals c tvs evs`: reduce `c` first, then unfold `condVals`
    -- lazily so `cond true t e` / `cond false t e` drops dead branch thunks without evaluating them!
    if fn.constName? == some ``NobleMemSem.condVals && args.size == 3 then
      let c' ← reduceMemTreeAux cache args[0]!
      let unfolded ← withCanUnfoldPred (fun _ c => pure (c.name == ``NobleMemSem.condVals || isAllowedMemBtvStep c)) do
        whnf (mkApp3 fn c' args[1]! args[2]!)
      return ← reduceMemTreeAux cache unfolded
    -- Short-circuit `if b then t else e` (`ite (b = true) t e`, e.g. `sub/add $N, %rsp`)
    if fn.constName? == some ``ite && args.size == 5 && args[1]!.isAppOfArity ``Eq 3 then
      let eqArgs := args[1]!.getAppArgs
      if eqArgs[0]!.isConstOf ``Bool && eqArgs[2]!.isConstOf ``Bool.true then
        let b' ← reduceMemTreeAux cache eqArgs[1]!
        if b'.isConstOf ``Bool.true then
          return ← reduceMemTreeAux cache args[3]!
        else if b'.isConstOf ``Bool.false then
          return ← reduceMemTreeAux cache args[4]!
    -- Short-circuit `cond c t e` by reducing `c` first; drop dead branch immediately!
    if fn.constName? == some ``cond && args.size == 4 then
      let c' ← reduceMemTreeAux cache args[1]!
      if c'.isConstOf ``Bool.true then
        return ← reduceMemTreeAux cache args[2]!
      else if c'.isConstOf ``Bool.false then
        return ← reduceMemTreeAux cache args[3]!
      else
        let t' ← reduceMemTreeAux cache args[2]!
        let e' ← reduceMemTreeAux cache args[3]!
        return mkAppN fn #[args[0]!, c', t', e']
    -- Reduce `Prod.fst` / `Prod.snd` on concrete `Prod.mk` or `cond`
    if (fn.constName? == some ``Prod.fst || fn.constName? == some ``Prod.snd) && args.size == 3 then
      let p' ← reduceMemTreeAux cache args[2]!
      if p' != args[2]! then
        return ← reduceMemTreeAux cache (mkApp3 fn args[0]! args[1]! p')
      return e
    -- Short-circuit `NobleMemSem.condMem c mT mE` ONLY when `c` is concrete (definitional)!
    if fn.constName? == some ``NobleMemSem.condMem && args.size == 3 then
      let c' ← reduceMemTreeAux cache args[0]!
      if c'.isConstOf ``Bool.true then
        return ← reduceMemTreeAux cache args[1]!
      else if c'.isConstOf ``Bool.false then
        return ← reduceMemTreeAux cache args[2]!
      else
        let t' ← reduceMemTreeAux cache args[1]!
        let e' ← reduceMemTreeAux cache args[2]!
        return mkApp3 fn c' t' e'
    -- Purely definitional left-argument `Bool.or` / `Bool.and` / `Bool.not` shortcuts!
    if fn.constName? == some ``Bool.or && args.size == 2 then
      let a' ← reduceMemTreeAux cache args[0]!
      if a'.isConstOf ``Bool.true then return a'
      let b' ← reduceMemTreeAux cache args[1]!
      if a'.isConstOf ``Bool.false then return b'
      return mkApp2 fn a' b'
    if fn.constName? == some ``Bool.and && args.size == 2 then
      let a' ← reduceMemTreeAux cache args[0]!
      if a'.isConstOf ``Bool.false then return a'
      let b' ← reduceMemTreeAux cache args[1]!
      if a'.isConstOf ``Bool.true then return b'
      return mkApp2 fn a' b'
    if fn.constName? == some ``Bool.not && args.size == 1 then
      let a' ← reduceMemTreeAux cache args[0]!
      if a'.isConstOf ``Bool.true then return mkConst ``Bool.false
      if a'.isConstOf ``Bool.false then return mkConst ``Bool.true
      return mkApp fn a'
    -- Definitional `inAnyRangeSpanB` unfolding on concrete list constructors
    if fn.constName? == some ``NobleMemSem.inAnyRangeSpanB && args.size == 3 then
      let ranges' ← reduceMemTreeAux cache args[2]!
      if ranges'.isAppOfArity ``List.nil 1 then
        return mkConst ``Bool.false
      else if ranges'.isAppOfArity ``List.cons 3 then
        let rArgs := ranges'.getAppArgs
        let addr' ← reduceMemTreeAux cache args[0]!
        let w' ← reduceMemTreeAux cache args[1]!
        let headCheck ← reduceMemTreeAux cache (mkApp3 (mkConst ``NobleMemSem.inRangeSpanB) addr' w' rArgs[1]!)
        let tailCheck ← reduceMemTreeAux cache (mkApp3 fn addr' w' rArgs[2]!)
        return ← reduceMemTreeAux cache (mkApp2 (mkConst ``Bool.or) headCheck tailCheck)
    -- Re-dispatch Lean matchers after reducing discriminants
    if let some fnName := fn.constName? then
      if let some info ← getMatcherInfo? fnName then
        let mut newArgs := args
        let mut changed := false
        let firstDiscr := info.numParams + 1
        let lastDiscr := firstDiscr + info.numDiscrs
        for i in [firstDiscr : Nat.min lastDiscr args.size] do
          let d := args[i]!
          let d' ← reduceMemTreeAux cache d
          if d' != d then
            newArgs := newArgs.set! i d'
            changed := true
        if changed then
          return ← reduceMemTreeAux cache (mkAppN fn newArgs)
    let mut newArgs := args
    let mut changed := false
    for i in [:args.size] do
      let arg := args[i]!
      let argTy ← inferType arg
      if !(← isProp argTy) && !argTy.isSort && !(← isClass? argTy).isSome then
        let arg' ← reduceMemTreeAux cache arg
        if arg' != arg then
          newArgs := newArgs.set! i arg'
          changed := true
    let res := if changed then mkAppN fn newArgs else e
    if changed && !res.hasFVar then
      let ty ← inferType res
      if isGroundReducibleType ty then
        let r ← Meta.reduce res (explicitOnly := false) (skipTypes := true) (skipProofs := true)
        return normBitVecLit r
    return res

private def reduceMemTree (e : Expr) : MetaM Expr := do
  let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
  reduceMemTreeAux cache e

def X86MemInstr.isBranchOrRet : X86MemInstr → Bool
  | .ret | .jmp _ | .jcc _ _ => true
  | _ => false

theorem execX86MemAbi_eq_loop (bytes : List UInt8) (prog : List DecodedMemInstr)
    (writable : List MemRange) (fuel : Nat) (init : MemAbiInitState) (st0 : MemState)
    (hdec : decodeProgram bytes = some prog)
    (hst0 : initMemStateFromAbi writable init = st0) :
    execX86MemAbi bytes writable fuel init = execMemLoop fuel prog 0 init.retAddr st0 := by
  unfold execX86MemAbi
  rw [hdec]
  simp only [execDecodedMemAbi, hst0]

theorem execMemLoop_step_eq (f : Nat) (prog : List DecodedMemInstr) (pc nextPc : Nat)
    (retAddr : BitVec 64) (st st' : MemState) (ins : X86MemInstr)
    (hfind : findInstr prog pc = some ⟨pc, nextPc, ins⟩)
    (hnb : ins.isBranchOrRet = false)
    (hstep : execMemInstr st ins = some st') :
    execMemLoop (f + 1) prog pc retAddr st = execMemLoop f prog nextPc retAddr st' := by
  conv => lhs; unfold execMemLoop
  rw [hfind]
  cases ins <;> simp only [X86MemInstr.isBranchOrRet, Bool.true_eq_false] at hnb <;>
    simp only [hstep]

theorem execMemLoop_jmp_eq (f : Nat) (prog : List DecodedMemInstr) (pc nextPc target : Nat)
    (retAddr : BitVec 64) (st : MemState)
    (hfind : findInstr prog pc = some ⟨pc, nextPc, .jmp target⟩) :
    execMemLoop (f + 1) prog pc retAddr st = execMemLoop f prog target retAddr st := by
  conv => lhs; unfold execMemLoop
  rw [hfind]

theorem execMemLoop_jcc_true_eq (f : Nat) (prog : List DecodedMemInstr) (pc nextPc target : Nat)
    (retAddr : BitVec 64) (st : MemState) (cc : CondCode)
    (hfind : findInstr prog pc = some ⟨pc, nextPc, .jcc cc target⟩)
    (hcond : evalCond cc st.flags = some true) :
    execMemLoop (f + 1) prog pc retAddr st = execMemLoop f prog target retAddr st := by
  conv => lhs; unfold execMemLoop
  rw [hfind]
  dsimp only
  rw [hcond]
  rfl

theorem execMemLoop_jcc_false_eq (f : Nat) (prog : List DecodedMemInstr) (pc nextPc target : Nat)
    (retAddr : BitVec 64) (st : MemState) (cc : CondCode)
    (hfind : findInstr prog pc = some ⟨pc, nextPc, .jcc cc target⟩)
    (hcond : evalCond cc st.flags = some false) :
    execMemLoop (f + 1) prog pc retAddr st = execMemLoop f prog nextPc retAddr st := by
  conv => lhs; unfold execMemLoop
  rw [hfind]
  dsimp only
  rw [hcond]
  rfl

theorem execMemLoop_jcc_sym_eq (f : Nat) (prog : List DecodedMemInstr) (pc nextPc target : Nat)
    (retAddr : BitVec 64) (st : MemState) (cc : CondCode) (b : Bool)
    (tRes eRes : Option MemAbiPostState)
    (hfind : findInstr prog pc = some ⟨pc, nextPc, .jcc cc target⟩)
    (hcond : evalCond cc st.flags = some b)
    (ht : execMemLoop f prog target retAddr st = tRes)
    (he : execMemLoop f prog nextPc retAddr st = eRes) :
    execMemLoop (f + 1) prog pc retAddr st = cond b tRes eRes := by
  conv => lhs; unfold execMemLoop
  rw [hfind]
  dsimp only
  rw [hcond, ht, he]

theorem execMemLoop_ret_eq (f : Nat) (prog : List DecodedMemInstr) (pc nextPc : Nat)
    (retAddr : BitVec 64) (st : MemState) (res : Option MemAbiPostState)
    (hfind : findInstr prog pc = some ⟨pc, nextPc, .ret⟩)
    (hres : (match st.rspDirty, st.stack, st.stackAlloc with
      | false, [], 0 =>
          cond st.fault none (some {
            rax := st.rax, rbx := st.rbx, rbp := st.rbp, r12 := st.r12,
            r13 := st.r13, r14 := st.r14, r15 := st.r15,
            rsp := st.rsp + 8#64, retPc := retAddr, flags := st.flags, mem := st.mem })
      | _, _, _ => none) = res) :
    execMemLoop (f + 1) prog pc retAddr st = res := by
  conv => lhs; unfold execMemLoop
  rw [hfind]
  exact hres

theorem cond_congr_branches {α : Type u} (b : Bool) {t1 t2 e1 e2 : α}
    (ht : t1 = t2) (he : e1 = e2) : cond b t1 e1 = cond b t2 e2 := by
  rw [ht, he]

private def mkStepTrans (ty a b c pf2 : Expr) : Expr :=
  let eqReflB := mkApp2 (mkConst ``Eq.refl [1]) ty b
  mkApp6 (mkConst ``Eq.trans [1]) ty a b c eqReflB pf2

private partial def proveExecMemLoop (cache : ReduceCache)
    (fuelE progE progVal pcE retAddrE stE : Expr) : MetaM (Expr × Expr) := do
  let optPost := mkApp (mkConst ``Option [0]) (mkConst ``X86_64MemSem.MemAbiPostState)
  let optDi := mkApp (mkConst ``Option [0]) (mkConst ``X86_64MemSem.DecodedMemInstr)
  let optSt := mkApp (mkConst ``Option [0]) (mkConst ``X86_64MemSem.MemState)
  let optBool := mkApp (mkConst ``Option [0]) (mkConst ``Bool)
  let boolTy := mkConst ``Bool
  let lhs := mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fuelE progE pcE retAddrE stE
  let fuelRed ← Meta.reduce fuelE (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  if fuelRed.isConstOf ``Nat.zero || fuelRed == mkNatLit 0 then
    let res := mkApp (mkConst ``Option.none [0]) (mkConst ``X86_64MemSem.MemAbiPostState)
    return (res, mkApp2 (mkConst ``Eq.refl [1]) optPost res)
  let fPrev ← Meta.reduce (mkApp2 (mkConst ``Nat.sub) fuelRed (mkNatLit 1))
    (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  let diOpt ← Meta.reduce (mkApp2 (mkConst ``X86_64MemSem.findInstr) progVal pcE)
    (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  if diOpt.isAppOfArity ``Option.none 1 then
    let res := mkApp (mkConst ``Option.none [0]) (mkConst ``X86_64MemSem.MemAbiPostState)
    return (res, mkApp2 (mkConst ``Eq.refl [1]) optPost res)
  let some diE := (if diOpt.isAppOfArity ``Option.some 2 then some diOpt.getAppArgs[1]! else none)
    | return (lhs, mkApp2 (mkConst ``Eq.refl [1]) optPost lhs)
  let nextPcE ← Meta.reduce (mkProj ``X86_64MemSem.DecodedMemInstr 1 diE)
    (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  let insE ← Meta.reduce (mkProj ``X86_64MemSem.DecodedMemInstr 2 diE)
    (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  let diCtor := mkApp3 (mkConst ``X86_64MemSem.DecodedMemInstr.mk) pcE nextPcE insE
  let hfind := mkApp2 (mkConst ``Eq.refl [1]) optDi (mkApp2 (mkConst ``Option.some [0]) (mkConst ``X86_64MemSem.DecodedMemInstr) diCtor)
  let insFn := insE.getAppFn.constName?
  if insFn == some ``X86_64MemSem.X86MemInstr.ret then
    let oneStep := mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fuelRed progVal pcE retAddrE stE
    let unfolded ← withCanUnfoldPred (fun _ c => pure (c.name == ``X86_64MemSem.execMemLoop || isAllowedMemBtvStep c)) do
      whnf oneStep
    let res ← reduceMemTreeAux cache unfolded
    let hres := mkApp2 (mkConst ``Eq.refl [1]) optPost res
    let pf := mkAppN (mkConst ``X86_64MemSem.execMemLoop_ret_eq) #[fPrev, progE, pcE, nextPcE, retAddrE, stE, res, hfind, hres]
    return (res, pf)
  else if insFn == some ``X86_64MemSem.X86MemInstr.jmp then
    let targetE := insE.getAppArgs[0]!
    let mid := mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fPrev progE targetE retAddrE stE
    let pf1 := mkAppN (mkConst ``X86_64MemSem.execMemLoop_jmp_eq) #[fPrev, progE, pcE, nextPcE, targetE, retAddrE, stE, hfind]
    let (res, pfRec) ← proveExecMemLoop cache fPrev progE progVal targetE retAddrE stE
    return (res, mkApp6 (mkConst ``Eq.trans [1]) optPost lhs mid res pf1 pfRec)
  else if insFn == some ``X86_64MemSem.X86MemInstr.jcc then
    let ccE := insE.getAppArgs[0]!
    let targetE := insE.getAppArgs[1]!
    let flagsE := mkProj ``X86_64MemSem.MemState 16 stE
    let condOpt ← reduceMemTreeAux cache (mkApp2 (mkConst ``X86_64MemSem.evalCond) ccE flagsE)
    if condOpt.isAppOfArity ``Option.none 1 then
      let res := mkApp (mkConst ``Option.none [0]) (mkConst ``X86_64MemSem.MemAbiPostState)
      return (res, mkApp2 (mkConst ``Eq.refl [1]) optPost res)
    else if condOpt.isAppOfArity ``Option.some 2 then
      let bE := condOpt.getAppArgs[1]!
      let hcond := mkApp2 (mkConst ``Eq.refl [1]) optBool (mkApp2 (mkConst ``Option.some [0]) boolTy bE)
      if bE.isConstOf ``Bool.true then
        let mid := mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fPrev progE targetE retAddrE stE
        let pf1 := mkAppN (mkConst ``X86_64MemSem.execMemLoop_jcc_true_eq)
          #[fPrev, progE, pcE, nextPcE, targetE, retAddrE, stE, ccE, hfind, hcond]
        let (res, pfRec) ← proveExecMemLoop cache fPrev progE progVal targetE retAddrE stE
        return (res, mkApp6 (mkConst ``Eq.trans [1]) optPost lhs mid res pf1 pfRec)
      else if bE.isConstOf ``Bool.false then
        let mid := mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fPrev progE nextPcE retAddrE stE
        let pf1 := mkAppN (mkConst ``X86_64MemSem.execMemLoop_jcc_false_eq)
          #[fPrev, progE, pcE, nextPcE, targetE, retAddrE, stE, ccE, hfind, hcond]
        let (res, pfRec) ← proveExecMemLoop cache fPrev progE progVal nextPcE retAddrE stE
        return (res, mkApp6 (mkConst ``Eq.trans [1]) optPost lhs mid res pf1 pfRec)
      else
        let (tRes, pfT) ← proveExecMemLoop cache fPrev progE progVal targetE retAddrE stE
        let (eRes, pfE) ← proveExecMemLoop cache fPrev progE progVal nextPcE retAddrE stE
        let res := mkApp4 (mkConst ``cond [1]) optPost bE tRes eRes
        let pf := mkAppN (mkConst ``X86_64MemSem.execMemLoop_jcc_sym_eq)
          #[fPrev, progE, pcE, nextPcE, targetE, retAddrE, stE, ccE, bE, tRes, eRes, hfind, hcond, pfT, pfE]
        return (res, pf)
    else
      return (lhs, mkApp2 (mkConst ``Eq.refl [1]) optPost lhs)
  else
    let nextOpt ← reduceMemTreeAux cache (mkApp2 (mkConst ``X86_64MemSem.execMemInstr) stE insE)
    if nextOpt.isAppOfArity ``Option.none 1 then
      let res := mkApp (mkConst ``Option.none [0]) (mkConst ``X86_64MemSem.MemAbiPostState)
      return (res, mkApp2 (mkConst ``Eq.refl [1]) optPost res)
    else if nextOpt.isAppOfArity ``Option.some 2 then
      let st' := nextOpt.getAppArgs[1]!
      let mid := mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fPrev progE nextPcE retAddrE st'
      let hnb := mkApp2 (mkConst ``Eq.refl [1]) boolTy (mkConst ``Bool.false)
      let hstep := mkApp2 (mkConst ``Eq.refl [1]) optSt (mkApp2 (mkConst ``Option.some [0]) (mkConst ``X86_64MemSem.MemState) st')
      let pf1 := mkAppN (mkConst ``X86_64MemSem.execMemLoop_step_eq)
        #[fPrev, progE, pcE, nextPcE, retAddrE, stE, st', insE, hfind, hnb, hstep]
      let (res, pfRec) ← proveExecMemLoop cache fPrev progE progVal nextPcE retAddrE st'
      return (res, mkApp6 (mkConst ``Eq.trans [1]) optPost lhs mid res pf1 pfRec)
    else
      return (lhs, mkApp2 (mkConst ``Eq.refl [1]) optPost lhs)

private def proveExecMemAbi (bytesE writableE fuelE initE : Expr) : MetaM (Expr × Expr) := do
  withOptions (fun o => o.set `maxRecDepth 8192) do
    let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
    let optPost := mkApp (mkConst ``Option [0]) (mkConst ``X86_64MemSem.MemAbiPostState)
    let optProg := mkApp (mkConst ``Option [0]) (mkApp (mkConst ``List [0]) (mkConst ``X86_64MemSem.DecodedMemInstr))
    let progTy := mkApp (mkConst ``List [0]) (mkConst ``X86_64MemSem.DecodedMemInstr)
    let stTy := mkConst ``X86_64MemSem.MemState
    let lhs := mkApp4 (mkConst ``X86_64MemSem.execX86MemAbi) bytesE writableE fuelE initE
    let decCall := mkApp (mkConst ``X86_64MemSem.decodeProgram) bytesE
    let decVal ← Meta.reduce decCall (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    if decVal.isAppOfArity ``Option.some 2 then
      let progVal := decVal.getAppArgs[1]!
      let st0E ← reduceMemTreeAux cache (mkApp2 (mkConst ``X86_64MemSem.initMemStateFromAbi) writableE initE)
      let retAddrE ← reduceMemTreeAux cache (mkProj ``X86_64MemSem.MemAbiInitState 16 initE)
      withLetDecl `prog progTy progVal fun progFVar => do
        let mid := mkApp5 (mkConst ``X86_64MemSem.execMemLoop) fuelE progFVar (mkNatLit 0) retAddrE st0E
        let hdec := mkApp2 (mkConst ``Eq.refl [1]) optProg
          (mkApp2 (mkConst ``Option.some [0]) progTy progFVar)
        let hst0 := mkApp2 (mkConst ``Eq.refl [1]) stTy st0E
        let pf1 := mkAppN (mkConst ``X86_64MemSem.execX86MemAbi_eq_loop)
          #[bytesE, progFVar, writableE, fuelE, initE, st0E, hdec, hst0]
        let (res, pfLoop) ← proveExecMemLoop cache fuelE progFVar progVal (mkNatLit 0) retAddrE st0E
        let pfBody := mkApp6 (mkConst ``Eq.trans [1]) optPost lhs mid res pf1 pfLoop
        let pfLet ← mkLetFVars #[progFVar] pfBody
        return (res, pfLet)
    else
      let res := mkApp (mkConst ``Option.none [0]) (mkConst ``X86_64MemSem.MemAbiPostState)
      return (res, mkApp2 (mkConst ``Eq.refl [1]) optPost res)

theorem execX86MemAbiWithStack_eq_loop (bytes : List UInt8) (prog : List DecodedMemInstr)
    (writable : List MemRange) (fuel : Nat) (stackMem0 : Mem) (init : MemAbiInitState)
    (st0 : MemState)
    (hdec : decodeProgram bytes = some prog)
    (hst0 : initMemStateFromAbiWithStack writable stackMem0 init = st0) :
    execX86MemAbiWithStack bytes writable fuel stackMem0 init =
      execMemLoopWithPeakAux fuel prog 0 init.retAddr st0 0 := by
  unfold execX86MemAbiWithStack
  rw [hdec]
  simp only [execDecodedMemAbiWithStack, execMemLoopWithPeak, hst0]
  have hcur : curStackBytes st0 = 0 := by
    rw [← hst0]
    rfl
  rw [hcur]

theorem execMemLoopWithPeakAux_step_eq (f : Nat) (prog : List DecodedMemInstr) (pc nextPc : Nat)
    (retAddr : BitVec 64) (st st' : MemState) (ins : X86MemInstr) (curPeak nextPeak : Nat)
    (hfind : findInstr prog pc = some ⟨pc, nextPc, ins⟩)
    (hnb : ins.isBranchOrRet = false)
    (hstep : execMemInstr st ins = some st')
    (hpeak : Nat.max curPeak (curStackBytes st') = nextPeak) :
    execMemLoopWithPeakAux (f + 1) prog pc retAddr st curPeak =
      execMemLoopWithPeakAux f prog nextPc retAddr st' nextPeak := by
  conv => lhs; unfold execMemLoopWithPeakAux
  rw [hfind]
  cases ins <;> simp only [X86MemInstr.isBranchOrRet, Bool.true_eq_false] at hnb <;>
    simp only [hstep, hpeak]

theorem execMemLoopWithPeakAux_jmp_eq (f : Nat) (prog : List DecodedMemInstr)
    (pc nextPc target : Nat) (retAddr : BitVec 64) (st : MemState) (curPeak : Nat)
    (hfind : findInstr prog pc = some ⟨pc, nextPc, .jmp target⟩) :
    execMemLoopWithPeakAux (f + 1) prog pc retAddr st curPeak =
      execMemLoopWithPeakAux f prog target retAddr st curPeak := by
  conv => lhs; unfold execMemLoopWithPeakAux
  rw [hfind]

theorem execMemLoopWithPeakAux_jcc_true_eq (f : Nat) (prog : List DecodedMemInstr)
    (pc nextPc target : Nat) (retAddr : BitVec 64) (st : MemState) (curPeak : Nat)
    (cc : CondCode)
    (hfind : findInstr prog pc = some ⟨pc, nextPc, .jcc cc target⟩)
    (hcond : evalCond cc st.flags = some true) :
    execMemLoopWithPeakAux (f + 1) prog pc retAddr st curPeak =
      execMemLoopWithPeakAux f prog target retAddr st curPeak := by
  conv => lhs; unfold execMemLoopWithPeakAux
  rw [hfind]
  dsimp only
  rw [hcond]
  rfl

theorem execMemLoopWithPeakAux_jcc_false_eq (f : Nat) (prog : List DecodedMemInstr)
    (pc nextPc target : Nat) (retAddr : BitVec 64) (st : MemState) (curPeak : Nat)
    (cc : CondCode)
    (hfind : findInstr prog pc = some ⟨pc, nextPc, .jcc cc target⟩)
    (hcond : evalCond cc st.flags = some false) :
    execMemLoopWithPeakAux (f + 1) prog pc retAddr st curPeak =
      execMemLoopWithPeakAux f prog nextPc retAddr st curPeak := by
  conv => lhs; unfold execMemLoopWithPeakAux
  rw [hfind]
  dsimp only
  rw [hcond]
  rfl

theorem execMemLoopWithPeakAux_jcc_sym_eq (f : Nat) (prog : List DecodedMemInstr)
    (pc nextPc target : Nat) (retAddr : BitVec 64) (st : MemState) (curPeak : Nat)
    (cc : CondCode) (b : Bool) (tRes eRes : Option (MemAbiPostState × Nat))
    (hfind : findInstr prog pc = some ⟨pc, nextPc, .jcc cc target⟩)
    (hcond : evalCond cc st.flags = some b)
    (ht : execMemLoopWithPeakAux f prog target retAddr st curPeak = tRes)
    (he : execMemLoopWithPeakAux f prog nextPc retAddr st curPeak = eRes) :
    execMemLoopWithPeakAux (f + 1) prog pc retAddr st curPeak = cond b tRes eRes := by
  conv => lhs; unfold execMemLoopWithPeakAux
  rw [hfind]
  dsimp only
  rw [hcond, ht, he]

theorem execMemLoopWithPeakAux_ret_eq (f : Nat) (prog : List DecodedMemInstr)
    (pc nextPc : Nat) (retAddr : BitVec 64) (st : MemState) (curPeak : Nat)
    (res : Option (MemAbiPostState × Nat))
    (hfind : findInstr prog pc = some ⟨pc, nextPc, .ret⟩)
    (hres : (match st.rspDirty, st.stack, st.stackAlloc with
      | false, [], 0 =>
          cond st.fault none (some ({
            rax := st.rax, rbx := st.rbx, rbp := st.rbp, r12 := st.r12,
            r13 := st.r13, r14 := st.r14, r15 := st.r15,
            rsp := st.rsp + 8#64, retPc := retAddr, flags := st.flags, mem := st.mem }, curPeak))
      | _, _, _ => none) = res) :
    execMemLoopWithPeakAux (f + 1) prog pc retAddr st curPeak = res := by
  conv => lhs; unfold execMemLoopWithPeakAux
  rw [hfind]
  exact hres

private partial def listLengthLit? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``List.nil 1 then some 0
  else if e.isAppOfArity ``List.cons 3 then
    (listLengthLit? e.getAppArgs[2]!).map (· + 1)
  else none

private def evalNextPeak? (curPeakE stE : Expr) : MetaM Expr := do
  let curOpt ← match curPeakE.rawNatLit? with
    | some n => pure (some n)
    | none => getNatValue? curPeakE
  if let some curN := curOpt then
    if stE.isAppOfArity ``X86_64MemSem.MemState.mk 26 then
      let sArgs := stE.getAppArgs
      let allocOpt ← match sArgs[20]!.rawNatLit? with
        | some n => pure (some n)
        | none => getNatValue? sArgs[20]!
      if let (some allocN, some stackLen) := (allocOpt, listLengthLit? sArgs[21]!) then
        return mkNatLit (Nat.max curN (stackLen * 8 + allocN))
  return mkApp2 (mkConst ``Nat.max) curPeakE (mkApp (mkConst ``X86_64MemSem.curStackBytes) stE)

private partial def proveExecMemLoopWithPeak (cache : ReduceCache)
    (fuelE progE progVal pcE retAddrE stE curPeakE : Expr) : MetaM (Expr × Expr) := do
  let postNatTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``X86_64MemSem.MemAbiPostState) (mkConst ``Nat)
  let optPostNat := mkApp (mkConst ``Option [0]) postNatTy
  let optDi := mkApp (mkConst ``Option [0]) (mkConst ``X86_64MemSem.DecodedMemInstr)
  let optSt := mkApp (mkConst ``Option [0]) (mkConst ``X86_64MemSem.MemState)
  let optBool := mkApp (mkConst ``Option [0]) (mkConst ``Bool)
  let boolTy := mkConst ``Bool
  let natTy := mkConst ``Nat
  let lhs := mkApp6 (mkConst ``X86_64MemSem.execMemLoopWithPeakAux) fuelE progE pcE retAddrE stE curPeakE
  let fuelRed ← Meta.reduce fuelE (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  if fuelRed.isConstOf ``Nat.zero || fuelRed == mkNatLit 0 then
    let res := mkApp (mkConst ``Option.none [0]) postNatTy
    return (res, mkApp2 (mkConst ``Eq.refl [1]) optPostNat res)
  let fPrev ← Meta.reduce (mkApp2 (mkConst ``Nat.sub) fuelRed (mkNatLit 1))
    (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  let diOpt ← Meta.reduce (mkApp2 (mkConst ``X86_64MemSem.findInstr) progVal pcE)
    (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  if diOpt.isAppOfArity ``Option.none 1 then
    let res := mkApp (mkConst ``Option.none [0]) postNatTy
    return (res, mkApp2 (mkConst ``Eq.refl [1]) optPostNat res)
  let some diE := (if diOpt.isAppOfArity ``Option.some 2 then some diOpt.getAppArgs[1]! else none)
    | return (lhs, mkApp2 (mkConst ``Eq.refl [1]) optPostNat lhs)
  let nextPcE ← Meta.reduce (mkProj ``X86_64MemSem.DecodedMemInstr 1 diE)
    (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  let insE ← Meta.reduce (mkProj ``X86_64MemSem.DecodedMemInstr 2 diE)
    (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  let diCtor := mkApp3 (mkConst ``X86_64MemSem.DecodedMemInstr.mk) pcE nextPcE insE
  let hfind := mkApp2 (mkConst ``Eq.refl [1]) optDi
    (mkApp2 (mkConst ``Option.some [0]) (mkConst ``X86_64MemSem.DecodedMemInstr) diCtor)
  let insFn := insE.getAppFn.constName?
  if insFn == some ``X86_64MemSem.X86MemInstr.ret then
    let oneStep := mkApp6 (mkConst ``X86_64MemSem.execMemLoopWithPeakAux) fuelRed progVal pcE retAddrE stE curPeakE
    let unfolded ← withCanUnfoldPred (fun _ c => pure (c.name == ``X86_64MemSem.execMemLoopWithPeakAux || isAllowedMemBtvStep c)) do
      whnf oneStep
    let res ← reduceMemTreeAux cache unfolded
    let hres := mkApp2 (mkConst ``Eq.refl [1]) optPostNat res
    let pf := mkAppN (mkConst ``X86_64MemSem.execMemLoopWithPeakAux_ret_eq)
      #[fPrev, progE, pcE, nextPcE, retAddrE, stE, curPeakE, res, hfind, hres]
    return (res, pf)
  else if insFn == some ``X86_64MemSem.X86MemInstr.jmp then
    let targetE := insE.getAppArgs[0]!
    let mid := mkApp6 (mkConst ``X86_64MemSem.execMemLoopWithPeakAux) fPrev progE targetE retAddrE stE curPeakE
    let pf1 := mkAppN (mkConst ``X86_64MemSem.execMemLoopWithPeakAux_jmp_eq)
      #[fPrev, progE, pcE, nextPcE, targetE, retAddrE, stE, curPeakE, hfind]
    let (res, pfRec) ← proveExecMemLoopWithPeak cache fPrev progE progVal targetE retAddrE stE curPeakE
    return (res, mkApp6 (mkConst ``Eq.trans [1]) optPostNat lhs mid res pf1 pfRec)
  else if insFn == some ``X86_64MemSem.X86MemInstr.jcc then
    let ccE := insE.getAppArgs[0]!
    let targetE := insE.getAppArgs[1]!
    let flagsE := mkProj ``X86_64MemSem.MemState 16 stE
    let condOpt ← reduceMemTreeAux cache (mkApp2 (mkConst ``X86_64MemSem.evalCond) ccE flagsE)
    if condOpt.isAppOfArity ``Option.none 1 then
      let res := mkApp (mkConst ``Option.none [0]) postNatTy
      return (res, mkApp2 (mkConst ``Eq.refl [1]) optPostNat res)
    else if condOpt.isAppOfArity ``Option.some 2 then
      let bE := condOpt.getAppArgs[1]!
      let hcond := mkApp2 (mkConst ``Eq.refl [1]) optBool (mkApp2 (mkConst ``Option.some [0]) boolTy bE)
      if bE.isConstOf ``Bool.true then
        let mid := mkApp6 (mkConst ``X86_64MemSem.execMemLoopWithPeakAux) fPrev progE targetE retAddrE stE curPeakE
        let pf1 := mkAppN (mkConst ``X86_64MemSem.execMemLoopWithPeakAux_jcc_true_eq)
          #[fPrev, progE, pcE, nextPcE, targetE, retAddrE, stE, curPeakE, ccE, hfind, hcond]
        let (res, pfRec) ← proveExecMemLoopWithPeak cache fPrev progE progVal targetE retAddrE stE curPeakE
        return (res, mkApp6 (mkConst ``Eq.trans [1]) optPostNat lhs mid res pf1 pfRec)
      else if bE.isConstOf ``Bool.false then
        let mid := mkApp6 (mkConst ``X86_64MemSem.execMemLoopWithPeakAux) fPrev progE nextPcE retAddrE stE curPeakE
        let pf1 := mkAppN (mkConst ``X86_64MemSem.execMemLoopWithPeakAux_jcc_false_eq)
          #[fPrev, progE, pcE, nextPcE, targetE, retAddrE, stE, curPeakE, ccE, hfind, hcond]
        let (res, pfRec) ← proveExecMemLoopWithPeak cache fPrev progE progVal nextPcE retAddrE stE curPeakE
        return (res, mkApp6 (mkConst ``Eq.trans [1]) optPostNat lhs mid res pf1 pfRec)
      else
        let (tRes, pfT) ← proveExecMemLoopWithPeak cache fPrev progE progVal targetE retAddrE stE curPeakE
        let (eRes, pfE) ← proveExecMemLoopWithPeak cache fPrev progE progVal nextPcE retAddrE stE curPeakE
        let res := mkApp4 (mkConst ``cond [1]) optPostNat bE tRes eRes
        let pf := mkAppN (mkConst ``X86_64MemSem.execMemLoopWithPeakAux_jcc_sym_eq)
          #[fPrev, progE, pcE, nextPcE, targetE, retAddrE, stE, curPeakE, ccE, bE, tRes, eRes, hfind, hcond, pfT, pfE]
        return (res, pf)
    else
      return (lhs, mkApp2 (mkConst ``Eq.refl [1]) optPostNat lhs)
  else
    let nextOpt ← reduceMemTreeAux cache (mkApp2 (mkConst ``X86_64MemSem.execMemInstr) stE insE)
    if nextOpt.isAppOfArity ``Option.none 1 then
      let res := mkApp (mkConst ``Option.none [0]) postNatTy
      return (res, mkApp2 (mkConst ``Eq.refl [1]) optPostNat res)
    else if nextOpt.isAppOfArity ``Option.some 2 then
      let st' := nextOpt.getAppArgs[1]!
      let nextPeakE ← evalNextPeak? curPeakE st'
      let mid := mkApp6 (mkConst ``X86_64MemSem.execMemLoopWithPeakAux) fPrev progE nextPcE retAddrE st' nextPeakE
      let hnb := mkApp2 (mkConst ``Eq.refl [1]) boolTy (mkConst ``Bool.false)
      let hstep := mkApp2 (mkConst ``Eq.refl [1]) optSt
        (mkApp2 (mkConst ``Option.some [0]) (mkConst ``X86_64MemSem.MemState) st')
      let hpeak := mkApp2 (mkConst ``Eq.refl [1]) natTy nextPeakE
      let pf1 := mkAppN (mkConst ``X86_64MemSem.execMemLoopWithPeakAux_step_eq)
        #[fPrev, progE, pcE, nextPcE, retAddrE, stE, st', insE, curPeakE, nextPeakE, hfind, hnb, hstep, hpeak]
      let (res, pfRec) ← proveExecMemLoopWithPeak cache fPrev progE progVal nextPcE retAddrE st' nextPeakE
      return (res, mkApp6 (mkConst ``Eq.trans [1]) optPostNat lhs mid res pf1 pfRec)
    else
      return (lhs, mkApp2 (mkConst ``Eq.refl [1]) optPostNat lhs)

private def proveExecMemAbiWithStack (bytesE writableE fuelE stackMem0E initE : Expr) :
    MetaM (Expr × Expr) := do
  withOptions (fun o => o.set `maxRecDepth 8192) do
    let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
    let postNatTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``X86_64MemSem.MemAbiPostState) (mkConst ``Nat)
    let optPostNat := mkApp (mkConst ``Option [0]) postNatTy
    let optProg := mkApp (mkConst ``Option [0]) (mkApp (mkConst ``List [0]) (mkConst ``X86_64MemSem.DecodedMemInstr))
    let progTy := mkApp (mkConst ``List [0]) (mkConst ``X86_64MemSem.DecodedMemInstr)
    let stTy := mkConst ``X86_64MemSem.MemState
    let lhs := mkApp5 (mkConst ``X86_64MemSem.execX86MemAbiWithStack) bytesE writableE fuelE stackMem0E initE
    let decCall := mkApp (mkConst ``X86_64MemSem.decodeProgram) bytesE
    let decVal ← Meta.reduce decCall (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    if decVal.isAppOfArity ``Option.some 2 then
      let progVal := decVal.getAppArgs[1]!
      let st0E ← reduceMemTreeAux cache
        (mkApp3 (mkConst ``X86_64MemSem.initMemStateFromAbiWithStack) writableE stackMem0E initE)
      let retAddrE ← reduceMemTreeAux cache (mkProj ``X86_64MemSem.MemAbiInitState 16 initE)
      withLetDecl `prog progTy progVal fun progFVar => do
        let mid := mkApp6 (mkConst ``X86_64MemSem.execMemLoopWithPeakAux)
          fuelE progFVar (mkNatLit 0) retAddrE st0E (mkNatLit 0)
        let hdec := mkApp2 (mkConst ``Eq.refl [1]) optProg
          (mkApp2 (mkConst ``Option.some [0]) progTy progFVar)
        let hst0 := mkApp2 (mkConst ``Eq.refl [1]) stTy st0E
        let pf1 := mkAppN (mkConst ``X86_64MemSem.execX86MemAbiWithStack_eq_loop)
          #[bytesE, progFVar, writableE, fuelE, stackMem0E, initE, st0E, hdec, hst0]
        let (res, pfLoop) ← proveExecMemLoopWithPeak cache fuelE progFVar progVal
          (mkNatLit 0) retAddrE st0E (mkNatLit 0)
        let pfBody := mkApp6 (mkConst ``Eq.trans [1]) optPostNat lhs mid res pf1 pfLoop
        let pfLet ← mkLetFVars #[progFVar] pfBody
        return (res, pfLet)
    else
      let res := mkApp (mkConst ``Option.none [0]) postNatTy
      return (res, mkApp2 (mkConst ``Eq.refl [1]) optPostNat res)

theorem evalMemStmts_cons_eq (st st1 : MemExecState) (s : MemStmt) (rest : List MemStmt)
    (hstep : evalMemStmt st s = st1) :
    evalMemStmts st (s :: rest) = evalMemStmts st1 rest := by
  conv => lhs; unfold evalMemStmts
  rw [hstep]

theorem evalMemProgram_eq_stmts (prog : MemProgram) (args : List (BitVec 64)) (mem0 : Mem)
    (st0 stFinal : MemExecState) (retVal : BitVec 64) (finalMem : Mem)
    (hst0 : ({ env := initMemEnv args, mem := mem0 } : MemExecState) = st0)
    (hstmts : evalMemStmts st0 prog.stmts = stFinal)
    (hret : evalMemOperand stFinal.env prog.ret = retVal)
    (hmem : stFinal.mem = finalMem) :
    evalMemProgram prog args mem0 = ⟨retVal, finalMem⟩ := by
  unfold evalMemProgram
  dsimp only
  rw [hst0, hstmts, hret, hmem]

theorem evalMemStmt_forLoop_eq (st : MemExecState) (iterVar : Nat) (boundOp : MemOperand)
    (accInits : List (Nat × MemOperand)) (body : List MemStmt) (accYields : List MemOperand)
    (finalDsts : List Nat) (maxUnroll : Nat)
    (bound : BitVec 64) (initVals finalVals : List (BitVec 64)) (finalMem : Mem)
    (hbound : evalMemOperand st.env boundOp = bound)
    (hinit : accInits.map (fun p => evalMemOperand st.env p.2) = initVals)
    (hloop : evalMemForLoopAux
      (fun iBv cur =>
        let bodyEnv := (iterVar, iBv) :: bindMany st.env (accInits.map Prod.fst) cur.1
        let afterBody := evalMemStmts { env := bodyEnv, mem := cur.2 } body
        (evalOperands afterBody.env accYields, afterBody.mem))
      bound 0 initVals st.mem maxUnroll = (finalVals, finalMem)) :
    evalMemStmt st (.forLoop iterVar boundOp accInits body accYields finalDsts maxUnroll) =
      { env := bindMany st.env finalDsts finalVals, mem := finalMem } := by
  conv => lhs; unfold evalMemStmt
  dsimp only
  rw [hbound, hinit, hloop]

theorem evalMemForLoopAux_step_true (step : BitVec 64 → List (BitVec 64) × Mem → List (BitVec 64) × Mem)
    (bound : BitVec 64) (idx : Nat) (accVals nextAcc : List (BitVec 64)) (mem nextMem : Mem) (rem : Nat)
    (hact : BitVec.slt (BitVec.ofNat 64 idx) bound = true)
    (hstep : step (BitVec.ofNat 64 idx) (accVals, mem) = (nextAcc, nextMem)) :
    evalMemForLoopAux step bound idx accVals mem (rem + 1) =
      evalMemForLoopAux step bound (idx + 1) nextAcc nextMem rem := by
  conv => lhs; unfold evalMemForLoopAux
  dsimp only
  rw [hact, hstep]
  rfl

theorem evalMemForLoopAux_step_false (step : BitVec 64 → List (BitVec 64) × Mem → List (BitVec 64) × Mem)
    (bound : BitVec 64) (idx : Nat) (accVals : List (BitVec 64)) (mem : Mem) (rem : Nat)
    (hact : BitVec.slt (BitVec.ofNat 64 idx) bound = false) :
    evalMemForLoopAux step bound idx accVals mem (rem + 1) = (accVals, mem) := by
  conv => lhs; unfold evalMemForLoopAux
  dsimp only
  rw [hact]
  rfl

theorem evalMemForLoopStep_eq (outerEnv : MemEnv) (iterVar : Nat) (accIds : List Nat)
    (body : List MemStmt) (accYields : List MemOperand) (iBv : BitVec 64)
    (accVals nextAcc : List (BitVec 64)) (mem nextMem : Mem) (stBody stAfter : MemExecState)
    (hst0 : ({ env := (iterVar, iBv) :: bindMany outerEnv accIds accVals, mem := mem } : MemExecState) = stBody)
    (hbody : evalMemStmts stBody body = stAfter)
    (hyields : evalOperands stAfter.env accYields = nextAcc)
    (hmem : stAfter.mem = nextMem) :
    (fun iBv cur =>
      let bodyEnv := (iterVar, iBv) :: bindMany outerEnv accIds cur.1
      let afterBody := evalMemStmts { env := bodyEnv, mem := cur.2 } body
      (evalOperands afterBody.env accYields, afterBody.mem)) iBv (accVals, mem) = (nextAcc, nextMem) := by
  dsimp only
  rw [hst0, hbody, hyields, hmem]

theorem evalMemStmt_iteMulti_eq (st stT stE : MemExecState) (dsts : List Nat)
    (condOp : MemOperand) (thenStmts : List MemStmt) (thenYields : List MemOperand)
    (elseStmts : List MemStmt) (elseYields : List MemOperand)
    (c : Bool) (outEnv : MemEnv) (outMem : Mem)
    (hc : (evalMemOperand st.env condOp != 0#64) = c)
    (ht : evalMemStmts st thenStmts = stT)
    (he : evalMemStmts st elseStmts = stE)
    (henv : bindMany st.env dsts (condVals c (evalOperands stT.env thenYields) (evalOperands stE.env elseYields)) = outEnv)
    (hmem : condMem c stT.mem stE.mem = outMem) :
    evalMemStmt st (.iteMulti dsts condOp thenStmts thenYields elseStmts elseYields) =
      { env := outEnv, mem := outMem } := by
  conv => lhs; unfold evalMemStmt
  dsimp only
  rw [hc, ht, he, henv, hmem]

theorem evalOperands_length (env : MemEnv) (ops : List MemOperand) :
    (evalOperands env ops).length = ops.length := by
  induction ops with
  | nil => rfl
  | cons _ _ ih => simp only [evalOperands, List.length_cons, ih]

theorem evalMemStmt_iteMulti_true_eq (st stT : MemExecState) (dsts : List Nat)
    (condOp : MemOperand) (thenStmts : List MemStmt) (thenYields : List MemOperand)
    (elseStmts : List MemStmt) (elseYields : List MemOperand)
    (outEnv : MemEnv) (outMem : Mem)
    (hc : (evalMemOperand st.env condOp != 0#64) = true)
    (ht : evalMemStmts st thenStmts = stT)
    (hlen : thenYields.length = elseYields.length)
    (henv : bindMany st.env dsts (evalOperands stT.env thenYields) = outEnv)
    (hmem : stT.mem = outMem) :
    evalMemStmt st (.iteMulti dsts condOp thenStmts thenYields elseStmts elseYields) =
      { env := outEnv, mem := outMem } := by
  conv => lhs; unfold evalMemStmt
  dsimp only
  rw [hc, ht]
  have hcv : ∀ (xs ys : List (BitVec 64)), xs.length = ys.length → condVals true xs ys = xs := by
    intro xs
    induction xs with
    | nil => intro ys _; rfl
    | cons x xs ih =>
        intro ys h
        cases ys with
        | nil => cases h
        | cons y ys =>
            simp only [condVals, Bool.cond_true, List.length_cons, Nat.succ.injEq] at h ⊢
            rw [ih ys h]
  have hcv' : condVals true (evalOperands stT.env thenYields) (evalOperands (evalMemStmts st elseStmts).env elseYields) =
      evalOperands stT.env thenYields := by
    apply hcv
    rw [evalOperands_length, evalOperands_length, hlen]
  rw [hcv', henv, condMem_true, hmem]

theorem evalMemStmt_iteMulti_false_eq (st stE : MemExecState) (dsts : List Nat)
    (condOp : MemOperand) (thenStmts : List MemStmt) (thenYields : List MemOperand)
    (elseStmts : List MemStmt) (elseYields : List MemOperand)
    (outEnv : MemEnv) (outMem : Mem)
    (hc : (evalMemOperand st.env condOp != 0#64) = false)
    (he : evalMemStmts st elseStmts = stE)
    (hlen : thenYields.length = elseYields.length)
    (henv : bindMany st.env dsts (evalOperands stE.env elseYields) = outEnv)
    (hmem : stE.mem = outMem) :
    evalMemStmt st (.iteMulti dsts condOp thenStmts thenYields elseStmts elseYields) =
      { env := outEnv, mem := outMem } := by
  conv => lhs; unfold evalMemStmt
  dsimp only
  rw [hc, he]
  have hcv : ∀ (xs ys : List (BitVec 64)), xs.length = ys.length → condVals false xs ys = ys := by
    intro xs
    induction xs with
    | nil => intro ys h; cases ys <;> simp at h ⊢
    | cons x xs ih =>
        intro ys h
        cases ys with
        | nil => cases h
        | cons y ys =>
            simp only [condVals, Bool.cond_false, List.length_cons, Nat.succ.injEq] at h ⊢
            rw [ih ys h]
  have hcv' : condVals false (evalOperands (evalMemStmts st thenStmts).env thenYields) (evalOperands stE.env elseYields) =
      evalOperands stE.env elseYields := by
    apply hcv
    rw [evalOperands_length, evalOperands_length, hlen]
  rw [hcv', henv, condMem_false, hmem]

mutual
  private partial def proveEvalMemStmt (cache : ReduceCache) (stE sE : Expr) : MetaM (Expr × Expr) := do
    let stTy := mkConst ``NobleMemSem.MemExecState
    let boolTy := mkConst ``Bool
    let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let listBv64 := mkApp (mkConst ``List [0]) bv64
    let memTy := mkConst ``NobleMemSem.Mem
    let envTy := mkConst ``NobleMemSem.MemEnv
    let natTy := mkConst ``Nat
    let sWhnf ← withCanUnfoldPred (fun _ c => pure (isAllowedMemBtvStep c)) do whnf sE
    if sWhnf.isAppOfArity ``NobleMemSem.MemStmt.iteMulti 6 then
      let sa := sWhnf.getAppArgs
      let dstsE := sa[0]!; let condOpE := sa[1]!
      let tStmtsE := sa[2]!; let tYieldsE := sa[3]!
      let eStmtsE := sa[4]!; let eYieldsE := sa[5]!
      let stEnvE := mkProj ``NobleMemSem.MemExecState 0 stE
      let cExpr := mkApp3 (mkConst ``bne [0]) bv64 (mkApp (mkConst ``instBEqOfDecidableEq [0]) bv64)
        (mkApp2 (mkConst ``NobleMemSem.evalMemOperand) stEnvE condOpE)
      let _ := cExpr
      let cVal ← reduceMemTreeAux cache (← mkAppM ``bne #[mkApp2 (mkConst ``NobleMemSem.evalMemOperand) stEnvE condOpE, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)])
      let hc := mkApp2 (mkConst ``Eq.refl [1]) boolTy cVal
      if cVal.isConstOf ``Bool.true then
        let (stT, pfT) ← proveEvalMemStmts cache stE tStmtsE
        let outEnv ← reduceMemTreeAux cache (mkApp3 (mkConst ``NobleMemSem.bindMany) stEnvE dstsE
          (mkApp2 (mkConst ``NobleMemSem.evalOperands) (mkProj ``NobleMemSem.MemExecState 0 stT) tYieldsE))
        let outMem ← reduceMemTreeAux cache (mkProj ``NobleMemSem.MemExecState 1 stT)
        let res := mkApp2 (mkConst ``NobleMemSem.MemExecState.mk) outEnv outMem
        let lenT ← Meta.reduce (mkApp2 (mkConst ``List.length [0]) (mkConst ``NobleMemSem.MemOperand) tYieldsE)
          (explicitOnly := false) (skipTypes := true) (skipProofs := true)
        let hlen := mkApp2 (mkConst ``Eq.refl [1]) natTy lenT
        let henv := mkApp2 (mkConst ``Eq.refl [1]) envTy outEnv
        let hmem := mkApp2 (mkConst ``Eq.refl [1]) memTy outMem
        let pf := mkAppN (mkConst ``X86_64MemSem.evalMemStmt_iteMulti_true_eq)
          #[stE, stT, dstsE, condOpE, tStmtsE, tYieldsE, eStmtsE, eYieldsE, outEnv, outMem, hc, pfT, hlen, henv, hmem]
        return (res, pf)
      else if cVal.isConstOf ``Bool.false then
        let (stE', pfE) ← proveEvalMemStmts cache stE eStmtsE
        let outEnv ← reduceMemTreeAux cache (mkApp3 (mkConst ``NobleMemSem.bindMany) stEnvE dstsE
          (mkApp2 (mkConst ``NobleMemSem.evalOperands) (mkProj ``NobleMemSem.MemExecState 0 stE') eYieldsE))
        let outMem ← reduceMemTreeAux cache (mkProj ``NobleMemSem.MemExecState 1 stE')
        let res := mkApp2 (mkConst ``NobleMemSem.MemExecState.mk) outEnv outMem
        let lenT ← Meta.reduce (mkApp2 (mkConst ``List.length [0]) (mkConst ``NobleMemSem.MemOperand) tYieldsE)
          (explicitOnly := false) (skipTypes := true) (skipProofs := true)
        let hlen := mkApp2 (mkConst ``Eq.refl [1]) natTy lenT
        let henv := mkApp2 (mkConst ``Eq.refl [1]) envTy outEnv
        let hmem := mkApp2 (mkConst ``Eq.refl [1]) memTy outMem
        let pf := mkAppN (mkConst ``X86_64MemSem.evalMemStmt_iteMulti_false_eq)
          #[stE, stE', dstsE, condOpE, tStmtsE, tYieldsE, eStmtsE, eYieldsE, outEnv, outMem, hc, pfE, hlen, henv, hmem]
        return (res, pf)
      else
        let (stT, pfT) ← proveEvalMemStmts cache stE tStmtsE
        let (stE', pfE) ← proveEvalMemStmts cache stE eStmtsE
        let tvs := mkApp2 (mkConst ``NobleMemSem.evalOperands) (mkProj ``NobleMemSem.MemExecState 0 stT) tYieldsE
        let evs := mkApp2 (mkConst ``NobleMemSem.evalOperands) (mkProj ``NobleMemSem.MemExecState 0 stE') eYieldsE
        let outEnv ← reduceMemTreeAux cache (mkApp3 (mkConst ``NobleMemSem.bindMany) stEnvE dstsE
          (mkApp3 (mkConst ``NobleMemSem.condVals) cVal tvs evs))
        let outMem ← reduceMemTreeAux cache (mkApp3 (mkConst ``NobleMemSem.condMem) cVal
          (mkProj ``NobleMemSem.MemExecState 1 stT) (mkProj ``NobleMemSem.MemExecState 1 stE'))
        let res := mkApp2 (mkConst ``NobleMemSem.MemExecState.mk) outEnv outMem
        let henv := mkApp2 (mkConst ``Eq.refl [1]) envTy outEnv
        let hmem := mkApp2 (mkConst ``Eq.refl [1]) memTy outMem
        let pf := mkAppN (mkConst ``X86_64MemSem.evalMemStmt_iteMulti_eq)
          #[stE, stT, stE', dstsE, condOpE, tStmtsE, tYieldsE, eStmtsE, eYieldsE, cVal, outEnv, outMem, hc, pfT, pfE, henv, hmem]
        return (res, pf)
    else if sWhnf.isAppOfArity ``NobleMemSem.MemStmt.forLoop 7 then
      let sa := sWhnf.getAppArgs
      let iterVarE := sa[0]!; let boundOpE := sa[1]!; let accInitsE := sa[2]!
      let bodyE := sa[3]!; let accYieldsE := sa[4]!; let finalDstsE := sa[5]!; let maxUnrollE := sa[6]!
      let stEnvE ← reduceMemTreeAux cache (mkProj ``NobleMemSem.MemExecState 0 stE)
      let stMemE ← reduceMemTreeAux cache (mkProj ``NobleMemSem.MemExecState 1 stE)
      let boundE ← reduceMemTreeAux cache (mkApp2 (mkConst ``NobleMemSem.evalMemOperand) stEnvE boundOpE)
      let accIdsE ← Meta.reduce (← mkAppM ``List.map #[mkApp2 (mkConst ``Prod.fst [0, 0]) natTy (mkConst ``NobleMemSem.MemOperand), accInitsE])
        (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      let initValsE ← reduceMemTreeAux cache (← mkAppM ``List.map
        #[Expr.lam `p (mkApp2 (mkConst ``Prod [0, 0]) natTy (mkConst ``NobleMemSem.MemOperand))
            (mkApp2 (mkConst ``NobleMemSem.evalMemOperand) stEnvE (mkProj ``Prod 1 (Expr.bvar 0))) .default,
          accInitsE])
      let prodTy := mkApp2 (mkConst ``Prod [0, 0]) listBv64 memTy
      let stepFnE := Expr.lam `iBv bv64
        (Expr.lam `cur prodTy
          (let bodyEnv := mkApp3 (mkConst ``List.cons [0]) (mkApp2 (mkConst ``Prod [0, 0]) natTy bv64)
             (mkApp4 (mkConst ``Prod.mk [0, 0]) natTy bv64 iterVarE (Expr.bvar 1))
             (mkApp3 (mkConst ``NobleMemSem.bindMany) stEnvE
               (mkApp4 (mkConst ``List.map [0, 0]) (mkApp2 (mkConst ``Prod [0, 0]) natTy (mkConst ``NobleMemSem.MemOperand)) natTy
                 (mkApp2 (mkConst ``Prod.fst [0, 0]) natTy (mkConst ``NobleMemSem.MemOperand)) accInitsE)
               (mkProj ``Prod 0 (Expr.bvar 0)))
           let afterBody := mkApp2 (mkConst ``NobleMemSem.evalMemStmts)
             (mkApp2 (mkConst ``NobleMemSem.MemExecState.mk) bodyEnv (mkProj ``Prod 1 (Expr.bvar 0))) bodyE
           mkApp4 (mkConst ``Prod.mk [0, 0]) listBv64 memTy
             (mkApp2 (mkConst ``NobleMemSem.evalOperands) (mkProj ``NobleMemSem.MemExecState 0 afterBody) accYieldsE)
             (mkProj ``NobleMemSem.MemExecState 1 afterBody)) .default) .default
      let remNat ← Meta.reduce maxUnrollE (explicitOnly := false) (skipTypes := true) (skipProofs := true)
      let rec goLoop (idx : Nat) (rem : Nat) (curAcc curMem : Expr) : MetaM (Expr × Expr × Expr) := do
        let curPair := mkApp4 (mkConst ``Prod.mk [0, 0]) listBv64 memTy curAcc curMem
        if rem == 0 then
          return (curAcc, curMem, mkApp2 (mkConst ``Eq.refl [1]) prodTy curPair)
        let remPrev := rem - 1
        let iBv := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit idx)
        let activeE ← reduceMemTreeAux cache (mkApp3 (mkConst ``BitVec.slt) (mkNatLit 64) iBv boundE)
        let hact := mkApp2 (mkConst ``Eq.refl [1]) boolTy activeE
        if activeE.isConstOf ``Bool.false then
          let pf := mkAppN (mkConst ``X86_64MemSem.evalMemForLoopAux_step_false)
            #[stepFnE, boundE, mkNatLit idx, curAcc, curMem, mkNatLit remPrev, hact]
          return (curAcc, curMem, pf)
        else if activeE.isConstOf ``Bool.true then
          let bodyEnv ← reduceMemTreeAux cache
            (mkApp3 (mkConst ``List.cons [0]) (mkApp2 (mkConst ``Prod [0, 0]) natTy bv64)
              (mkApp4 (mkConst ``Prod.mk [0, 0]) natTy bv64 iterVarE iBv)
              (mkApp3 (mkConst ``NobleMemSem.bindMany) stEnvE accIdsE curAcc))
          let stBody := mkApp2 (mkConst ``NobleMemSem.MemExecState.mk) bodyEnv curMem
          let (stAfter, pfBody) ← proveEvalMemStmts cache stBody bodyE
          let nextAcc ← reduceMemTreeAux cache (mkApp2 (mkConst ``NobleMemSem.evalOperands)
            (mkProj ``NobleMemSem.MemExecState 0 stAfter) accYieldsE)
          let nextMem ← reduceMemTreeAux cache (mkProj ``NobleMemSem.MemExecState 1 stAfter)
          let pfStep := mkAppN (mkConst ``X86_64MemSem.evalMemForLoopStep_eq)
            #[stEnvE, iterVarE,
              mkApp4 (mkConst ``List.map [0, 0]) (mkApp2 (mkConst ``Prod [0, 0]) natTy (mkConst ``NobleMemSem.MemOperand)) natTy
                (mkApp2 (mkConst ``Prod.fst [0, 0]) natTy (mkConst ``NobleMemSem.MemOperand)) accInitsE,
              bodyE, accYieldsE, iBv, curAcc, nextAcc, curMem, nextMem, stBody, stAfter,
              mkApp2 (mkConst ``Eq.refl [1]) stTy stBody, pfBody,
              mkApp2 (mkConst ``Eq.refl [1]) listBv64 nextAcc,
              mkApp2 (mkConst ``Eq.refl [1]) memTy nextMem]
          let pf1 := mkAppN (mkConst ``X86_64MemSem.evalMemForLoopAux_step_true)
            #[stepFnE, boundE, mkNatLit idx, curAcc, nextAcc, curMem, nextMem, mkNatLit remPrev, hact, pfStep]
          let (fAcc, fMem, pfRest) ← goLoop (idx + 1) remPrev nextAcc nextMem
          let lhsLoop := mkApp6 (mkConst ``NobleMemSem.evalMemForLoopAux) stepFnE boundE (mkNatLit idx) curAcc curMem (mkNatLit rem)
          let midLoop := mkApp6 (mkConst ``NobleMemSem.evalMemForLoopAux) stepFnE boundE (mkNatLit (idx + 1)) nextAcc nextMem (mkNatLit remPrev)
          let fPair := mkApp4 (mkConst ``Prod.mk [0, 0]) listBv64 memTy fAcc fMem
          return (fAcc, fMem, mkApp6 (mkConst ``Eq.trans [1]) prodTy lhsLoop midLoop fPair pf1 pfRest)
        else
          let res ← reduceMemTreeAux cache (mkApp6 (mkConst ``NobleMemSem.evalMemForLoopAux) stepFnE boundE (mkNatLit idx) curAcc curMem (mkNatLit rem))
          let rAcc ← reduceMemTreeAux cache (mkProj ``Prod 0 res)
          let rMem ← reduceMemTreeAux cache (mkProj ``Prod 1 res)
          return (rAcc, rMem, mkApp2 (mkConst ``Eq.refl [1]) prodTy res)
      let remOpt ← match remNat.rawNatLit? with
        | some n => pure (some n)
        | none => getNatValue? remNat
      let some remVal := remOpt | do
        let res ← reduceMemTreeAux cache (mkApp2 (mkConst ``NobleMemSem.evalMemStmt) stE sWhnf)
        return (res, mkApp2 (mkConst ``Eq.refl [1]) stTy res)
      let (fVals, fMem, pfLoop) ← goLoop 0 remVal initValsE stMemE
      let outEnv ← reduceMemTreeAux cache (mkApp3 (mkConst ``NobleMemSem.bindMany) stEnvE finalDstsE fVals)
      let res := mkApp2 (mkConst ``NobleMemSem.MemExecState.mk) outEnv fMem
      let hbound := mkApp2 (mkConst ``Eq.refl [1]) bv64 boundE
      let hinit := mkApp2 (mkConst ``Eq.refl [1]) listBv64 initValsE
      let pf := mkAppN (mkConst ``X86_64MemSem.evalMemStmt_forLoop_eq)
        #[stE, iterVarE, boundOpE, accInitsE, bodyE, accYieldsE, finalDstsE, maxUnrollE,
          boundE, initValsE, fVals, fMem, hbound, hinit, pfLoop]
      let pfFull := mkApp6 (mkConst ``Eq.trans [1]) stTy
        (mkApp2 (mkConst ``NobleMemSem.evalMemStmt) stE sWhnf)
        (mkApp2 (mkConst ``NobleMemSem.MemExecState.mk)
          (mkApp3 (mkConst ``NobleMemSem.bindMany) (mkProj ``NobleMemSem.MemExecState 0 stE) finalDstsE fVals) fMem)
        res pf (mkApp2 (mkConst ``Eq.refl [1]) stTy res)
      return (res, pfFull)
    else
      let res ← reduceMemTreeAux cache (mkApp2 (mkConst ``NobleMemSem.evalMemStmt) stE sWhnf)
      return (res, mkApp2 (mkConst ``Eq.refl [1]) stTy res)

  private partial def proveEvalMemStmts (cache : ReduceCache) (stE stmtsE : Expr) : MetaM (Expr × Expr) := do
    let stTy := mkConst ``NobleMemSem.MemExecState
    let lhs := mkApp2 (mkConst ``NobleMemSem.evalMemStmts) stE stmtsE
    let stmtsWhnf ← withCanUnfoldPred (fun _ c => pure (isAllowedMemBtvStep c)) do
      whnf stmtsE
    if stmtsWhnf.isAppOfArity ``List.nil 1 then
      return (stE, mkApp2 (mkConst ``Eq.refl [1]) stTy stE)
    else if stmtsWhnf.isAppOfArity ``List.cons 3 then
      let sArgs := stmtsWhnf.getAppArgs
      let (st1, pfStmt) ← proveEvalMemStmt cache stE sArgs[1]!
      let pf1 := mkAppN (mkConst ``X86_64MemSem.evalMemStmts_cons_eq) #[stE, st1, sArgs[1]!, sArgs[2]!, pfStmt]
      let mid := mkApp2 (mkConst ``NobleMemSem.evalMemStmts) st1 sArgs[2]!
      let (res, pfRec) ← proveEvalMemStmts cache st1 sArgs[2]!
      return (res, mkApp6 (mkConst ``Eq.trans [1]) stTy lhs mid res pf1 pfRec)
    else
      let res ← reduceMemTreeAux cache lhs
      return (res, mkApp2 (mkConst ``Eq.refl [1]) stTy res)
end

private def proveEvalMemProgram (progE argListE mem0E : Expr) : MetaM (Expr × Expr) := do
  let cache ← IO.mkRef ({} : Std.HashMap Expr Expr)
  let stTy := mkConst ``NobleMemSem.MemExecState
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let memTy := mkConst ``NobleMemSem.Mem
  let env0 ← reduceMemTreeAux cache (mkApp (mkConst ``NobleMemSem.initMemEnv) argListE)
  let st0 := mkApp2 (mkConst ``NobleMemSem.MemExecState.mk) env0 mem0E
  let stmtsE ← withCanUnfoldPred (fun _ c => pure (isAllowedMemBtvStep c)) do
    whnf (mkProj ``NobleMemSem.MemProgram 0 progE)
  let retOpE ← withCanUnfoldPred (fun _ c => pure (isAllowedMemBtvStep c)) do
    whnf (mkProj ``NobleMemSem.MemProgram 1 progE)
  let (stFinal, pfStmts) ← proveEvalMemStmts cache st0 stmtsE
  let retVal ← reduceMemTreeAux cache (mkApp2 (mkConst ``NobleMemSem.evalMemOperand)
    (mkProj ``NobleMemSem.MemExecState 0 stFinal) retOpE)
  let finalMem ← reduceMemTreeAux cache (mkProj ``NobleMemSem.MemExecState 1 stFinal)
  let res := mkApp2 (mkConst ``NobleMemSem.MemEvalResult.mk) retVal finalMem
  let pf := mkAppN (mkConst ``X86_64MemSem.evalMemProgram_eq_stmts)
    #[progE, argListE, mem0E, st0, stFinal, retVal, finalMem,
      mkApp2 (mkConst ``Eq.refl [1]) stTy st0,
      pfStmts,
      mkApp2 (mkConst ``Eq.refl [1]) bv64 retVal,
      mkApp2 (mkConst ``Eq.refl [1]) memTy finalMem]
  return (res, pf)

/-- Zero-axiom definitional reduction tactic for `X86_64MemSem.memAbiRefines` AND
`X86_64MemSem.memAbiRefinesStackAware`.
Destructs `init : MemAbiInitState`, substitutes any field equalities (`init.rdx = 4#64`,
`init.readable = ...`), reduces ground decoding + bounded-loop execution, merges branch faults
via `cond_fault_merge`, automatically discharges caller-memory frame preservation via
`execX86MemAbi_frame_preserved` / `execX86MemAbiWithStack_frame_preserved`, and leaves pure
`BitVec` / memory / stack-bound goals. -/
elab "mem_btv_reduce" : tactic => do
  -- Introduce `stackMem0` and/or `init` if universally quantified
  let g0 ← getMainGoal
  let ty0 ← g0.withContext g0.getType
  if ty0.isForall then
    if ty0.bindingDomain!.isConstOf ``NobleMemSem.Mem then
      evalTactic (← `(tactic| intro stackMem0))
  let g0' ← getMainGoal
  let ty0' ← g0'.withContext g0'.getType
  if ty0'.isForall then
    if ty0'.bindingDomain!.isConstOf ``X86_64MemSem.MemAbiInitState then
      evalTactic (← `(tactic| intro init))

  -- Destruct `init : MemAbiInitState` into bare fields and substitute any concrete field equalities
  let g1 ← getMainGoal
  let fvarOpt? ← g1.withContext do
    let t ← g1.getType
    if t.isAppOfArity ``X86_64MemSem.memAbiRefines 5 then
      pure t.getAppArgs[4]!.fvarId?
    else if t.isAppOfArity ``X86_64MemSem.memAbiRefinesStackAware 7 then
      pure t.getAppArgs[6]!.fvarId?
    else
      pure none
  if let some fv := fvarOpt? then
    let subgoals ← g1.cases fv
    replaceMainGoal (subgoals.toList.map (·.mvarId))
    evalTactic (← `(tactic| try dsimp only at *))
    evalTactic (← `(tactic| try subst_vars))

  let g ← getMainGoal
  let goalKind ← g.withContext do
    let t ← g.getType
    if t.isAppOfArity ``X86_64MemSem.memAbiRefines 5 then pure 1
    else if t.isAppOfArity ``X86_64MemSem.memAbiRefinesStackAware 7 then pure 2
    else pure 0

  if goalKind == 0 then
    throwError "mem_btv_reduce expects a `X86_64MemSem.memAbiRefines` or `X86_64MemSem.memAbiRefinesStackAware` goal"

  if goalKind == 2 then
    let (execRed, pfExec, specRed, pfSpec) ← g.withContext do
      let target ← g.getType
      let args := target.getAppArgs
      let bytesE := args[0]!
      let progE := args[1]!
      let writableE := args[2]!
      let fuelE := args[4]!
      let stackMem0E := args[5]!
      let initE := args[6]!
      let (execRed, pfExec) ← proveExecMemAbiWithStack bytesE writableE fuelE stackMem0E initE
      let rdiE ← reduceMemTree (mkProj ``X86_64MemSem.MemAbiInitState 0 initE)
      let rsiE ← reduceMemTree (mkProj ``X86_64MemSem.MemAbiInitState 1 initE)
      let rdxE ← reduceMemTree (mkProj ``X86_64MemSem.MemAbiInitState 2 initE)
      let rcxE ← reduceMemTree (mkProj ``X86_64MemSem.MemAbiInitState 3 initE)
      let r8E  ← reduceMemTree (mkProj ``X86_64MemSem.MemAbiInitState 5 initE)
      let r9E  ← reduceMemTree (mkProj ``X86_64MemSem.MemAbiInitState 6 initE)
      let mem0E ← reduceMemTree (mkProj ``X86_64MemSem.MemAbiInitState 21 initE)
      let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
      let nilBv := mkApp (mkConst ``List.nil [0]) bv64
      let argList :=
        mkApp3 (mkConst ``List.cons [0]) bv64 rdiE
          (mkApp3 (mkConst ``List.cons [0]) bv64 rsiE
            (mkApp3 (mkConst ``List.cons [0]) bv64 rdxE
              (mkApp3 (mkConst ``List.cons [0]) bv64 rcxE
                (mkApp3 (mkConst ``List.cons [0]) bv64 r8E
                  (mkApp3 (mkConst ``List.cons [0]) bv64 r9E nilBv)))))
      let (specRed, pfSpec) ← proveEvalMemProgram progE argList mem0E
      pure (execRed, pfExec, specRed, pfSpec)

    evalTactic (← `(tactic| apply X86_64MemSem.memAbiRefinesStackAware_intro))
    let goals ← getGoals
    let gExec := goals[0]!
    let gExec' ← gExec.withContext do
      let tgt ← gExec.getType
      let some (_, _, rhs) := tgt.eq?
        | throwError "unexpected stack-aware exec goal shape"
      let postNatTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``X86_64MemSem.MemAbiPostState) (mkConst ``Nat)
      let optPostNat := mkApp (mkConst ``Option [0]) postNatTy
      let fEq := Expr.lam `x optPostNat (mkApp3 (mkConst ``Eq [1]) optPostNat (Expr.bvar 0) rhs) .default
      let heq ← mkAppM ``congrArg #[fEq, pfExec]
      let newTgt ← mkEq execRed rhs
      gExec.replaceTargetEq newTgt heq
    let gPeak := goals[1]!
    let gRax := goals[2]!
    let gRax' ← gRax.withContext do
      let tgt ← gRax.getType
      let some (_, lhs, _) := tgt.eq?
        | throwError "unexpected rax goal shape"
      let resTy := mkConst ``NobleMemSem.MemEvalResult
      let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
      let specRax ← reduceMemTree (mkProj ``NobleMemSem.MemEvalResult 0 specRed)
      let fRax := Expr.lam `r resTy
        (mkApp3 (mkConst ``Eq [1]) bv64 lhs (mkProj ``NobleMemSem.MemEvalResult 0 (Expr.bvar 0))) .default
      let heq ← mkAppM ``congrArg #[fRax, pfSpec]
      gRax.replaceTargetEq (← mkEq lhs specRax) heq
    let gMem := goals[3]!
    let gMem' ← gMem.withContext do
      let tgt ← gMem.getType
      let resTy := mkConst ``NobleMemSem.MemEvalResult
      let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
      let u8Ty := mkConst ``UInt8
      let specMem ← reduceMemTree (mkProj ``NobleMemSem.MemEvalResult 1 specRed)
      let postM ← withLocalDeclD `addr bv64 fun addr => do
        let postApp := tgt.bindingBody!.instantiate1 addr
        let some (_, lhs, _) := postApp.eq? | throwError "unexpected mem goal"
        pure (lhs.abstract #[addr])
      let fMem := Expr.lam `r resTy
        (Expr.forallE `addr bv64
          (mkApp3 (mkConst ``Eq [1]) u8Ty postM
            (mkApp (mkProj ``NobleMemSem.MemEvalResult 1 (Expr.bvar 1)) (Expr.bvar 0)))
          .default) .default
      let heq ← mkAppM ``congrArg #[fMem, pfSpec]
      let newTgt := Expr.forallE `addr bv64
        (mkApp3 (mkConst ``Eq [1]) u8Ty postM (mkApp specMem (Expr.bvar 0))) .default
      gMem.replaceTargetEq newTgt heq
    setGoals ([gExec', gPeak, gRax', gMem'] ++ goals.drop 4)
    evalTactic (← `(tactic|
      focus (
        try simp only [
          X86_64MemSem.cond_fault_merge,
          X86_64MemSem.cond_fault_some_left,
          X86_64MemSem.cond_fault_some_right,
          X86_64MemSem.cond_some_some,
          X86_64MemSem.ite_some_some,
          X86_64MemSem.cond_prod_mk]
        first
        | exact rfl
        | refine X86_64MemSem.cond_none_some_eq_some ?_)))
    evalTactic (← `(tactic|
      all_goals (try simp only [
        X86_64MemSem.cond_memAbiPost_rax, X86_64MemSem.cond_memAbiPost_rbx,
        X86_64MemSem.cond_memAbiPost_rbp, X86_64MemSem.cond_memAbiPost_r12,
        X86_64MemSem.cond_memAbiPost_r13, X86_64MemSem.cond_memAbiPost_r14,
        X86_64MemSem.cond_memAbiPost_r15, X86_64MemSem.cond_memAbiPost_rsp,
        X86_64MemSem.cond_memAbiPost_retPc, X86_64MemSem.cond_memAbiPost_mem,
        X86_64MemSem.cond_prod_fst, X86_64MemSem.cond_prod_snd,
        X86_64MemSem.cond_same,
        BitVec.sub_zero, BitVec.sub_add_cancel,
        X86_64MemSem.readU64_writeU64_same])))
    evalTactic (← `(tactic|
      all_goals (try with_reducible rfl)))
    evalTactic (← `(tactic|
      all_goals (try (repeat first
        | exact Nat.le_refl _
        | omega
        | apply X86_64MemSem.cond_le_of_le))))
    return ()

  -- First apply `memAbiRefines_intro` AFTER reducing `execX86MemAbi` and `evalMemProgram`
  -- inside the `memAbiRefines` target? Even cleaner: compute the reduced `execRed` first so
  -- we can build the exact witness `post` and discharge `memFramePreserved` in 1 step via
  -- `execX86MemAbi_frame_preserved`!
  let (bytesE, writableE, fuelE, initE, progE, execRed, pfExec, specRed, pfSpec) ← g.withContext do
    let target ← g.getType
    let args := target.getAppArgs
    let bytesE := args[0]!
    let progE := args[1]!
    let writableE := args[2]!
    let fuelE := args[3]!
    let initE := args[4]!
    let (execRed, pfExec) ← proveExecMemAbi bytesE writableE fuelE initE
    let rdiE ← reduceMemTree (mkProj ``X86_64MemSem.MemAbiInitState 0 initE)
    let rsiE ← reduceMemTree (mkProj ``X86_64MemSem.MemAbiInitState 1 initE)
    let rdxE ← reduceMemTree (mkProj ``X86_64MemSem.MemAbiInitState 2 initE)
    let rcxE ← reduceMemTree (mkProj ``X86_64MemSem.MemAbiInitState 3 initE)
    let r8E  ← reduceMemTree (mkProj ``X86_64MemSem.MemAbiInitState 5 initE)
    let r9E  ← reduceMemTree (mkProj ``X86_64MemSem.MemAbiInitState 6 initE)
    let mem0E ← reduceMemTree (mkProj ``X86_64MemSem.MemAbiInitState 21 initE)
    let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let nilBv := mkApp (mkConst ``List.nil [0]) bv64
    let argList :=
      mkApp3 (mkConst ``List.cons [0]) bv64 rdiE
        (mkApp3 (mkConst ``List.cons [0]) bv64 rsiE
          (mkApp3 (mkConst ``List.cons [0]) bv64 rdxE
            (mkApp3 (mkConst ``List.cons [0]) bv64 rcxE
              (mkApp3 (mkConst ``List.cons [0]) bv64 r8E
                (mkApp3 (mkConst ``List.cons [0]) bv64 r9E nilBv)))))
    let (specRed, pfSpec) ← proveEvalMemProgram progE argList mem0E
    pure (bytesE, writableE, fuelE, initE, progE, execRed, pfExec, specRed, pfSpec)

  let _ := (bytesE, writableE, fuelE, initE, progE)
  evalTactic (← `(tactic| apply X86_64MemSem.memAbiRefines_intro))
  -- Subgoal 1 is `execX86MemAbi bytes writable fuel init = some ?post`
  -- Replace LHS with `execRed` via small-step `Eq.trans` proof `pfExec` (O(steps) in kernel!)
  let goals ← getGoals
  let gExec := goals[0]!
  let gExec' ← gExec.withContext do
    let tgt ← gExec.getType
    let some (_, _, rhs) := tgt.eq?
      | throwError "unexpected exec goal shape"
    let optPost := mkApp (mkConst ``Option [0]) (mkConst ``X86_64MemSem.MemAbiPostState)
    let fEq := Expr.lam `x optPost (mkApp3 (mkConst ``Eq [1]) optPost (Expr.bvar 0) rhs) .default
    let heq ← mkAppM ``congrArg #[fEq, pfExec]
    let newTgt ← mkEq execRed rhs
    gExec.replaceTargetEq newTgt heq
  -- Replace spec in subgoals 2 (rax) and 3 (mem) via `pfSpec`
  let gRax := goals[1]!
  let gRax' ← gRax.withContext do
    let tgt ← gRax.getType
    let some (_, lhs, _) := tgt.eq?
      | throwError "unexpected rax goal shape"
    let resTy := mkConst ``NobleMemSem.MemEvalResult
    let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let specRax ← reduceMemTree (mkProj ``NobleMemSem.MemEvalResult 0 specRed)
    let fRax := Expr.lam `r resTy
      (mkApp3 (mkConst ``Eq [1]) bv64 lhs (mkProj ``NobleMemSem.MemEvalResult 0 (Expr.bvar 0))) .default
    let heq ← mkAppM ``congrArg #[fRax, pfSpec]
    gRax.replaceTargetEq (← mkEq lhs specRax) heq
  let gMem := goals[2]!
  let gMem' ← gMem.withContext do
    let tgt ← gMem.getType
    let resTy := mkConst ``NobleMemSem.MemEvalResult
    let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let u8Ty := mkConst ``UInt8
    let specMem ← reduceMemTree (mkProj ``NobleMemSem.MemEvalResult 1 specRed)
    let postM ← withLocalDeclD `addr bv64 fun addr => do
      let postApp := tgt.bindingBody!.instantiate1 addr
      let some (_, lhs, _) := postApp.eq? | throwError "unexpected mem goal"
      pure (lhs.abstract #[addr])
    let fMem := Expr.lam `r resTy
      (Expr.forallE `addr bv64
        (mkApp3 (mkConst ``Eq [1]) u8Ty postM
          (mkApp (mkProj ``NobleMemSem.MemEvalResult 1 (Expr.bvar 1)) (Expr.bvar 0)))
        .default) .default
    let heq ← mkAppM ``congrArg #[fMem, pfSpec]
    let newTgt := Expr.forallE `addr bv64
      (mkApp3 (mkConst ``Eq [1]) u8Ty postM (mkApp specMem (Expr.bvar 0))) .default
    gMem.replaceTargetEq newTgt heq
  setGoals ([gExec', gRax', gMem'] ++ goals.drop 3)
  -- Focus on gExec': merge nested branch faults into a single `cond totalFault none (some post)`
  -- and apply `cond_none_some_eq_some` (or `rfl` if already `some post`)!
  evalTactic (← `(tactic|
    focus (
      try simp only [
        X86_64MemSem.cond_fault_merge,
        X86_64MemSem.cond_fault_some_left,
        X86_64MemSem.cond_fault_some_right,
        X86_64MemSem.cond_some_some,
        X86_64MemSem.ite_some_some]
      first
      | exact rfl
      | refine X86_64MemSem.cond_none_some_eq_some ?_)))
  -- Simplify callee-saved / rsp / retPc / rax / mem projections across all remaining subgoals
  evalTactic (← `(tactic|
    all_goals (try simp only [
      X86_64MemSem.cond_memAbiPost_rax, X86_64MemSem.cond_memAbiPost_rbx,
      X86_64MemSem.cond_memAbiPost_rbp, X86_64MemSem.cond_memAbiPost_r12,
      X86_64MemSem.cond_memAbiPost_r13, X86_64MemSem.cond_memAbiPost_r14,
      X86_64MemSem.cond_memAbiPost_r15, X86_64MemSem.cond_memAbiPost_rsp,
      X86_64MemSem.cond_memAbiPost_retPc, X86_64MemSem.cond_memAbiPost_mem,
      X86_64MemSem.cond_same,
      BitVec.sub_zero, BitVec.sub_add_cancel,
      X86_64MemSem.readU64_writeU64_same])))
  evalTactic (← `(tactic| all_goals (try with_reducible rfl)))

private def extractNatLit? (e : Expr) : MetaM (Option Nat) := do
  if let some n := e.rawNatLit? then return some n
  if let some n ← getNatValue? e then return some n
  if !e.hasFVar then
    let r ← Meta.reduce e (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    if let some n := r.rawNatLit? then return some n
    return ← getNatValue? r
  return none

private def extractBv64NatLit? (e : Expr) : MetaM (Option Nat) := do
  let e := normBitVecLit e
  if e.isAppOfArity ``BitVec.ofNat 2 then
    return ← extractNatLit? e.getAppArgs[1]!
  if e.isAppOfArity ``OfNat.ofNat 3 then
    return ← extractNatLit? e.getAppArgs[1]!
  return none

/-- Targeted simproc that discharges constant-offset `inRangeSpanB (base + off) w (base, len)`
and `inRangeSpanB base w (base, len)` to `true` in O(1) via `inRangeSpanB_base`/`inRangeSpanB_base_off`. -/
simproc_decl simpInRangeSpanB (NobleMemSem.inRangeSpanB _ _ _) := fun e => do
  let args := e.getAppArgs
  if args.size != 3 then return .continue
  let addrE := args[0]!
  let wE := args[1]!
  let rangeE := args[2]!
  let some wNat ← extractNatLit? wE | return .continue
  if !rangeE.isAppOfArity ``Prod.mk 4 then return .continue
  let baseE := rangeE.getAppArgs[2]!
  let lenE := rangeE.getAppArgs[3]!
  let some lenNat ← extractBv64NatLit? lenE | return .continue
  if lenNat >= 18446744073709551616 then return .continue
  if addrE == baseE && wNat <= lenNat then
    let h1 ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit wNat, mkNatLit lenNat])
    let h2 ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit lenNat, mkNatLit 18446744073709551616])
    let pf := mkApp5 (mkConst ``X86_64MemSem.inRangeSpanB_base) baseE (mkNatLit wNat) (mkNatLit lenNat) h1 h2
    return .done { expr := mkConst ``Bool.true, proof? := some pf }
  if addrE.isAppOfArity ``HAdd.hAdd 6 then
    let aArgs := addrE.getAppArgs
    if aArgs[4]! == baseE then
      if let some offNat ← extractBv64NatLit? aArgs[5]! then
        if offNat + wNat <= lenNat then
          let h1 ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[mkNatLit offNat, mkNatLit wNat], mkNatLit lenNat])
          let h2 ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit lenNat, mkNatLit 18446744073709551616])
          let pf := mkApp6 (mkConst ``X86_64MemSem.inRangeSpanB_base_off)
            baseE (mkNatLit offNat) (mkNatLit wNat) (mkNatLit lenNat) h1 h2
          return .done { expr := mkConst ``Bool.true, proof? := some pf }
  return .continue

/-- Normalize `(x - c1) - c2` into `x - BitVec.ofNat 64 (c1 + c2)` for stack pointer chains. -/
simproc_decl simpStackSubSub (((_ : BitVec 64) - (_ : BitVec 64)) - (_ : BitVec 64)) := fun e => do
  let args := e.getAppArgs
  if args.size != 6 then return .continue
  let lhs := args[4]!
  let bE := args[5]!
  if !lhs.isAppOfArity ``HSub.hSub 6 then return .continue
  let lArgs := lhs.getAppArgs
  let xE := lArgs[4]!
  let aE := lArgs[5]!
  let some aNat ← extractBv64NatLit? aE | return .continue
  let some bNat ← extractBv64NatLit? bE | return .continue
  if aNat + bNat >= 18446744073709551616 then return .continue
  let sumE := mkNatLit (aNat + bNat)
  let rhs ← mkAppM ``HSub.hSub #[xE, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) sumE]
  let pf := mkApp3 (mkConst ``X86_64MemSem.bv64_sub_sub_ofNat) xE (mkNatLit aNat) (mkNatLit bNat)
  return .visit { expr := rhs, proof? := some pf }

/-- Normalize `(x - c1) + c2` into `x - BitVec.ofNat 64 (c1 - c2)` when `c2 ≤ c1 < 2^64`. -/
simproc_decl simpStackSubAdd (((_ : BitVec 64) - (_ : BitVec 64)) + (_ : BitVec 64)) := fun e => do
  let args := e.getAppArgs
  if args.size != 6 then return .continue
  let lhs := args[4]!
  let bE := args[5]!
  if !lhs.isAppOfArity ``HSub.hSub 6 then return .continue
  let lArgs := lhs.getAppArgs
  let xE := lArgs[4]!
  let aE := lArgs[5]!
  let some aNat ← extractBv64NatLit? aE | return .continue
  let some bNat ← extractBv64NatLit? bE | return .continue
  if !(bNat <= aNat && aNat < 18446744073709551616) then return .continue
  let hle ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit bNat, mkNatLit aNat])
  let diffE := mkNatLit (aNat - bNat)
  let rhs ← mkAppM ``HSub.hSub #[xE, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) diffE]
  let pf := mkApp4 (mkConst ``X86_64MemSem.bv64_sub_add_ofNat_le) xE (mkNatLit aNat) (mkNatLit bNat) hle
  return .visit { expr := rhs, proof? := some pf }

/-- Pure-kernel O(1) reduction of `readU64 (writeU64 m p v) q` for 8-byte aligned stack slots
`a - 8*k1` vs `a - 8*k2` (`k1, k2 ≤ 64`), eliminating nested stack-push byte blasting in `mem_btv_prove`. -/
simproc_decl simpReadU64WriteU64Stack (NobleMemSem.readU64 (NobleMemSem.writeU64 _ _ _) _) := fun e => do
  let args := e.getAppArgs
  if args.size != 2 then return .continue
  let wE := args[0]!
  let qE := args[1]!
  if !wE.isAppOfArity ``NobleMemSem.writeU64 3 then return .continue
  let wArgs := wE.getAppArgs
  let mE := wArgs[0]!
  let pE := wArgs[1]!
  let vE := wArgs[2]!
  let parseSlot (addr : Expr) : MetaM (Option (Expr × Nat)) := do
    if addr.isAppOfArity ``HSub.hSub 6 then
      let sArgs := addr.getAppArgs
      if let some cNat ← extractBv64NatLit? sArgs[5]! then
        if cNat % 8 == 0 && cNat / 8 <= 64 then
          return some (sArgs[4]!, cNat / 8)
    return none
  if let some (base1, k1) ← parseSlot pE then
    if let some (base2, k2) ← parseSlot qE then
      if base1 == base2 then
        if k1 == k2 then
          let pf := mkApp3 (mkConst ``X86_64MemSem.readU64_writeU64_same) mE pE vE
          return .done { expr := vE, proof? := some pf }
        else
          let hne ← mkDecideProof (← mkAppM ``Ne #[mkNatLit k1, mkNatLit k2])
          let h1 ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit k1, mkNatLit 64])
          let h2 ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit k2, mkNatLit 64])
          let rhs := mkApp2 (mkConst ``NobleMemSem.readU64) mE qE
          let pf := mkAppN (mkConst ``X86_64MemSem.readU64_writeU64_sub_disjoint_8)
            #[mE, base1, vE, mkNatLit k1, mkNatLit k2, hne, h1, h2]
          return .visit { expr := rhs, proof? := some pf }
    else if base1 == qE && 1 <= k1 then
      let h1 ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit 1, mkNatLit k1])
      let h2 ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit k1, mkNatLit 64])
      let rhs := mkApp2 (mkConst ``NobleMemSem.readU64) mE qE
      let pf := mkAppN (mkConst ``X86_64MemSem.readU64_writeU64_disjoint_8)
        #[mE, base1, vE, mkNatLit k1, h1, h2]
      return .visit { expr := rhs, proof? := some pf }
  return .continue

/-- Abstract large 64-bit constant multipliers (`x * k` with `k > 256`) into fresh 1-arg
uninterpreted functions `mulK : BitVec 64 → BitVec 64` so `bv_decide` solves nested FNV/hash
expressions by EUF congruence closure in milliseconds (100% sound; falls back if needed). -/
simproc_decl simpLargeMulToFn ((_ : BitVec 64) * (_ : BitVec 64)) := fun e => do
  let args := e.getAppArgs
  if args.size != 6 then return .continue
  let xE := args[4]!
  let kE := args[5]!
  let some kNat ← extractBv64NatLit? kE | return .continue
  if kNat <= 256 then return .continue
  let rhs := mkApp2 (mkConst ``X86_64MemSem.mulByConst64) kE xE
  let pf := mkApp2 (mkConst ``X86_64MemSem.bv64_mul_eq_mulByConst) xE kE
  return .done { expr := rhs, proof? := some pf }

private partial def collectMulConsts (e : Expr) (acc : Array Expr) : Array Expr :=
  if e.isAppOfArity ``X86_64MemSem.mulByConst64 2 then
    let k := e.getAppArgs[0]!
    let acc := if acc.contains k then acc else acc.push k
    collectMulConsts e.getAppArgs[1]! acc
  else match e with
    | .app f a => collectMulConsts a (collectMulConsts f acc)
    | .lam _ _ b _ => collectMulConsts b acc
    | .forallE _ t b _ => collectMulConsts b (collectMulConsts t acc)
    | .letE _ _ v b _ => collectMulConsts b (collectMulConsts v acc)
    | .mdata _ b => collectMulConsts b acc
    | .proj _ _ b => collectMulConsts b acc
    | _ => acc

elab "abstract_large_muls" : tactic => do
  evalTactic (← `(tactic| simp only [X86_64MemSem.simpLargeMulToFn]))
  let g ← getMainGoal
  let ks ← g.withContext do
    let tgt ← g.getType
    pure (collectMulConsts tgt #[])
  if ks.isEmpty then
    throwError "no large constant multipliers in goal"
  for kE in ks do
    let fnApp := mkApp (mkConst ``X86_64MemSem.mulByConst64) kE
    let g ← getMainGoal
    let (_, g') ← g.generalize #[{ expr := fnApp, xName? := some `mulK }]
    replaceMainGoal [g']

/-- One-line end-to-end Memory + Loop + Frame-Condition BTV proof tactic.
Reduces machine bytes & `MemProgram` definitionally, automatically discharges caller-memory
frame preservation via `execX86MemAbi_frame_preserved`, normalizes canonical memory addresses,
and discharges remaining pure `BitVec` / memory-equivalence goals via `bv_decide`. -/
macro "mem_btv_prove" : tactic =>
  `(tactic| (
    mem_btv_reduce
    all_goals (try intro addr)
    all_goals (try simp only [
      X86_64MemSem.simpInRangeSpanB,
      X86_64MemSem.simpStackSubSub, X86_64MemSem.simpStackSubAdd,
      BitVec.sub_zero, BitVec.sub_add_cancel,
      X86_64MemSem.readU64_writeU64_same, X86_64MemSem.simpReadU64WriteU64Stack,
      Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.not_true, Bool.not_false,
      X86_64MemSem.writeU64Cond_true, X86_64MemSem.writeU32Cond_true,
      X86_64MemSem.writeU16Cond_true, NobleMemSem.writeU8Cond_true,
      X86_64MemSem.writeU8BvCond_true,
      X86_64MemSem.cond_mem_apply,
      X86_64MemSem.cond_writeU64Cond_same_addr,
      X86_64MemSem.cond_writeU64_same_addr,
      X86_64MemSem.cond_writeU8Bv_same_addr,
      X86_64MemSem.condMem_same,
      X86_64MemSem.cond_same,
      X86_64MemSem.bv32_xor_self,
      X86_64MemSem.bv64_xor_self,
      X86_64MemSem.bv64_zext_zero32,
      NobleMemSem.readU64_writeU64Cond_base0,
      NobleMemSem.readU64_writeU64Cond_base_off,
      NobleMemSem.readU8Zext64,
      X86_64MemSem.bv64_cond_mul_left,
      X86_64MemSem.bv64_cond_mul_right,
      X86_64MemSem.bv64_mul_const_left,
      BitVec.add_zero, BitVec.zero_add,
      X86_64MemSem.bv64_add_ofNat_assoc])
    all_goals (try (repeat first
      | apply X86_64MemSem.writeU64Cond_eq_writeU64_congr
      | apply X86_64MemSem.writeU64_eq_writeU64_congr
      | apply X86_64MemSem.writeU8BvCond_eq_writeU8Bv_congr
      | apply X86_64MemSem.writeU8Bv_eq_writeU8Bv_congr))
    all_goals (try (repeat first
      | apply X86_64MemSem.bv64_mul_congr_left
      | apply X86_64MemSem.bv64_mul_congr_comm
      | apply X86_64MemSem.bv64_mul_congr_comm_r
      | apply X86_64MemSem.bv64_xor_congr_same_left
      | apply X86_64MemSem.bv64_xor_congr_same_right
      | apply X86_64MemSem.bv64_xor_congr_swap_lr
      | apply X86_64MemSem.bv64_xor_congr_swap_rl))
    all_goals (try with_reducible rfl)
    all_goals (try apply UInt8.eq_of_toBitVec_eq)
    all_goals (try simp only [
      X86_64MemSem.cond_memAbiPost_mem,
      X86_64MemSem.cond_mem_apply,
      NobleMemSem.readU64, NobleMemSem.readU32, NobleMemSem.readU16,
      NobleMemSem.readU8, NobleMemSem.readU8Bv, NobleMemSem.readU8Zext64,
      NobleMemSem.writeU64, NobleMemSem.writeU32, NobleMemSem.writeU16,
      NobleMemSem.writeU8, NobleMemSem.writeU8Bv,
      NobleMemSem.writeU64Cond, NobleMemSem.writeU32Cond, NobleMemSem.writeU16Cond,
      NobleMemSem.writeU8Cond, NobleMemSem.writeU8BvCond,
      NobleMemSem.condMem, NobleMemSem.cond_uint8_toBitVec,
      NobleMemSem.inAnyRangeSpanB, NobleMemSem.inRangeSpanB,
      NobleMemSem.inAnyRangeB, NobleMemSem.inRangeB,
      NobleMemSem.noWrapB, NobleMemSem.rangesDisjointB,
      UInt8.toBitVec_ofBitVec,
      BitVec.add_zero, BitVec.zero_add,
      X86_64MemSem.bv64_add_ofNat_assoc] at *)
    all_goals first
      | with_reducible rfl
      | decide
      | omega
      | (abstract_large_muls; bv_decide (config := { timeout := 15 }))
      | bv_decide (config := { timeout := 15 })
      | grind
      | bv_decide))

/-- Alias for stack-aware `memAbiRefinesStackAware` BTV proof discharge (`R37-P1-2`). -/
macro "noble_mem_btv_stack_aware" : tactic => `(tactic| mem_btv_prove)

end MemBtvTactic

/-! ## Real LLVM 21 `-O3` + `llc -O2` Compiled Memory & Loop BTV Proofs (0 `sorryAx`) -/

/-- Exact LLVM 21 `-O3` + `llc -O2` `.text` bytes of `direct_buf_ops` (21 bytes). -/
def directBufOpsBytes : List UInt8 :=
  [0x0F, 0xB6, 0x04, 0x0F, 0x89, 0xC7, 0x40, 0x80, 0xF7, 0x5A, 0x40, 0x88, 0x3C, 0x0E,
   0x48, 0x03, 0x02, 0x48, 0x89, 0x02, 0xC3]

/-- End-to-end BTV proof of `direct_buf_ops` (`buf.load.u8`, `buf.store.u8`, `buf.load`, `buf.store`)
for universally quantified pointers, index (`idx <u 16`), arbitrary `mem0`, all 17 GPRs & poison flags. -/
theorem direct_buf_ops_memAbiRefines (init : MemAbiInitState)
    (h_rd : init.readable = [(init.rdi, 16#64)])
    (h_idx : BitVec.ult init.rcx 16#64 = true)
    (h_nw_src : noWrapB (init.rdi, 16#64) = true)
    (h_nw_dst : noWrapB (init.rsi, 16#64) = true)
    (h_nw_st  : noWrapB (init.rdx, 8#64) = true)
    (h_d1 : rangesDisjointB (init.rdi, 16#64) (init.rsi, 16#64) = true)
    (h_d2 : rangesDisjointB (init.rdi, 16#64) (init.rdx, 8#64) = true)
    (h_d3 : rangesDisjointB (init.rsi, 16#64) (init.rdx, 8#64) = true) :
    memAbiRefines directBufOpsBytes directBufOpsProg
      [(init.rsi, 16#64), (init.rdx, 8#64)] 32 init := by
  mem_btv_prove

/-- Exact LLVM 21 `-O3` + `llc -O2` `.text` bytes of `resp_classify_step` (87 bytes). -/
def respClassifyStepBytes : List UInt8 :=
  [0x48, 0x83, 0xFA, 0x0F, 0x77, 0x06, 0x0F, 0xB6, 0x04, 0x17, 0xEB, 0x02, 0x31, 0xC0,
   0x31, 0xD2, 0x48, 0x83, 0xF8, 0x24, 0x0F, 0x94, 0xC2, 0x31, 0xFF, 0x48, 0x83, 0xF8,
   0x2B, 0x40, 0x0F, 0x94, 0xC7, 0x45, 0x31, 0xC0, 0x48, 0x83, 0xF8, 0x3A, 0x41, 0x0F,
   0x94, 0xC0, 0x48, 0x01, 0x16, 0x48, 0x09, 0xFA, 0x4C, 0x09, 0xC2, 0x48, 0x83, 0xF2,
   0x01, 0x48, 0x01, 0x7E, 0x08, 0x4C, 0x01, 0x46, 0x10, 0x48, 0x01, 0x56, 0x18, 0x48,
   0x31, 0xC1, 0x48, 0xB8, 0xB3, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x48, 0x0F,
   0xAF, 0xC1, 0xC3]

set_option maxHeartbeats 1600000 in
/-- End-to-end BTV proof of Noble's REAL LLVM 21 `-O3` `resp_classify_step` kernel
for ALL 2^64 values of `idx` (both in-bounds and out-of-bounds!), ALL 2^64 values of `h`,
arbitrary caller memory `mem0`, disjoint `input`/`out_stats` buffers, all 17 GPRs & poison flags! -/
theorem resp_classify_step_memAbiRefines (init : MemAbiInitState)
    (h_rd : init.readable = [(init.rdi, 16#64)])
    (h_nw_in : noWrapB (init.rdi, 16#64) = true)
    (h_nw_out : noWrapB (init.rsi, 32#64) = true)
    (h_disj : rangesDisjointB (init.rdi, 16#64) (init.rsi, 32#64) = true) :
    memAbiRefines respClassifyStepBytes respClassifyStepProg
      [(init.rsi, 32#64)] 64 init := by
  mem_btv_prove

/-- Exact LLVM 21 `-O3` + `llc -O2` `.text` bytes of `fnv1a_u8` (58 bytes). -/
def fnv1aU8Bytes : List UInt8 :=
  [0x48, 0xBA, 0x83, 0x03, 0x9D, 0x73, 0xB0, 0x0F, 0x65, 0x14, 0x48, 0x85, 0xF6, 0x7E,
   0x27, 0x48, 0xB9, 0xB3, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x0F, 0x1F, 0x80,
   0x00, 0x00, 0x00, 0x00, 0x0F, 0xB6, 0x07, 0x48, 0x31, 0xD0, 0x48, 0x0F, 0xAF, 0xC1,
   0x48, 0xFF, 0xC7, 0x48, 0xFF, 0xCE, 0x48, 0x89, 0xC2, 0x75, 0xEB, 0xC3, 0x48, 0x89,
   0xD0, 0xC3]

theorem fnv1a_u8_n4_memAbiRefines (init : MemAbiInitState)
    (h_n : init.rsi = 4#64)
    (h_rd : init.readable = [(init.rdi, 4#64)]) :
    memAbiRefines fnv1aU8Bytes (fnv1aU8Prog 8) [] 64 init := by
  mem_btv_prove

set_option maxHeartbeats 1600000 in
theorem fnv1a_u8_n8_memAbiRefines (init : MemAbiInitState)
    (h_n : init.rsi = 8#64)
    (h_rd : init.readable = [(init.rdi, 8#64)]) :
    memAbiRefines fnv1aU8Bytes (fnv1aU8Prog 8) [] 128 init := by
  mem_btv_prove

/-- Exact LLVM 21 `-O3` + `llc -O2` `.text` bytes of `scan_i64_buf` (33 bytes). -/
def scanI64BufBytes : List UInt8 :=
  [0x31, 0xC0, 0x48, 0x85, 0xD2, 0x7E, 0x19, 0x31, 0xC9, 0x0F, 0x1F, 0x80, 0x00, 0x00,
   0x00, 0x00, 0x48, 0x03, 0x04, 0xCF, 0x48, 0x89, 0x04, 0xCE, 0x48, 0xFF, 0xC1, 0x48,
   0x39, 0xCA, 0x75, 0xF0, 0xC3]

set_option maxHeartbeats 1600000 in
theorem scan_i64_buf_n4_memAbiRefines (init : MemAbiInitState)
    (h_n : init.rdx = 4#64)
    (h_rd : init.readable = [(init.rdi, 32#64)])
    (h_nw_src : noWrapB (init.rdi, 32#64) = true)
    (h_nw_dst : noWrapB (init.rsi, 32#64) = true)
    (h_disj : rangesDisjointB (init.rdi, 32#64) (init.rsi, 32#64) = true) :
    memAbiRefines scanI64BufBytes (scanI64BufProg 8) [(init.rsi, 32#64)] 64 init := by
  mem_btv_prove

/-- Exact LLVM 21 `-O3` + `llc -O2` `.text` bytes of `cbc_xor_u8` (34 bytes). -/
def cbcXorU8Bytes : List UInt8 :=
  [0x48, 0x89, 0xC8, 0x48, 0x85, 0xD2, 0x7E, 0x19, 0x31, 0xC9, 0x66, 0x0F, 0x1F, 0x44,
   0x00, 0x00, 0x32, 0x04, 0x0F, 0x88, 0x04, 0x0E, 0x48, 0xFF, 0xC1, 0x48, 0x39, 0xCA,
   0x75, 0xF2, 0x0F, 0xB6, 0xC0, 0xC3]

set_option maxHeartbeats 1600000 in
theorem cbc_xor_u8_n4_memAbiRefines (init : MemAbiInitState)
    (h_n : init.rdx = 4#64)
    (h_rd : init.readable = [(init.rdi, 4#64)])
    (h_nw_src : noWrapB (init.rdi, 4#64) = true)
    (h_nw_dst : noWrapB (init.rsi, 4#64) = true)
    (h_disj : rangesDisjointB (init.rdi, 4#64) (init.rsi, 4#64) = true) :
    memAbiRefines cbcXorU8Bytes (cbcXorU8Prog 8) [(init.rsi, 4#64)] 64 init := by
  mem_btv_prove

/-- Exact LLVM 21 `-O3` + `llc -O2` `.text` bytes of Noble's REAL `lex_resp_wire`
(316 bytes, directly from `verification/gpu-lower/milestone-35.mjs`!). -/
def lexRespWireBytes : List UInt8 :=
  [0x48, 0x85, 0xD2, 0x0F, 0x8E, 0x0E, 0x01, 0x00, 0x00, 0x55, 0x41, 0x57, 0x41, 0x56,
   0x41, 0x55, 0x41, 0x54, 0x53, 0xBB, 0x01, 0x00, 0x00, 0x00, 0x48, 0xB8, 0x83, 0x03,
   0x9D, 0x73, 0xB0, 0x0F, 0x65, 0x14, 0x31, 0xC9, 0x49, 0xBB, 0xB3, 0x01, 0x00, 0x00,
   0x00, 0x01, 0x00, 0x00, 0x45, 0x31, 0xC0, 0x45, 0x31, 0xC9, 0x45, 0x31, 0xD2, 0x45,
   0x31, 0xF6, 0x45, 0x31, 0xFF, 0xEB, 0x20, 0x49, 0xFF, 0xC0, 0x4C, 0x01, 0xE0, 0x66,
   0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x90, 0x45, 0x31, 0xFF, 0x48,
   0xFF, 0xC7, 0x48, 0xFF, 0xCA, 0x0F, 0x84, 0xAC, 0x00, 0x00, 0x00, 0x49, 0x89, 0xDD,
   0x4C, 0x89, 0xF3, 0x44, 0x0F, 0xB6, 0x27, 0x31, 0xED, 0x49, 0x83, 0xFC, 0x0A, 0x40,
   0x0F, 0x94, 0xC5, 0x45, 0x31, 0xF6, 0x49, 0x83, 0xFC, 0x0D, 0x41, 0x0F, 0x94, 0xC6,
   0x4C, 0x31, 0xE0, 0x49, 0x0F, 0xAF, 0xC3, 0x21, 0xEB, 0x4D, 0x85, 0xED, 0x74, 0xC7,
   0x4D, 0x85, 0xFF, 0x75, 0xBF, 0x49, 0x83, 0xFC, 0x24, 0x74, 0x1A, 0x41, 0x83, 0xFC,
   0x2B, 0x75, 0x43, 0x41, 0xBC, 0x2B, 0x00, 0x00, 0x00, 0x41, 0xBF, 0x01, 0x00, 0x00,
   0x00, 0x49, 0x83, 0xFF, 0x02, 0x75, 0x11, 0xEB, 0x44, 0x41, 0xBC, 0x24, 0x00, 0x00,
   0x00, 0x45, 0x31, 0xFF, 0x49, 0x83, 0xFF, 0x02, 0x74, 0x35, 0x49, 0x83, 0xFF, 0x01,
   0x0F, 0x84, 0x75, 0xFF, 0xFF, 0xFF, 0x4D, 0x85, 0xFF, 0x75, 0x31, 0x48, 0xFF, 0xC1,
   0x4C, 0x31, 0xE0, 0x41, 0xBF, 0x01, 0x00, 0x00, 0x00, 0xE9, 0x73, 0xFF, 0xFF, 0xFF,
   0x45, 0x31, 0xFF, 0x49, 0x83, 0xFC, 0x3A, 0x41, 0x0F, 0x94, 0xC7, 0x49, 0x83, 0xF7,
   0x03, 0x49, 0x83, 0xFF, 0x02, 0x75, 0xCB, 0x49, 0xFF, 0xC1, 0x4C, 0x31, 0xE0, 0xE9,
   0x50, 0xFF, 0xFF, 0xFF, 0x49, 0xFF, 0xC2, 0x4C, 0x29, 0xE0, 0xE9, 0x45, 0xFF, 0xFF,
   0xFF, 0x5B, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0x5D, 0xEB, 0x15, 0x48,
   0xB8, 0x83, 0x03, 0x9D, 0x73, 0xB0, 0x0F, 0x65, 0x14, 0x31, 0xC9, 0x45, 0x31, 0xC0,
   0x45, 0x31, 0xC9, 0x45, 0x31, 0xD2, 0x48, 0x89, 0x0E, 0x4C, 0x89, 0x46, 0x08, 0x4C,
   0x89, 0x4E, 0x10, 0x4C, 0x89, 0x56, 0x18, 0xC3]

/-- End-to-end BTV proof of Noble's REAL LLVM 21 `-O3` `lex_resp_wire` (316 bytes) for `n = 0`. -/
theorem lex_resp_wire_n0_memAbiRefines (init : MemAbiInitState)
    (h_n : init.rdx = 0#64)
    (h_rd : init.readable = [(init.rdi, 0#64)]) :
    memAbiRefines lexRespWireBytes (lexRespWireProg 8) [(init.rsi, 32#64)] 64 init := by
  mem_btv_prove

set_option maxHeartbeats 1600000 in
/-- End-to-end BTV proof of Noble's REAL LLVM 21 `-O3` `lex_resp_wire` (316 bytes) for `n = 1`
over arbitrary byte buffer contents, arbitrary `out_stats` memory, all 17 GPRs & poison flags! -/
theorem lex_resp_wire_n1_memAbiRefines (init : MemAbiInitState)
    (h_n : init.rdx = 1#64)
    (h_rd : init.readable = [(init.rdi, 1#64)])
    (h_nw_in : noWrapB (init.rdi, 1#64) = true)
    (h_nw_out : noWrapB (init.rsi, 32#64) = true)
    (h_disj : rangesDisjointB (init.rdi, 1#64) (init.rsi, 32#64) = true) :
    memAbiRefines lexRespWireBytes (lexRespWireProg 8) [(init.rsi, 32#64)] 128 init := by
  mem_btv_prove

set_option maxHeartbeats 2400000 in
/-- End-to-end BTV proof of Noble's REAL LLVM 21 `-O3` `lex_resp_wire` (316 bytes) for `n = 2`
over arbitrary byte buffer contents, arbitrary `out_stats` memory, all 17 GPRs & poison flags! -/
theorem lex_resp_wire_n2_memAbiRefines (init : MemAbiInitState)
    (h_n : init.rdx = 2#64)
    (h_rd : init.readable = [(init.rdi, 2#64)])
    (h_nw_in : noWrapB (init.rdi, 2#64) = true)
    (h_nw_out : noWrapB (init.rsi, 32#64) = true)
    (h_disj : rangesDisjointB (init.rdi, 2#64) (init.rsi, 32#64) = true) :
    memAbiRefines lexRespWireBytes (lexRespWireProg 8) [(init.rsi, 32#64)] 160 init := by
  mem_btv_prove

/-! ## Fail-Closed Negative Soundness Theorems (All 4 Hostile Attacks Refuted) -/

/-- Negative (1): Out-of-bounds byte read past slice length (`movzbl 4(%rdi), %eax; ret` when
readable slice has length 4) fails closed (`execX86MemAbi = none`). -/
theorem neg_oob_read_refuted :
    ¬ (∀ init : MemAbiInitState,
        init.readable = [(init.rdi, 4#64)] →
        memAbiRefines
          [0x0F, 0xB6, 0x47, 0x04, 0xC3]
          ({ stmts := [.sliceLoadU8 10 (.var 0) (.imm 4#64) (.imm 0#64)], ret := .var 10 } : MemProgram)
          [] 16 init) := by
  intro h
  have h0 := h (defaultMemAbiInit 0x1000#64 0#64 0#64 0#64 emptyMem [(0x1000#64, 4#64)]) rfl
  rcases h0 with ⟨post, hexec, _⟩
  have hnone : execX86MemAbi [0x0F, 0xB6, 0x47, 0x04, 0xC3] [] 16
      (defaultMemAbiInit 0x1000#64 0#64 0#64 0#64 emptyMem [(0x1000#64, 4#64)]) = none := by
    rfl
  rw [hnone] at hexec
  cases hexec

/-- Negative (2): Caller-memory write outside permitted writable frame
(`movq $7, 32(%rsi); xorl %eax, %eax; ret` when writable range is `(rsi, 32#64)`)
fails closed (`execX86MemAbi = none`). -/
theorem neg_caller_mem_write_outside_frame_refuted :
    ¬ (∀ init : MemAbiInitState,
        memAbiRefines
          [0x48, 0xC7, 0x46, 0x20, 0x07, 0x00, 0x00, 0x00, 0x31, 0xC0, 0xC3]
          ({ stmts := [], ret := .imm 0#64 } : MemProgram)
          [(init.rsi, 32#64)] 16 init) := by
  intro h
  let init0 := defaultMemAbiInit 0x1000#64 0x2000#64 0#64 0#64
  have h0 := h init0
  rcases h0 with ⟨post, hexec, _⟩
  have hnone : (execX86MemAbi
      [0x48, 0xC7, 0x46, 0x20, 0x07, 0x00, 0x00, 0x00, 0x31, 0xC0, 0xC3]
      [(init0.rsi, 32#64)] 16 init0).isNone = true := by
    decide
  rw [hexec] at hnone
  cases hnone

/-- Negative (3): Callee-saved `RBX` clobber inside a memory kernel
(`movzbl (%rdi), %eax; movl $42, %ebx; ret`) is refuted under universally quantified `MemAbiInitState`. -/
theorem neg_callee_saved_rbx_clobber_refuted :
    ¬ (∀ init : MemAbiInitState,
        init.readable = [(init.rdi, 4#64)] →
        memAbiRefines
          [0x0F, 0xB6, 0x07, 0xBB, 0x2A, 0x00, 0x00, 0x00, 0xC3]
          ({ stmts := [.bufLoadU8 10 (.var 0) (.imm 0#64)], ret := .var 10 } : MemProgram)
          [] 16 init) := by
  intro h
  let init0 := defaultMemAbiInit 0x1000#64 0#64 0#64 0#64 emptyMem [(0x1000#64, 4#64)]
  have h0 := h init0 rfl
  rcases h0 with ⟨post, hexec, _, _, _, hrbx, _⟩
  have hval : (execX86MemAbi [0x0F, 0xB6, 0x07, 0xBB, 0x2A, 0x00, 0x00, 0x00, 0xC3] [] 16 init0).map
      MemAbiPostState.rbx = some 42#64 := by
    decide
  rw [hexec] at hval
  simp only [Option.map_some, Option.some.injEq] at hval
  rw [hrbx] at hval
  exact absurd hval (by decide)

/-- Negative (4): Off-by-one byte count (FNV-1a loop processing `n = 3` instead of `n = 4`
against `fnv1aU8Prog` at `n = 4`) is refuted with an explicit counterexample byte buffer. -/
theorem neg_off_by_one_byte_count_refuted :
    ¬ (∀ init : MemAbiInitState,
        init.rsi = 4#64 →
        init.readable = [(init.rdi, 4#64)] →
        -- Hostile code: `decq %rsi` before running `fnv1a_u8`, dropping the last byte!
        memAbiRefines ([0x48, 0xFF, 0xCE] ++ fnv1aU8Bytes) (fnv1aU8Prog 8) [] 64 init) := by
  intro h
  -- Counterexample memory where byte 3 is 0x24 ('$') while bytes 0..2 are 0
  let memCe : Mem := writeU8 emptyMem (0x1000#64 + 3#64) 0x24
  let init0 := defaultMemAbiInit 0x1000#64 4#64 0#64 0#64 memCe [(0x1000#64, 4#64)]
  have h0 := h init0 rfl rfl
  rcases h0 with ⟨post, hexec, hrax, _⟩
  have hactual : (execX86MemAbi ([0x48, 0xFF, 0xCE] ++ fnv1aU8Bytes) [] 64 init0).map
      MemAbiPostState.rax =
      some ((((1469598103934665603#64 ^^^ 0#64) * 1099511628211#64 ^^^ 0#64) * 1099511628211#64 ^^^ 0#64) * 1099511628211#64) := by
    decide
  have hexp : (evalMemProgram (fnv1aU8Prog 8)
      [init0.rdi, init0.rsi, init0.rdx, init0.rcx, init0.r8_0, init0.r9_0] init0.mem0).retVal =
      (((((1469598103934665603#64 ^^^ 0#64) * 1099511628211#64 ^^^ 0#64) * 1099511628211#64 ^^^ 0#64) * 1099511628211#64 ^^^ 0x24#64) * 1099511628211#64) := by
    decide
  rw [hexec] at hactual
  simp only [Option.map_some, Option.some.injEq] at hactual
  rw [hrax, hexp] at hactual
  exact absurd hactual (by decide)

/-! ## Decoder Prefix Hardening & Stack-Aware Refinement Self-Tests (`R37-P0-1`, `R37-P1-2`) -/

/-- `R37-P0-1` Negative (1): `0x41 0x90` (`xchg %r8d, %eax`, `REX.B = 1`) MUST fail closed
in both `decodeNopPrefix` and `decodeOne`. -/
theorem neg_rexB_nop_41_90_rejected :
    decodeNopPrefix 0 [0x41, 0x90] = none ∧
    decodeOne 0 2 [0x41, 0x90] = none := ⟨rfl, rfl⟩

/-- `R37-P0-1` Negative (2): `0x49 0x90` (`xchg %r8, %rax`, `REX.W = 1, REX.B = 1`) MUST fail closed
in both `decodeNopPrefix` and `decodeOne`. -/
theorem neg_rexB_nop_49_90_rejected :
    decodeNopPrefix 0 [0x49, 0x90] = none ∧
    decodeOne 0 2 [0x49, 0x90] = none := ⟨rfl, rfl⟩

/-- `R37-P0-1` Negative (3): `0x66 0x41 0x90` / `0x66 0x49 0x90` MUST fail closed. -/
theorem neg_66_rexB_nop_rejected :
    decodeOne 0 3 [0x66, 0x41, 0x90] = none ∧
    decodeOne 0 3 [0x66, 0x49, 0x90] = none := ⟨rfl, rfl⟩

/-- `R37-P0-1` Negative (4): 16-bit operand-size override `0x66` on `push`/`pop` (`0x50..0x5F`)
MUST fail closed (16-bit push/pop moves RSP by 2 bytes, not 8). -/
theorem neg_66_push_pop_rejected :
    decodeOne 0 2 [0x66, 0x53] = none ∧
    decodeOne 0 2 [0x66, 0x5B] = none := ⟨rfl, rfl⟩

/-- `R37-P0-1` Positive: true architectural NOPs `[0x90]`, `[0x66, 0x90]`, and `[0x48, 0x90]`
(`REX.B = 0`) decode cleanly to `.nop`. -/
theorem pos_true_nops_decode :
    decodeOne 0 1 [0x90] = some ({ offset := 0, nextPc := 1, instr := .nop }, []) ∧
    decodeOne 0 2 [0x66, 0x90] = some ({ offset := 0, nextPc := 2, instr := .nop }, []) ∧
    decodeOne 0 2 [0x48, 0x90] = some ({ offset := 0, nextPc := 2, instr := .nop }, []) :=
  ⟨rfl, rfl, rfl⟩

/-- `R37-P1-2` Positive: `push %rbx; mov %rdi, %rbx; add %rsi, %rbx; mov %rbx, %rax; pop %rbx; ret`
satisfies `memAbiRefinesStackAware` with `stackBound := 8` for universally quantified arbitrary
initial local stack scratch memory `stackMem0 : Mem` AND arbitrary `init : MemAbiInitState`
(pure Lean 4.35 kernel, 0 `bv_decide` / native axioms!). -/
theorem pos_push_pop_memAbiRefinesStackAware (stackMem0 : Mem) (init : MemAbiInitState) :
    memAbiRefinesStackAware
      [0x53, 0x48, 0x89, 0xFB, 0x48, 0x01, 0xF3, 0x48, 0x89, 0xD8, 0x5B, 0xC3]
      ({ stmts := [.bin 10 .add (.var 0) (.var 1)], ret := .var 10 } : MemProgram)
      [] 8 16 stackMem0 init := by
  noble_mem_btv_stack_aware

/-- `R37-P1-2` Negative (a): `push %rbx; mov %rdi, %rax; pop %rbx; ret` uses `peakStack = 8 > 0`
and therefore CANNOT satisfy `memAbiRefinesStackAware` with `stackBound := 0`. -/
theorem neg_stack_bound_exceeded_refuted :
    ¬ (∀ (stackMem0 : Mem) (init : MemAbiInitState),
        memAbiRefinesStackAware
          [0x53, 0x48, 0x89, 0xF8, 0x5B, 0xC3]
          ({ stmts := [], ret := .var 0 } : MemProgram)
          [] 0 16 stackMem0 init) := by
  intro h
  let init0 := defaultMemAbiInit 0#64 0#64 0#64 0#64
  rcases h emptyMem init0 with ⟨post, peakStack, hexec, hpeak, _⟩
  have hval : (execX86MemAbiWithStack [0x53, 0x48, 0x89, 0xF8, 0x5B, 0xC3] [] 16 emptyMem init0).map
      Prod.snd = some 8 := rfl
  rw [hexec] at hval
  simp only [Option.map_some, Option.some.injEq] at hval
  rw [hval] at hpeak
  exact absurd hpeak (by decide)

/-- `R37-P1-2` Negative (b): reading an uninitialized local stack slot
(`sub $8, %rsp; mov (%rsp), %rax; add $8, %rsp; ret`) CANNOT satisfy universally quantified
`∀ stackMem0 : Mem, memAbiRefinesStackAware ...` against `return 0` (refuted by `stackMem0 := fun _ => 0x5A`). -/
theorem neg_uninit_stack_read_refuted :
    ¬ (∀ (stackMem0 : Mem) (init : MemAbiInitState),
        memAbiRefinesStackAware
          [0x48, 0x83, 0xEC, 0x08, 0x48, 0x8B, 0x04, 0x24, 0x48, 0x83, 0xC4, 0x08, 0xC3]
          ({ stmts := [], ret := .imm 0#64 } : MemProgram)
          [] 8 16 stackMem0 init) := by
  intro h
  let stackCe : Mem := fun _ => 0x5A
  let init0 := defaultMemAbiInit 0#64 0#64 0#64 0#64
  rcases h stackCe init0 with ⟨post, peakStack, hexec, _, hrax, _⟩
  have hval : (execX86MemAbiWithStack
      [0x48, 0x83, 0xEC, 0x08, 0x48, 0x8B, 0x04, 0x24, 0x48, 0x83, 0xC4, 0x08, 0xC3]
      [] 16 stackCe init0).map (fun p => p.1.rax) = some 0x5A5A5A5A5A5A5A5A#64 := by
    decide
  rw [hexec] at hval
  simp only [Option.map_some, Option.some.injEq] at hval
  rw [hrax] at hval
  exact absurd hval (by decide)

/-! ## Round-39 Regression Theorems (`R38-P0-1`, `R38-P1-4`, `R38-P2-1`, Pure Kernel / 0 Extra Axioms) -/

/-- `R38-P0-1` exact stack-slot reuse binary:
`sub $8, %rsp; mov %rdi, (%rsp); add $8, %rsp; push %rsi; pop %rcx; sub $8, %rsp; mov (%rsp), %rax; add $8, %rsp; ret`
Stores `rdi` at `[rsp0 - 8]`, frees scratch, pushes `rsi` onto the SAME hardware address `[rsp0 - 8]`,
pops into `rcx`, re-allocates scratch, and loads `[rsp0 - 8]` into `rax`. -/
def r38StackReuseBytes : List UInt8 :=
  [0x48, 0x83, 0xEC, 0x08,
   0x48, 0x89, 0x3C, 0x24,
   0x48, 0x83, 0xC4, 0x08,
   0x56,
   0x59,
   0x48, 0x83, 0xEC, 0x08,
   0x48, 0x8B, 0x04, 0x24,
   0x48, 0x83, 0xC4, 0x08,
   0xC3]

/-- `R38-P0-1` Reuse Regression Theorem (pure Lean 4.35 kernel, 0 `bv_decide`, 0 `sorryAx`):
For EVERY `init : MemAbiInitState` (with `init.readable = []`) and EVERY `stackMem0 : Mem`,
executing `r38StackReuseBytes` observes `post.rax = init.rsi` (the value written by `push %rsi`
to unified `st.stackMem[rsp0 - 8]`, NEVER the stale earlier `init.rdi`!), with `peakStack = 8`. -/
theorem r38_p0_1_stack_reuse_after_push_pop (stackMem0 : Mem) (init : MemAbiInitState)
    (h_rd : init.readable = []) :
    memAbiRefinesStackAware
      r38StackReuseBytes
      ({ stmts := [], ret := .var 1 } : MemProgram)
      [] 8 32 stackMem0 init := by
  noble_mem_btv_stack_aware

/-- `R38-P1-4` (imm): 16-bit `SHL` and `SHR` immediate counts `15`, `16`, `17` fed into `jb`:
count `15` defines `CF = some ...` and `jb` succeeds; counts `16` and `17` poison `CF = none`
and `jb` fails closed (`none`). `SAR` remains separate (`count = 16` still defines `CF`). -/
theorem r38_p1_4_shift16_imm_cf_boundary :
    ((execShift16 .shl 0x0002#16 (.imm 15) (initMemStateFromAbi [] (defaultMemAbiInit 0x0002#64 0#64 0#64 0#64))).2.cf = some true) ∧
    ((execX86MemAbi [0x66, 0xC1, 0xE7, 0x0F, 0x72, 0x02, 0x31, 0xC0, 0xC3] [] 16
        (defaultMemAbiInit 0x0002#64 0#64 0#64 0#64)).isSome = true) ∧
    ((execShift16 .shl 0x0002#16 (.imm 16) (initMemStateFromAbi [] (defaultMemAbiInit 0x0002#64 0#64 0#64 0#64))).2.cf = none) ∧
    (execX86MemAbi [0x66, 0xC1, 0xE7, 0x10, 0x72, 0x02, 0x31, 0xC0, 0xC3] [] 16
        (defaultMemAbiInit 0x0002#64 0#64 0#64 0#64) = none) ∧
    ((execShift16 .shl 0x0002#16 (.imm 17) (initMemStateFromAbi [] (defaultMemAbiInit 0x0002#64 0#64 0#64 0#64))).2.cf = none) ∧
    (execX86MemAbi [0x66, 0xC1, 0xE7, 0x11, 0x72, 0x02, 0x31, 0xC0, 0xC3] [] 16
        (defaultMemAbiInit 0x0002#64 0#64 0#64 0#64) = none) ∧
    ((execShift16 .shr 0x4000#16 (.imm 15) (initMemStateFromAbi [] (defaultMemAbiInit 0x4000#64 0#64 0#64 0#64))).2.cf = some true) ∧
    ((execX86MemAbi [0x66, 0xC1, 0xEF, 0x0F, 0x72, 0x02, 0x31, 0xC0, 0xC3] [] 16
        (defaultMemAbiInit 0x4000#64 0#64 0#64 0#64)).isSome = true) ∧
    ((execShift16 .shr 0x4000#16 (.imm 16) (initMemStateFromAbi [] (defaultMemAbiInit 0x4000#64 0#64 0#64 0#64))).2.cf = none) ∧
    (execX86MemAbi [0x66, 0xC1, 0xEF, 0x10, 0x72, 0x02, 0x31, 0xC0, 0xC3] [] 16
        (defaultMemAbiInit 0x4000#64 0#64 0#64 0#64) = none) ∧
    ((execShift16 .shr 0x4000#16 (.imm 17) (initMemStateFromAbi [] (defaultMemAbiInit 0x4000#64 0#64 0#64 0#64))).2.cf = none) ∧
    (execX86MemAbi [0x66, 0xC1, 0xEF, 0x11, 0x72, 0x02, 0x31, 0xC0, 0xC3] [] 16
        (defaultMemAbiInit 0x4000#64 0#64 0#64 0#64) = none) ∧
    ((execShift16 .sar 0x8000#16 (.imm 16) (initMemStateFromAbi [] (defaultMemAbiInit 0x8000#64 0#64 0#64 0#64))).2.cf = some true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `R38-P1-4` (`CL`): 16-bit `SHL` and `SHR` via `%cl` for counts `15`, `16`, `17` fed into `jb`:
count `15` defines `CF = some ...` and `jb` succeeds; counts `16` and `17` poison `CF = none`
and `jb` fails closed (`none`). `SAR` remains separate (`count = 16` still defines `CF`). -/
theorem r38_p1_4_shift16_cl_cf_boundary :
    ((execShift16 .shl 0x0002#16 .cl (initMemStateFromAbi [] (defaultMemAbiInit 0x0002#64 0#64 0#64 15#64))).2.cf = some true) ∧
    ((execX86MemAbi [0x66, 0xD3, 0xE7, 0x72, 0x02, 0x31, 0xC0, 0xC3] [] 16
        (defaultMemAbiInit 0x0002#64 0#64 0#64 15#64)).isSome = true) ∧
    ((execShift16 .shl 0x0002#16 .cl (initMemStateFromAbi [] (defaultMemAbiInit 0x0002#64 0#64 0#64 16#64))).2.cf = none) ∧
    (execX86MemAbi [0x66, 0xD3, 0xE7, 0x72, 0x02, 0x31, 0xC0, 0xC3] [] 16
        (defaultMemAbiInit 0x0002#64 0#64 0#64 16#64) = none) ∧
    ((execShift16 .shl 0x0002#16 .cl (initMemStateFromAbi [] (defaultMemAbiInit 0x0002#64 0#64 0#64 17#64))).2.cf = none) ∧
    (execX86MemAbi [0x66, 0xD3, 0xE7, 0x72, 0x02, 0x31, 0xC0, 0xC3] [] 16
        (defaultMemAbiInit 0x0002#64 0#64 0#64 17#64) = none) ∧
    ((execShift16 .shr 0x4000#16 .cl (initMemStateFromAbi [] (defaultMemAbiInit 0x4000#64 0#64 0#64 15#64))).2.cf = some true) ∧
    ((execX86MemAbi [0x66, 0xD3, 0xEF, 0x72, 0x02, 0x31, 0xC0, 0xC3] [] 16
        (defaultMemAbiInit 0x4000#64 0#64 0#64 15#64)).isSome = true) ∧
    ((execShift16 .shr 0x4000#16 .cl (initMemStateFromAbi [] (defaultMemAbiInit 0x4000#64 0#64 0#64 16#64))).2.cf = none) ∧
    (execX86MemAbi [0x66, 0xD3, 0xEF, 0x72, 0x02, 0x31, 0xC0, 0xC3] [] 16
        (defaultMemAbiInit 0x4000#64 0#64 0#64 16#64) = none) ∧
    ((execShift16 .shr 0x4000#16 .cl (initMemStateFromAbi [] (defaultMemAbiInit 0x4000#64 0#64 0#64 17#64))).2.cf = none) ∧
    (execX86MemAbi [0x66, 0xD3, 0xEF, 0x72, 0x02, 0x31, 0xC0, 0xC3] [] 16
        (defaultMemAbiInit 0x4000#64 0#64 0#64 17#64) = none) ∧
    ((execShift16 .sar 0x8000#16 .cl (initMemStateFromAbi [] (defaultMemAbiInit 0x8000#64 0#64 0#64 16#64))).2.cf = some true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `R38-P2-1`: Multi-byte NOP `0F 1F /0` requires ModRM `reg == 0` in BOTH `decodeNopPrefix`
and `decodeOne`: `/1` encodings fail closed (`none`), while true `/0` encodings decode to `.nop`. -/
theorem r38_p2_1_multibyte_nop_modrm_reg0 :
    decodeNopPrefix 0 [0x0F, 0x1F, 0x08] = none ∧
    decodeOne 0 3 [0x0F, 0x1F, 0x08] = none ∧
    decodeNopPrefix 0 [0x0F, 0x1F, 0x48, 0x00] = none ∧
    decodeOne 0 4 [0x0F, 0x1F, 0x48, 0x00] = none ∧
    decodeNopPrefix 0 [0x66, 0x0F, 0x1F, 0x48, 0x00] = none ∧
    decodeOne 0 5 [0x66, 0x0F, 0x1F, 0x48, 0x00] = none ∧
    decodeOne 0 3 [0x0F, 0x1F, 0x00] = some ({ offset := 0, nextPc := 3, instr := .nop }, []) ∧
    decodeOne 0 5 [0x0F, 0x1F, 0x44, 0x00, 0x00] = some ({ offset := 0, nextPc := 5, instr := .nop }, []) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end X86_64MemSem
