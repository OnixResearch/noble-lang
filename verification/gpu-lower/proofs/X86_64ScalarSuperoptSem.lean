import X86_64RegAllocSem

/-!
Scalar superopt fragments. Use the regalloc register, ALU, condition-code and
immediate decoders. Decode memory operands here: the index must be unscaled,
mod=00 base=5 is not a GPR, and a disp8 is signed (including -128). No RIP
addressing, calls, SIMD or implicit instruction padding. The three-operand
`imul r64, r64, imm8` is decoded here only in its register form with REX.W.
A fragment may end at any instruction boundary but control transfer must be
its last instruction.
-/
set_option autoImplicit false
namespace X86_64ScalarSuperoptSem
open X86_64RegAllocSem

abbrev W := BitVec 64

structure Address where
  base : Gpr
  index : Option Gpr
  disp : W
  deriving Repr

inductive Inst where
  | reg (i : X86Inst)
  | load (byteOp : Bool) (dst : Gpr) (a : Address)
  | store (byteOp : Bool) (a : Address) (src : Gpr)
  | lea (dst : Gpr) (a : Address)
  | cmpSlot (offset : Nat) (imm : W)
  | imul (dst src : Gpr) (imm : W)
  deriving Repr

private def addr (rex m : UInt8) (tail : List UInt8) : Option (Address × Nat) := do
  let mode := m >>> 6
  guard (mode != 3)
  let rm := m &&& 7
  let (b, i, n) ← if rm == 4 then do
      let sib ← tail.head?
      guard (sib >>> 6 == 0)
      let idx ← Gpr.ofExtLow3 (rex &&& 2 != 0) (sib >>> 3)
      guard (idx != .rsp)
      pure (sib &&& 7, some idx, 1)
    else pure (rm, none, 0)
  guard (mode != 0 || b != 5)
  let base ← Gpr.ofExtLow3 (rex &&& 1 != 0) b
  match mode, tail.drop n with
  | 0, _ => some (⟨base, i, 0⟩, n)
  | 1, d :: _ => some (⟨base, i, d.toBitVec.signExtend 64⟩, n+1)
  | 2, a :: b :: c :: d :: _ => some (⟨base, i, (leBytesToU32 a b c d).signExtend 64⟩, n+4)
  | _, _ => none

private def extended (rex : UInt8) (n : Nat) (bs : List UInt8) : Option (Inst × Nat) := do
  let wide := rex &&& 8 != 0
  match bs with
  | 0xd1 :: m :: _ =>
    guard (wide && rex &&& 6 == 0)
    let dst ← Gpr.ofExtLow3 (rex &&& 1 != 0) m
    match m &&& 0xf8 with
    | 0xe0 => some (.reg (.shiftImm8 .shl dst 1), n+2)
    | 0xe8 => some (.reg (.shiftImm8 .shr dst 1), n+2)
    | _ => none
  | 0x6b :: m :: k :: _ =>
    guard (wide && rex &&& 2 == 0 && m >>> 6 == 3)
    let dst ← Gpr.ofExtLow3 (rex &&& 4 != 0) (m >>> 3)
    let src ← Gpr.ofExtLow3 (rex &&& 1 != 0) m
    some (.imul dst src (k.toBitVec.signExtend 64), n+3)
  | op :: 0xbd :: a :: b :: c :: d :: rest =>
    if rex == 0x48 && (op == 0x81 || op == 0x83) then
      let offset := (-((leBytesToU32 a b c d).signExtend 64)).toNat
      match op, rest with
      | 0x83, k :: _ => some (.cmpSlot offset (k.toBitVec.signExtend 64), n+7)
      | 0x81, e :: f :: g :: h :: _ => some (.cmpSlot offset ((leBytesToU32 e f g h).signExtend 64), n+10)
      | _, _ => none
    else none
  | op :: 0x7d :: e :: rest =>
    if rex == 0x48 && (op == 0x81 || op == 0x83) then
      let offset := (-(e.toBitVec.signExtend 64)).toNat
      match op, rest with
      | 0x83, k :: _ => some (.cmpSlot offset (k.toBitVec.signExtend 64), n+4)
      | 0x81, a :: b :: c :: d :: _ => some (.cmpSlot offset ((leBytesToU32 a b c d).signExtend 64), n+7)
      | _, _ => none
    else none
  | _ => none

private def memory (rex : UInt8) (n : Nat) (bs : List UInt8) : Option (Inst × Nat) := do
  let (op, m, tail, len) ← match bs with
    | 0x0f :: 0xb6 :: m :: t => some (0xb6, m, t, n+3)
    | op :: m :: t => some (op, m, t, n+2)
    | _ => none
  let r ← Gpr.ofExtLow3 (rex &&& 4 != 0) (m >>> 3)
  let (a, k) ← addr rex m tail
  let i ← match op, rex &&& 8 != 0 with
    | 0x8d, true => some (Inst.lea r a)
    | 0x8b, true => some (.load false r a)
    | 0x89, true => some (.store false a r)
    | 0xb6, false => if bs.head? == some 0x0f then some (.load true r a) else none
    | 0x88, false => if n == 1 then some (.store true a r) else none
    | _, _ => none
  return (i, len+k)

def decode (bs : List UInt8) : Option (Inst × Nat) := do
  match bs with
  | 0xeb :: d :: _ => some (.reg (.jmpRel32 (d.toBitVec.signExtend 32)), 2)
  | op :: d :: _ =>
    if op &&& 0xf0 == 0x70 then
      let cc ← ccOfJccOp2? (op + 0x10)
      return (.reg (.jccRel32 cc (d.toBitVec.signExtend 32)), 2)
    let rex := op &&& 0xf0 == 0x40
    let p := if rex then op else 0
    let n := rex.toNat
    let t := bs.drop n
    if let some i := memory p n t then return i
    if let some i := extended p n t then return i
    let (i, k) ← decodePrefix bs
    -- Never fall back to the regalloc-only SIB or spill decoder.
    match i with
    | .loadMemIdx .. | .storeMemIdx .. | .loadSpill .. | .storeSpill .. => none
    | _ => some (.reg i, k)
  | [0xc3] => some (.reg .ret, 1)
  | [b] =>
    let (i, k) ← decodePrefix [b]
    return (.reg i, k)
  | [] => none

def transfer : Inst → Bool
  | .reg (.jccRel32 ..) | .reg (.jmpRel32 ..) | .reg .ret => true
  | _ => false

def unpack : Nat → List UInt8 → Option (List Inst)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel+1, b :: bs => do
    let (i, n) ← decode (b :: bs)
    let rest := bs.drop (n-1)
    guard (!transfer i || rest.isEmpty)
    let is ← unpack fuel rest
    return i :: is

structure Fragment where
  pc : Nat
  bytes : List UInt8

def Fragment.decoded (f : Fragment) := unpack f.bytes.length f.bytes

def Fragment.nextPC (f : Fragment) := f.pc + f.bytes.length

-- A byte partition is only an acceleration index. Require exact adjacency,
-- total decoding, and an indexed successor for every potential transfer.
def layout (starts : List Nat) : List Fragment → Nat → Option (Nat × Nat)
  | [], _ => none
  | f :: fs, pc => do
    guard (pc == f.pc)
    let is ← f.decoded
    let last ← is.getLast?
    let next := f.nextPC
    match last with
    | .reg .ret =>
      guard fs.isEmpty
      return (next, is.length)
    | _ =>
      match last with
      | .reg (.jccRel32 _ d) | .reg (.jmpRel32 d) =>
        let target ← applyRel32 next d
        guard (starts.contains target)
      | _ => pure ()
      let (endPC, count) ← layout starts fs next
      return (endPC, count + is.length)

def checkLayout (fs : List Fragment) := layout (fs.map Fragment.pc) fs 0

-- A scale bit must not disappear when falling back to decodePrefix.
theorem scaled_sib_rejected : decode [0x4e, 0x8b, 0x0c, 0x5a] = none := by rfl

theorem negative_rel8 : (do
    let (.reg (.jmpRel32 d), len) ← decode [0xeb, 0xe5] | none
    applyRel32 (0x286 + len) d) = some 0x26d := by rfl

-- The immediate is sign-extended; the memory and 32-bit forms stay unsupported.
theorem imul_imm8 : (do
    let (.imul dst src k, len) ← decode [0x48, 0x6b, 0xf8, 0xe0] | none
    pure (dst, src, k, len)) = some (.rdi, .rax, 0xffffffffffffffe0#64, 4) := by rfl

theorem imul_memory_rejected : (decode [0x48, 0x6b, 0x38, 0x20]).isNone = true := by rfl

theorem imul_narrow_rejected : (decode [0x6b, 0xf8, 0x20]).isNone = true := by rfl

-- Small frames compare stack slots through a signed 8-bit displacement.
theorem cmp_slot_disp8 : (do
    let (.cmpSlot d k, len) ← decode [0x48, 0x81, 0x7d, 0xa0, 0xff, 0xff, 0xff, 0x3f] | none
    let (.cmpSlot d' k', len') ← decode [0x48, 0x83, 0x7d, 0xf0, 0xff] | none
    pure (d, k, len, d', k', len')) =
      some (0x60, 0x3fffffff#64, 8, 0x10, 0xffffffffffffffff#64, 5) := by rfl

end X86_64ScalarSuperoptSem
