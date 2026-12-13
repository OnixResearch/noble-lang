import X86_64RegAllocSem

/-!
Scalar superopt fragments. Use the regalloc register, ALU, condition-code and
immediate decoders. Decode memory operands here: the index must be unscaled,
mod=00 base=5 is not a GPR, and a disp8 is signed (including -128). A SIB
index of 100 without REX.X means no index, which is how `r12`-based operands
are encoded. No RIP addressing, calls, SIMD or implicit instruction padding.
The three-operand `imul r64, r64, imm8` is decoded here only in its register
form with REX.W. Besides byte and qword accesses, 32-bit loads zero-extend,
`movzwl` loads 16 bits, 32- and 16-bit stores keep the low bytes, and a
32-bit register move zero-extends. A byte store without REX may only name
`al`, `cl`, `dl` or `bl`. A fragment may end at any instruction boundary
but control transfer must be its last instruction.
-/
set_option autoImplicit false
namespace X86_64ScalarSuperoptSem
open X86_64RegAllocSem

abbrev W := BitVec 64

structure Address where
  base : Gpr
  index : Option Gpr
  disp : W
  deriving Repr, DecidableEq

/-- Narrow memory widths. -/
inductive Width where
  | w16
  | w32
  deriving Repr, DecidableEq

def Width.bytes : Width → Nat
  | .w16 => 2
  | .w32 => 4

inductive Inst where
  | reg (i : X86Inst)
  | load (byteOp : Bool) (dst : Gpr) (a : Address)
  | store (byteOp : Bool) (a : Address) (src : Gpr)
  | lea (dst : Gpr) (a : Address)
  | cmpSlot (offset : Nat) (imm : W)
  | imul (dst src : Gpr) (imm : W)
  /-- `movl`/`movzwl` from memory: zero-extended. -/
  | loadZ (w : Width) (dst : Gpr) (a : Address)
  /-- `movl`/`movw` to memory: the low bytes. -/
  | storeN (w : Width) (a : Address) (src : Gpr)
  /-- `movl` between registers: zero-extended. -/
  | mov32 (dst src : Gpr)
  deriving Repr, DecidableEq

private def addr (rex m : UInt8) (tail : List UInt8) : Option (Address × Nat) := do
  let mode := m >>> 6
  guard (mode != 3)
  let rm := m &&& 7
  let (b, i, n) ← if rm == 4 then do
      let sib ← tail.head?
      guard (sib >>> 6 == 0)
      let idx ← if sib >>> 3 == 4 && rex &&& 2 == 0 then pure none
        else (Gpr.ofExtLow3 (rex &&& 2 != 0) (sib >>> 3)).map some
      pure (sib &&& 7, idx, 1)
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
  | op :: m :: _ =>
    if (op == 0x89 || op == 0x8b) && !wide && m >>> 6 == 3 then do
      let reg ← Gpr.ofExtLow3 (rex &&& 4 != 0) (m >>> 3)
      let rm ← Gpr.ofExtLow3 (rex &&& 1 != 0) m
      some (if op == 0x89 then .mov32 rm reg else .mov32 reg rm, n+2)
    else none
  | _ => none

private def memory (rex : UInt8) (n : Nat) (bs : List UInt8) : Option (Inst × Nat) := do
  let (op, m, tail, len) ← match bs with
    | 0x0f :: 0xb6 :: m :: t => some (0xb6, m, t, n+3)
    | 0x0f :: 0xb7 :: m :: t => some (0xb7, m, t, n+3)
    | op :: m :: t => some (op, m, t, n+2)
    | _ => none
  let r ← Gpr.ofExtLow3 (rex &&& 4 != 0) (m >>> 3)
  let (a, k) ← addr rex m tail
  let i ← match op, rex &&& 8 != 0 with
    | 0x8d, true => some (Inst.lea r a)
    | 0x8b, true => some (.load false r a)
    | 0x89, true => some (.store false a r)
    | 0x8b, false => some (.loadZ .w32 r a)
    | 0x89, false => some (.storeN .w32 a r)
    | 0xb6, false => if bs.head? == some 0x0f then some (.load true r a) else none
    | 0xb7, _ => if bs.head? == some 0x0f then some (.loadZ .w16 r a) else none
    | 0x88, false => if n == 1 || (m >>> 3) &&& 7 < 4 then some (.store true a r) else none
    | _, _ => none
  return (i, len+k)

/-- `66 [REX] 89 /r`: a 16-bit store. -/
private def narrow (bs : List UInt8) : Option (Inst × Nat) := do
  let (rex, n, t) := match bs with
    | r :: t => if r &&& 0xf0 == 0x40 then (r, 1, t) else (0, 0, bs)
    | [] => (0, 0, [])
  guard (rex &&& 8 == 0)
  match t with
  | 0x89 :: m :: tail =>
    let r ← Gpr.ofExtLow3 (rex &&& 4 != 0) (m >>> 3)
    let (a, k) ← addr rex m tail
    some (.storeN .w16 a r, n + 3 + k)
  | _ => none

def decode (bs : List UInt8) : Option (Inst × Nat) := do
  match bs with
  | 0xeb :: d :: _ => some (.reg (.jmpRel32 (d.toBitVec.signExtend 32)), 2)
  | 0x66 :: rest => narrow rest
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

-- `movq 8(%r12), %rax`: SIB index 100 without REX.X is no index.
theorem r12_base : (do
    let (.load false r ⟨b, i, d⟩, len) ← decode [0x49, 0x8b, 0x44, 0x24, 0x08] | none
    pure (r, b, i.isNone, d, len)) = some (.rax, .r12, true, 0x8#64, 5) := by rfl

-- REX.X turns index 100 into r12.
theorem r12_index : (do
    let (.load false r ⟨b, some i, d⟩, len) ← decode [0x4a, 0x8b, 0x04, 0x20] | none
    pure (r, b, i, d, len)) = some (.rax, .rax, .r12, 0x0#64, 4) := by rfl

-- 32-bit loads zero-extend; 32-bit stores keep the low bytes.
theorem movl_memory : (do
    let (.loadZ .w32 r ⟨b, none, d⟩, len) ← decode [0x8b, 0x47, 0x04] | none
    let (.storeN .w32 ⟨b', some i, _⟩ r', len') ← decode [0x44, 0x89, 0x04, 0x17] | none
    pure (r, b, d, len, b', i, r', len')) =
      some (.rax, .rdi, 0x4#64, 3, .rdi, .rdx, .r8, 4) := by rfl

theorem movl_registers : (do
    let (.mov32 d s, len) ← decode [0x89, 0xc1] | none
    let (.mov32 d' s', len') ← decode [0x45, 0x8b, 0xc8] | none
    pure (d, s, len, d', s', len')) = some (.rcx, .rax, 2, .r9, .r8, 3) := by rfl

theorem word_accesses : (do
    let (.loadZ .w16 r ⟨b, none, _⟩, len) ← decode [0x0f, 0xb7, 0x06] | none
    let (.storeN .w16 ⟨b', none, d'⟩ r', len') ← decode [0x66, 0x89, 0x47, 0x02] | none
    let (.storeN .w16 ⟨b'', none, _⟩ r'', len'') ← decode [0x66, 0x41, 0x89, 0x00] | none
    pure (r, b, len, b', d', r', len', b'', r'', len'')) =
      some (.rax, .rsi, 3, .rdi, 0x2#64, .rax, 4, .r8, .rax, 4) := by rfl

-- A byte store without REX may name al, cl, dl or bl, never ah .. bh.
theorem byte_store_legacy : (do
    let (.store true ⟨b, _, _⟩ r, len) ← decode [0x88, 0x0f] | none
    pure (b, r, len)) = some (.rdi, .rcx, 2) := by rfl

theorem byte_store_high_rejected : decode [0x88, 0x27] = none := by rfl

-- 66-prefixed loads and REX.W 16-bit stores stay unsupported.
theorem word_load_rejected : decode [0x66, 0x8b, 0x07] = none := by rfl

theorem word_store_wide_rejected : decode [0x66, 0x48, 0x89, 0x07] = none := by rfl

end X86_64ScalarSuperoptSem
