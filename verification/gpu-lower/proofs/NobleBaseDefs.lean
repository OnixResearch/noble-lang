/-
  NobleBaseDefs.lean — Pure Minimal-Definition Base Semantics for Option B PCC TCB.

  Strictly definition-only Lean 4.35 module with:
  - ZERO local imports (depends strictly on Lean 4.35 `Init`)
  - ZERO helper theorems, ZERO tactics, ZERO legacy `Cksum` / `Fnv1a` / `RespIndex` definitions
  - ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`

  Distills the canonical Option B specification vocabulary:
  1. Byte-addressed memory & frame preservation (`Mem`, `MemRange`, `memFramePreserved`, LE/BE read/write)
  2. System V AMD64 ABI initial state & span predicates (`MemAbiInitState`, `spanInRanges`, `StackMemDisjoint`)
  3. Portable callee contracts & table extents (`TableExtentSpec`, `EntryExtentPre`, `CalleeContract`, `LinkEntry`)
  4. `StoreWorld` SSA IR & linear-`World` executable semantics (`StoreWorldStmt`, `StoreWorldProg`,
     `StoreWorldEntryPre`, `evalStoreWorldStmt`, `evalStoreWorldProg`, `SWEntryPreSat`)
  5. Instruction-derived constant-time microarchitectural leakage events (`CtLeakEvent`, `CtTrace`,
     `CtSecretIndependent`).
-/

namespace NobleBaseDefs

/-! ============================================================================
    SECTION 1: Byte-Addressed Memory, Range Predicates & Frame Preservation
    ============================================================================ -/

/-- Total byte-addressed 64-bit memory map (`BitVec 64 → UInt8`). -/
abbrev Mem := BitVec 64 → UInt8

/-- Contiguous byte region `(base, byteLen)` in 64-bit address space. -/
abbrev MemRange := BitVec 64 × BitVec 64

/-- Decidable check whether byte address `addr` lies in `[r.1, r.1 + r.2)` (mod 2^64).
Returns `false` for empty ranges (`r.2 = 0`). -/
@[simp] def inRangeB (addr : BitVec 64) (r : MemRange) : Bool :=
  BitVec.ult (addr - r.1) r.2

/-- Propositional membership of byte address `addr` in range `r = (base, byteLen)`. -/
@[simp] def inRange (addr : BitVec 64) (r : MemRange) : Prop :=
  inRangeB addr r = true

/-- Decidable check whether the `width`-byte span `[addr, addr + width)` lies completely
inside `r = (base, byteLen)`. -/
@[simp] def inRangeSpanB (addr : BitVec 64) (width : Nat) (r : MemRange) : Bool :=
  let w := BitVec.ofNat 64 width
  BitVec.ule w r.2 && BitVec.ule (addr - r.1) (r.2 - w)

/-- Decidable check whether `addr` belongs to at least one range in `ranges`. -/
@[simp] def inAnyRangeB (addr : BitVec 64) : List MemRange → Bool
  | [] => false
  | r :: rs => inRangeB addr r || inAnyRangeB addr rs

/-- Decidable check whether the `width`-byte span at `addr` lies completely inside at least
one range in `ranges`. -/
@[simp] def inAnyRangeSpanB (addr : BitVec 64) (width : Nat) : List MemRange → Bool
  | [] => false
  | r :: rs => inRangeSpanB addr width r || inAnyRangeSpanB addr width rs

/-- Non-wrapping precondition for a byte range `(base, byteLen)` in 64-bit unsigned address space:
either empty (`byteLen == 0`) or `base ≤u base + (byteLen - 1)`. -/
@[simp] def noWrapB (r : MemRange) : Bool :=
  (r.2 == 0#64) || BitVec.ule r.1 (r.1 + (r.2 - 1#64))

/-- Decidable disjointness precondition for two non-wrapping byte ranges `r1` and `r2`. -/
@[simp] def rangesDisjointB (r1 r2 : MemRange) : Bool :=
  (r1.2 == 0#64) || (r2.2 == 0#64) ||
  BitVec.ult (r1.1 + (r1.2 - 1#64)) r2.1 ||
  BitVec.ult (r2.1 + (r2.2 - 1#64)) r1.1

/-- Explicit caller-memory frame condition: every byte address outside all `writableRanges`
retains its exact initial value `mem0 addr`. -/
def memFramePreserved (mem0 mem1 : Mem) (writableRanges : List MemRange) : Prop :=
  ∀ addr : BitVec 64, (∀ r ∈ writableRanges, ¬ inRange addr r) → mem1 addr = mem0 addr

/-! ### Little-Endian & Packed Big-Endian Byte-Assembled Memory Operations -/

/-- Read 1 byte (`UInt8`) from memory `m` at `addr`. -/
@[simp] def readU8 (m : Mem) (addr : BitVec 64) : UInt8 :=
  m addr

/-- Read 1 byte as `BitVec 8` from memory `m` at `addr`. -/
@[simp] def readU8Bv (m : Mem) (addr : BitVec 64) : BitVec 8 :=
  (m addr).toBitVec

/-- Read 1 byte from memory `m` at `addr` and zero-extend to `BitVec 64`. -/
@[simp] def readU8Zext64 (m : Mem) (addr : BitVec 64) : BitVec 64 :=
  BitVec.zeroExtend 64 (m addr).toBitVec

/-- Write 1 byte (`UInt8`) to memory `m` at `addr`. -/
@[simp] def writeU8 (m : Mem) (addr : BitVec 64) (v : UInt8) : Mem :=
  fun a => cond (a == addr) v (m a)

/-- Write 1 byte (`BitVec 8`) to memory `m` at `addr`. -/
@[simp] def writeU8Bv (m : Mem) (addr : BitVec 64) (v : BitVec 8) : Mem :=
  writeU8 m addr (UInt8.ofBitVec v)

/-- Read little-endian 16-bit word from memory `m` at `addr`. -/
@[simp] def readU16 (m : Mem) (addr : BitVec 64) : BitVec 16 :=
  let b0 := BitVec.zeroExtend 16 (m addr).toBitVec
  let b1 := BitVec.zeroExtend 16 (m (addr + 1#64)).toBitVec
  b0 ||| (b1 <<< 8#16)

/-- Write little-endian 16-bit word to memory `m` at `addr`. -/
@[simp] def writeU16 (m : Mem) (addr : BitVec 64) (v : BitVec 16) : Mem :=
  let m0 := writeU8Bv m addr (BitVec.extractLsb' 0 8 v)
  writeU8Bv m0 (addr + 1#64) (BitVec.extractLsb' 8 8 v)

/-- Read little-endian 32-bit word from memory `m` at `addr`. -/
@[simp] def readU32 (m : Mem) (addr : BitVec 64) : BitVec 32 :=
  let b0 := BitVec.zeroExtend 32 (m addr).toBitVec
  let b1 := BitVec.zeroExtend 32 (m (addr + 1#64)).toBitVec
  let b2 := BitVec.zeroExtend 32 (m (addr + 2#64)).toBitVec
  let b3 := BitVec.zeroExtend 32 (m (addr + 3#64)).toBitVec
  b0 ||| (b1 <<< 8#32) ||| (b2 <<< 16#32) ||| (b3 <<< 24#32)

/-- Write little-endian 32-bit word to memory `m` at `addr`. -/
@[simp] def writeU32 (m : Mem) (addr : BitVec 64) (v : BitVec 32) : Mem :=
  let m0 := writeU8Bv m addr (BitVec.extractLsb' 0 8 v)
  let m1 := writeU8Bv m0 (addr + 1#64) (BitVec.extractLsb' 8 8 v)
  let m2 := writeU8Bv m1 (addr + 2#64) (BitVec.extractLsb' 16 8 v)
  writeU8Bv m2 (addr + 3#64) (BitVec.extractLsb' 24 8 v)

/-- Read little-endian 64-bit word from memory `m` at `addr`. -/
@[simp] def readU64 (m : Mem) (addr : BitVec 64) : BitVec 64 :=
  let b0 := BitVec.zeroExtend 64 (m addr).toBitVec
  let b1 := BitVec.zeroExtend 64 (m (addr + 1#64)).toBitVec
  let b2 := BitVec.zeroExtend 64 (m (addr + 2#64)).toBitVec
  let b3 := BitVec.zeroExtend 64 (m (addr + 3#64)).toBitVec
  let b4 := BitVec.zeroExtend 64 (m (addr + 4#64)).toBitVec
  let b5 := BitVec.zeroExtend 64 (m (addr + 5#64)).toBitVec
  let b6 := BitVec.zeroExtend 64 (m (addr + 6#64)).toBitVec
  let b7 := BitVec.zeroExtend 64 (m (addr + 7#64)).toBitVec
  b0 ||| (b1 <<< 8#64) ||| (b2 <<< 16#64) ||| (b3 <<< 24#64) |||
  (b4 <<< 32#64) ||| (b5 <<< 40#64) ||| (b6 <<< 48#64) ||| (b7 <<< 56#64)

/-- Write little-endian 64-bit word to memory `m` at `addr`. -/
@[simp] def writeU64 (m : Mem) (addr : BitVec 64) (v : BitVec 64) : Mem :=
  let m0 := writeU8Bv m addr (BitVec.extractLsb' 0 8 v)
  let m1 := writeU8Bv m0 (addr + 1#64) (BitVec.extractLsb' 8 8 v)
  let m2 := writeU8Bv m1 (addr + 2#64) (BitVec.extractLsb' 16 8 v)
  let m3 := writeU8Bv m2 (addr + 3#64) (BitVec.extractLsb' 24 8 v)
  let m4 := writeU8Bv m3 (addr + 4#64) (BitVec.extractLsb' 32 8 v)
  let m5 := writeU8Bv m4 (addr + 5#64) (BitVec.extractLsb' 40 8 v)
  let m6 := writeU8Bv m5 (addr + 6#64) (BitVec.extractLsb' 48 8 v)
  writeU8Bv m6 (addr + 7#64) (BitVec.extractLsb' 56 8 v)

/-- Read packed big-endian 16-bit word from memory `m` at `addr`. -/
@[simp] def readU16BE (m : Mem) (addr : BitVec 64) : BitVec 16 :=
  let b0 := BitVec.zeroExtend 16 (m addr).toBitVec
  let b1 := BitVec.zeroExtend 16 (m (addr + 1#64)).toBitVec
  (b0 <<< 8#16) ||| b1

/-- Read packed big-endian 32-bit word from memory `m` at `addr`. -/
@[simp] def readU32BE (m : Mem) (addr : BitVec 64) : BitVec 32 :=
  let b0 := BitVec.zeroExtend 32 (m addr).toBitVec
  let b1 := BitVec.zeroExtend 32 (m (addr + 1#64)).toBitVec
  let b2 := BitVec.zeroExtend 32 (m (addr + 2#64)).toBitVec
  let b3 := BitVec.zeroExtend 32 (m (addr + 3#64)).toBitVec
  (b0 <<< 24#32) ||| (b1 <<< 16#32) ||| (b2 <<< 8#32) ||| b3

/-- Read packed big-endian 64-bit word from memory `m` at `addr`. -/
@[simp] def readU64BE (m : Mem) (addr : BitVec 64) : BitVec 64 :=
  let b0 := BitVec.zeroExtend 64 (m addr).toBitVec
  let b1 := BitVec.zeroExtend 64 (m (addr + 1#64)).toBitVec
  let b2 := BitVec.zeroExtend 64 (m (addr + 2#64)).toBitVec
  let b3 := BitVec.zeroExtend 64 (m (addr + 3#64)).toBitVec
  let b4 := BitVec.zeroExtend 64 (m (addr + 4#64)).toBitVec
  let b5 := BitVec.zeroExtend 64 (m (addr + 5#64)).toBitVec
  let b6 := BitVec.zeroExtend 64 (m (addr + 6#64)).toBitVec
  let b7 := BitVec.zeroExtend 64 (m (addr + 7#64)).toBitVec
  (b0 <<< 56#64) ||| (b1 <<< 48#64) ||| (b2 <<< 40#64) ||| (b3 <<< 32#64) |||
  (b4 <<< 24#64) ||| (b5 <<< 16#64) ||| (b6 <<< 8#64) ||| b7

/-- Write packed big-endian 16-bit word to memory `m` at `addr`. -/
@[simp] def writeU16BE (m : Mem) (addr : BitVec 64) (v : BitVec 16) : Mem :=
  let m0 := writeU8Bv m addr (BitVec.extractLsb' 8 8 v)
  writeU8Bv m0 (addr + 1#64) (BitVec.extractLsb' 0 8 v)

/-- Write packed big-endian 32-bit word to memory `m` at `addr`. -/
@[simp] def writeU32BE (m : Mem) (addr : BitVec 64) (v : BitVec 32) : Mem :=
  let m0 := writeU8Bv m addr (BitVec.extractLsb' 24 8 v)
  let m1 := writeU8Bv m0 (addr + 1#64) (BitVec.extractLsb' 16 8 v)
  let m2 := writeU8Bv m1 (addr + 2#64) (BitVec.extractLsb' 8 8 v)
  writeU8Bv m2 (addr + 3#64) (BitVec.extractLsb' 0 8 v)

/-- Write packed big-endian 64-bit word to memory `m` at `addr`. -/
@[simp] def writeU64BE (m : Mem) (addr : BitVec 64) (v : BitVec 64) : Mem :=
  let m0 := writeU8Bv m addr (BitVec.extractLsb' 56 8 v)
  let m1 := writeU8Bv m0 (addr + 1#64) (BitVec.extractLsb' 48 8 v)
  let m2 := writeU8Bv m1 (addr + 2#64) (BitVec.extractLsb' 40 8 v)
  let m3 := writeU8Bv m2 (addr + 3#64) (BitVec.extractLsb' 32 8 v)
  let m4 := writeU8Bv m3 (addr + 4#64) (BitVec.extractLsb' 24 8 v)
  let m5 := writeU8Bv m4 (addr + 5#64) (BitVec.extractLsb' 16 8 v)
  let m6 := writeU8Bv m5 (addr + 6#64) (BitVec.extractLsb' 8 8 v)
  writeU8Bv m6 (addr + 7#64) (BitVec.extractLsb' 0 8 v)

/-- Conditional memory blend: selects `mT` if `c = true` else `mE` pointwise. -/
@[simp] def condMem (c : Bool) (mT mE : Mem) : Mem :=
  fun a => cond c (mT a) (mE a)

/-! ============================================================================
    SECTION 2: System V AMD64 ABI Initial State & Extent Span Predicates
    ============================================================================ -/

/-- Full System V AMD64 initial machine register, flag, and readable-memory state at entry. -/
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

/-- Select one of the 4 System V AMD64 integer arguments `(rdi, rsi, rdx, rcx)`. -/
@[simp] def argAt4 (a0 a1 a2 a3 : BitVec 64) : Nat → BitVec 64
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | _ => 0#64

/-- Narrowed-readable span authorization: every byte in `[base, base + len)` lies inside some
range in `ranges`, and `[base, base + len)` does not wrap 64-bit address space. -/
def spanAuthorized (base len : BitVec 64) (ranges : List MemRange) : Prop :=
  noWrapB (base, len) = true ∧
  (∀ off : Nat, off < len.toNat → inAnyRangeSpanB (base + BitVec.ofNat 64 off) 1 ranges = true)

/-- Contiguous single-range containment: `[base, base + len)` does not wrap 64-bit address space
and either is empty (`len = 0`) or lies completely inside a single range in `ranges`. -/
def spanInRanges (base len : BitVec 64) (ranges : List MemRange) : Prop :=
  noWrapB (base, len) = true ∧
  (len = 0#64 ∨ inAnyRangeSpanB base len.toNat ranges = true)

/-- Caller's stack byte range `[rsp0 - stackLimit, rsp0 + 8)`. -/
def stackRange (rsp0 : BitVec 64) (stackLimit : Nat) : MemRange :=
  (rsp0 - BitVec.ofNat 64 stackLimit, BitVec.ofNat 64 (stackLimit + 8))

/-- Explicit stack/memory non-aliasing predicate across all readable and writable ranges. -/
def StackMemDisjoint (rsp0 : BitVec 64) (stackLimit : Nat)
    (readable writable : List MemRange) : Prop :=
  stackLimit + 8 < 2 ^ 64 ∧
  stackLimit ≤ rsp0.toNat ∧
  noWrapB (stackRange rsp0 stackLimit) = true ∧
  (∀ r ∈ readable, noWrapB r = true ∧ rangesDisjointB r (stackRange rsp0 stackLimit) = true) ∧
  (∀ r ∈ writable, noWrapB r = true ∧ rangesDisjointB r (stackRange rsp0 stackLimit) = true)

/-! ============================================================================
    SECTION 3: Portable Table Extents, Callee Contracts & Link Table
    ============================================================================ -/

/-- Masked power-of-two-stride table extent specification (`entry_ptr = base + ((idx & mask) << strideShift)`). -/
structure TableExtentSpec where
  baseArgIdx  : Nat
  maskArgIdx  : Nat
  strideShift : Nat
  maxMask     : Nat
  indirPtrOff : Option Nat := none
  indirLenOff : Option Nat := none
  deriving DecidableEq, Repr

/-- Entry extent precondition descriptor for scalar call programs. -/
structure EntryExtentPre where
  readableConst  : List (Nat × Nat) := []
  writableConst  : List (Nat × Nat) := []
  readableSlices : List (Nat × Nat × Nat) := []
  readableTables : List TableExtentSpec := []
  argBounds      : List (Nat × Nat × Nat) := []
  deriving DecidableEq, Repr

/-- Semantic satisfaction of a readable masked power-of-two-stride table extent. -/
def TableExtentSat (t : TableExtentSpec) (a0 a1 a2 a3 : BitVec 64)
    (mem : Mem) (readable : List MemRange) : Prop :=
  let base := argAt4 a0 a1 a2 a3 t.baseArgIdx
  let mask := argAt4 a0 a1 a2 a3 t.maskArgIdx
  let stride := 2 ^ t.strideShift
  t.strideShift < 30 ∧
  mask.toNat ≤ t.maxMask ∧
  (t.maxMask + 1) * stride < 2 ^ 62 ∧
  spanInRanges base (BitVec.ofNat 64 ((mask.toNat + 1) * stride)) readable ∧
  (match t.indirPtrOff, t.indirLenOff with
   | some pOff, some lOff =>
     ∀ idx : Nat, idx ≤ mask.toNat →
       let ep := base + BitVec.ofNat 64 (idx * stride)
       let epPtr := readU64 mem (ep + BitVec.ofNat 64 pOff)
       let epLen := readU64 mem (ep + BitVec.ofNat 64 lOff)
       epLen.toNat < 2 ^ 62 → spanInRanges epPtr epLen readable
   | _, _ => True)

/-- Semantic meaning of `EntryExtentPre` on raw System V AMD64 arguments. -/
def EntryPreSatRaw (pre : EntryExtentPre)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) (readable writable : List MemRange) : Prop :=
  (∀ p ∈ pre.readableConst,
    p.2 < 2 ^ 62 ∧ spanInRanges (argAt4 a0 a1 a2 a3 p.1) (BitVec.ofNat 64 p.2) readable) ∧
  (∀ p ∈ pre.writableConst,
    p.2 < 2 ^ 62 ∧ noWrapB (argAt4 a0 a1 a2 a3 p.1, BitVec.ofNat 64 p.2) = true ∧
    (argAt4 a0 a1 a2 a3 p.1, BitVec.ofNat 64 p.2) ∈ writable) ∧
  (∀ s ∈ pre.readableSlices,
    s.2.2 < 2 ^ 62 ∧
    (argAt4 a0 a1 a2 a3 s.2.1).toNat ≤ s.2.2 ∧
    spanInRanges (argAt4 a0 a1 a2 a3 s.1) (argAt4 a0 a1 a2 a3 s.2.1) readable) ∧
  (∀ t ∈ pre.readableTables, TableExtentSat t a0 a1 a2 a3 mem readable) ∧
  (∀ b ∈ pre.argBounds,
    b.2.1 ≤ (argAt4 a0 a1 a2 a3 b.1).toNat ∧ (argAt4 a0 a1 a2 a3 b.1).toNat ≤ b.2.2)

/-- Semantic meaning of `EntryExtentPre` on an ABI initial state and writable ranges. -/
def EntryPreSat (pre : EntryExtentPre) (init : MemAbiInitState) (writable : List MemRange) : Prop :=
  EntryPreSatRaw pre init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable

/-- Pure definition-only behavioral contract for a separately verified callee. -/
structure CalleeContract where
  fnHash           : String
  arity            : Nat
  precond          : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → List MemRange → List MemRange → Prop
  specRet          : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → BitVec 64
  specMem          : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → Mem
  calleeStackBytes : Nat
  calleeFuel       : Nat → Nat
  arity_ok         :
    ∀ a0 a1 a2 a3 b0 b1 b2 b3 mem r w,
      (0 < arity → a0 = b0) →
      (1 < arity → a1 = b1) →
      (2 < arity → a2 = b2) →
      (3 < arity → a3 = b3) →
      (precond a0 a1 a2 a3 mem r w ↔ precond b0 b1 b2 b3 mem r w) ∧
      specRet a0 a1 a2 a3 mem = specRet b0 b1 b2 b3 mem ∧
      specMem a0 a1 a2 a3 mem = specMem b0 b1 b2 b3 mem
  entryPre         : Option EntryExtentPre := none
  entryPre_sound   :
    ∀ pre a0 a1 a2 a3 mem r w,
      entryPre = some pre →
      EntryPreSatRaw pre a0 a1 a2 a3 mem r w →
      precond a0 a1 a2 a3 mem r w

/-- Link-table entry pairing a call target offset with a certified `CalleeContract`. -/
structure LinkEntry where
  targetOff : Nat
  contract  : CalleeContract

/-- Target-address lookup environment for compositional calls. -/
abbrev LinkEnv := BitVec 64 → Option CalleeContract

def mkLinkEnv (table : List LinkEntry) : LinkEnv :=
  fun target =>
    match table.find? (fun e => BitVec.ofNat 64 e.targetOff == target) with
    | some e => some e.contract
    | none   => none

def linkTargetsDistinctAux : List LinkEntry → List Nat → Bool
  | [], _ => true
  | e :: es, seen =>
    (e.targetOff < 2 ^ 31) &&
    (e.contract.arity ≤ 4) &&
    !(seen.contains e.targetOff) &&
    linkTargetsDistinctAux es (e.targetOff :: seen)

def linkTableWellFormed (table : List LinkEntry) : Bool :=
  linkTargetsDistinctAux table []

/-! ============================================================================
    SECTION 4: `StoreWorld` SSA IR, Linear-`World` Semantics & Entry Preconditions
    ============================================================================ -/

/-- 64-bit scalar binary operations matching x86-64 hardware semantics. -/
inductive ScalarBinOp where
  | add | sub | mul | band | bor | bxor | shl | shr
  | eq  | ne  | ult | ule  | slt | sle
  deriving DecidableEq, Repr

/-- Width selector for memory loads. -/
inductive LoadWidth where
  | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr

@[simp] def LoadWidth.byteWidth : LoadWidth → Nat
  | .u8  => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 8

/-- Width selector for mutable little-endian and packed big-endian stores. -/
inductive StoreWidth where
  | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr

@[simp] def StoreWidth.byteWidth : StoreWidth → Nat
  | .u8  => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 8

/-- Memory region class tag on every load/store (`ram | mmioVolatile`). -/
inductive MemRegionClass where
  | ram
  | mmioVolatile
  deriving DecidableEq, Repr

/-- Exact 64-bit scalar binary operation semantics (including `cl & 63` shift masking). -/
@[simp] def evalScalarBinOp (op : ScalarBinOp) (a b : BitVec 64) : BitVec 64 :=
  match op with
  | .add  => a + b
  | .sub  => a - b
  | .mul  => a * b
  | .band => a &&& b
  | .bor  => a ||| b
  | .bxor => a ^^^ b
  | .shl  => a <<< (b.toNat % 64)
  | .shr  => a >>> (b.toNat % 64)
  | .eq   => if a == b then 1#64 else 0#64
  | .ne   => if a != b then 1#64 else 0#64
  | .ult  => if BitVec.ult a b then 1#64 else 0#64
  | .ule  => if BitVec.ule a b then 1#64 else 0#64
  | .slt  => if BitVec.slt a b then 1#64 else 0#64
  | .sle  => if BitVec.sle a b then 1#64 else 0#64

@[simp] def readLoadWidth (mem : Mem) (addr : BitVec 64) : LoadWidth → BitVec 64
  | .u8  => BitVec.zeroExtend 64 (readU8Bv mem addr)
  | .u16 => BitVec.zeroExtend 64 (readU16 mem addr)
  | .u32 => BitVec.zeroExtend 64 (readU32 mem addr)
  | .u64 => readU64 mem addr

@[simp] def readLoadWidthBE (mem : Mem) (addr : BitVec 64) : LoadWidth → BitVec 64
  | .u8  => BitVec.zeroExtend 64 (readU8Bv mem addr)
  | .u16 => BitVec.zeroExtend 64 (readU16BE mem addr)
  | .u32 => BitVec.zeroExtend 64 (readU32BE mem addr)
  | .u64 => readU64BE mem addr

@[simp] def writeStoreWidth (mem : Mem) (addr : BitVec 64) : StoreWidth → BitVec 64 → Mem
  | .u8,  v => writeU8Bv mem addr (BitVec.extractLsb' 0 8 v)
  | .u16, v => writeU16 mem addr (BitVec.extractLsb' 0 16 v)
  | .u32, v => writeU32 mem addr (BitVec.extractLsb' 0 32 v)
  | .u64, v => writeU64 mem addr v

@[simp] def writeStoreWidthBE (mem : Mem) (addr : BitVec 64) : StoreWidth → BitVec 64 → Mem
  | .u8,  v => writeU8Bv mem addr (BitVec.extractLsb' 0 8 v)
  | .u16, v => writeU16BE mem addr (BitVec.extractLsb' 0 16 v)
  | .u32, v => writeU32BE mem addr (BitVec.extractLsb' 0 32 v)
  | .u64, v => writeU64BE mem addr v

/-- Explicit linear `World` state threaded through `StoreWorld` execution. -/
structure World where
  mem : Mem

/-- Canonical stateful `StoreWorld` statement AST. -/
inductive StoreWorldStmt where
  | nop
  | setConst (dst : Nat) (imm : BitVec 64)
  | copy     (dst src : Nat)
  | binOp    (op : ScalarBinOp) (dst lhs rhs : Nat)
  | load     (rc : MemRegionClass) (w : LoadWidth) (dst base idx : Nat)
  | loadBE   (rc : MemRegionClass) (w : LoadWidth) (dst base idx : Nat)
  | store    (rc : MemRegionClass) (w : StoreWidth) (base idx val : Nat)
  | storeBE  (rc : MemRegionClass) (w : StoreWidth) (base idx val : Nat)
  | call     (dst : Nat) (calleeIdx : Nat) (calleeHash : String) (args : List Nat)
  | callSW   (dst : Nat) (calleeIdx : Nat) (calleeHash : String) (args : List Nat)
  | ifNz     (cond : Nat) (thenBody elseBody : StoreWorldStmt)
  | forLoop  (countSlot iterSlot : Nat) (body : StoreWorldStmt)
  | pair     (s1 s2 : StoreWorldStmt)
  deriving DecidableEq, Repr

/-- Build a balanced binary `pair` tree from a statement list (`O(log N)` AST depth). -/
def seqSWStmtsFuel : Nat → List StoreWorldStmt → StoreWorldStmt
  | _, [] => .nop
  | _, [s] => s
  | 0, s :: ss => ss.foldl StoreWorldStmt.pair s
  | fuel + 1, ss =>
    let mid := ss.length / 2
    .pair (seqSWStmtsFuel fuel (ss.take mid)) (seqSWStmtsFuel fuel (ss.drop mid))

def seqSWStmts (ss : List StoreWorldStmt) : StoreWorldStmt :=
  seqSWStmtsFuel 16 ss

/-- Complete `StoreWorld` SSA program record. -/
structure StoreWorldProg where
  numSlots      : Nat
  frameBytes    : Nat
  body          : StoreWorldStmt
  retSlot       : Nat
  requiresWorld : Bool := true
  deriving DecidableEq, Repr

/-- Total slot-value environment (`slotIdx → BitVec 64`). -/
abbrev SlotEnv := Nat → BitVec 64

@[simp] def updateSlot (env : SlotEnv) (s : Nat) (v : BitVec 64) : SlotEnv :=
  fun k => if k == s then v else env k

@[simp] def initSlotEnv (a0 a1 a2 a3 : BitVec 64) : SlotEnv :=
  fun k =>
    match k with
    | 0 => a0
    | 1 => a1
    | 2 => a2
    | 3 => a3
    | _ => 0#64

@[simp] def evalArgAt (env : SlotEnv) (args : List Nat) (i : Nat) : BitVec 64 :=
  match args[i]? with
  | some s => env s
  | none   => 0#64

/-- Pure executable iteration helper threading linear `World` across `forLoop` iterations. -/
def evalSWForIter (step : BitVec 64 → SlotEnv → World → SlotEnv × World)
    (base : Nat) : Nat → SlotEnv → World → SlotEnv × World
  | 0, env, w => (env, w)
  | k + 1, env, w =>
    let (env1, w1) := step (BitVec.ofNat 64 base) env w
    evalSWForIter step (base + 1) k env1 w1

/-- Pure executable linear-`World` semantics of `StoreWorldStmt` against `linkTable`. -/
def evalStoreWorldStmt (linkTable : List LinkEntry) :
    StoreWorldStmt → SlotEnv → World → SlotEnv × World
  | .nop, env, w => (env, w)
  | .setConst dst imm, env, w => (updateSlot env dst imm, w)
  | .copy dst src, env, w => (updateSlot env dst (env src), w)
  | .binOp op dst lhs rhs, env, w =>
    (updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs)), w)
  | .load _ lw dst base idx, env, w =>
    (updateSlot env dst (readLoadWidth w.mem (env base + env idx) lw), w)
  | .loadBE _ lw dst base idx, env, w =>
    (updateSlot env dst (readLoadWidthBE w.mem (env base + env idx) lw), w)
  | .store _ sw base idx val, env, w =>
    (env, { mem := writeStoreWidth w.mem (env base + env idx) sw (env val) })
  | .storeBE _ sw base idx val, env, w =>
    (env, { mem := writeStoreWidthBE w.mem (env base + env idx) sw (env val) })
  | .call dst calleeIdx _ args, env, w
  | .callSW dst calleeIdx _ args, env, w =>
    match linkTable[calleeIdx]? with
    | some e =>
      let a0 := evalArgAt env args 0
      let a1 := evalArgAt env args 1
      let a2 := evalArgAt env args 2
      let a3 := evalArgAt env args 3
      (updateSlot env dst (e.contract.specRet a0 a1 a2 a3 w.mem),
       { mem := e.contract.specMem a0 a1 a2 a3 w.mem })
    | none => (env, w)
  | .ifNz cond thenBody elseBody, env, w =>
    if env cond != 0#64 then
      evalStoreWorldStmt linkTable thenBody env w
    else
      evalStoreWorldStmt linkTable elseBody env w
  | .forLoop countSlot iterSlot body, env, w =>
    let cnt := (env countSlot).toNat
    let env0 := updateSlot env iterSlot 0#64
    let stepFn := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (e1, w1) := evalStoreWorldStmt linkTable body e w0
      (updateSlot e1 iterSlot (i + 1#64), w1)
    evalSWForIter stepFn 0 cnt env0 w
  | .pair s1 s2, env, w =>
    let (env1, w1) := evalStoreWorldStmt linkTable s1 env w
    evalStoreWorldStmt linkTable s2 env1 w1

/-- Pure executable semantics of a `StoreWorldProg` returning `(retVal, finalMem)`. -/
def evalStoreWorldProg (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) : BitVec 64 × Mem :=
  let (env1, w1) := evalStoreWorldStmt linkTable prog.body (initSlotEnv a0 a1 a2 a3) { mem := mem }
  (env1 prog.retSlot, w1.mem)

/-- Entry extent preconditions for a `StoreWorldProg`. -/
structure StoreWorldEntryPre where
  readableConst  : List (Nat × Nat) := []
  writableConst  : List (Nat × Nat) := []
  readableSlices : List (Nat × Nat × Nat) := []
  writableTables : List TableExtentSpec := []
  argBounds      : List (Nat × Nat × Nat) := []
  hasWorldToken  : Bool := true
  deriving DecidableEq, Repr

/-- Semantic satisfaction of a writable masked power-of-two-stride table extent. -/
def WritableTableExtentSat (t : TableExtentSpec) (a0 a1 a2 a3 : BitVec 64)
    (readable writable : List MemRange) : Prop :=
  let base := argAt4 a0 a1 a2 a3 t.baseArgIdx
  let mask := argAt4 a0 a1 a2 a3 t.maskArgIdx
  let stride := 2 ^ t.strideShift
  t.strideShift < 30 ∧
  mask.toNat ≤ t.maxMask ∧
  (t.maxMask + 1) * stride < 2 ^ 62 ∧
  spanInRanges base (BitVec.ofNat 64 ((mask.toNat + 1) * stride)) readable ∧
  spanInRanges base (BitVec.ofNat 64 ((mask.toNat + 1) * stride)) writable

/-- Semantic meaning of `StoreWorldEntryPre` on raw System V AMD64 arguments. -/
def SWEntryPreSatRaw (pre : StoreWorldEntryPre)
    (a0 a1 a2 a3 : BitVec 64) (readable writable : List MemRange) : Prop :=
  (∀ p ∈ pre.readableConst,
    p.2 < 2 ^ 62 ∧ spanInRanges (argAt4 a0 a1 a2 a3 p.1) (BitVec.ofNat 64 p.2) readable) ∧
  (∀ p ∈ pre.writableConst,
    p.2 < 2 ^ 62 ∧
    spanInRanges (argAt4 a0 a1 a2 a3 p.1) (BitVec.ofNat 64 p.2) readable ∧
    spanInRanges (argAt4 a0 a1 a2 a3 p.1) (BitVec.ofNat 64 p.2) writable) ∧
  (∀ s ∈ pre.readableSlices,
    s.2.2 < 2 ^ 62 ∧
    (argAt4 a0 a1 a2 a3 s.2.1).toNat ≤ s.2.2 ∧
    spanInRanges (argAt4 a0 a1 a2 a3 s.1) (argAt4 a0 a1 a2 a3 s.2.1) readable) ∧
  (∀ t ∈ pre.writableTables, WritableTableExtentSat t a0 a1 a2 a3 readable writable) ∧
  (∀ b ∈ pre.argBounds,
    b.2.1 ≤ (argAt4 a0 a1 a2 a3 b.1).toNat ∧ (argAt4 a0 a1 a2 a3 b.1).toNat ≤ b.2.2)

/-- Semantic meaning of `StoreWorldEntryPre` on an ABI initial state and writable ranges. -/
def SWEntryPreSat (pre : StoreWorldEntryPre) (init : MemAbiInitState)
    (writable : List MemRange) : Prop :=
  SWEntryPreSatRaw pre init.rdi init.rsi init.rdx init.rcx init.readable writable

/-! ============================================================================
    SECTION 5: Instruction-Derived Constant-Time Leakage Events
    ============================================================================ -/

/-- Exact microarchitectural leakage event emitted directly from each decoded x86-64 instruction
(PC fetch, branch direction, load address/width, store address/width). -/
inductive CtLeakEvent where
  | fetchPc (pc : Nat)
  | branch (pc : Nat) (taken : Bool)
  | memLoad (addr : BitVec 64) (widthBytes : Nat)
  | memStore (addr : BitVec 64) (widthBytes : Nat)
  deriving DecidableEq, Repr

/-- Sequence of microarchitectural leakage events emitted across an execution. -/
abbrev CtTrace := List CtLeakEvent

/-- Relational constant-time security predicate: any two inputs agreeing on public observations
emit identical microarchitectural leakage traces. -/
def CtSecretIndependent {Input : Type} (publicEq : Input → Input → Prop)
    (traceOf : Input → Option CtTrace) : Prop :=
  ∀ x y, publicEq x y → traceOf x = traceOf y

end NobleBaseDefs
