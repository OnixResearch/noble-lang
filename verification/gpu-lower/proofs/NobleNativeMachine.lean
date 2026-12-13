import X86_64ScalarSuperoptSem

/-!
Deterministic execution for byte-levenshtein/v1 superopt kernels: a SysV leaf
taking `ctx` (two u64 input offsets, then scratch), the immutable input `io`,
and the lengths `m` and `n`. These are the rules of `NobleBlocksMachine` with
the image, the frame below `rbp` and the scratch size taken from a `Layout`.
`NobleNativeBlocksBridge` shows that the Blocks layout reproduces
`NobleBlocksMachine` exactly.

Only aligned stack qwords inside the frame are addressable. A stack word or
scratch byte not written in this call cannot be read. The first failure is
sticky and prevents the fragment committing. Flags come only from cmp and test.
-/
set_option autoImplicit false
namespace NobleByteLev.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem

abbrev w (n : Nat) : W := BitVec.ofNat 64 n

/-- The kernel pushes six callee-saved registers (48 bytes), then reserves
`locals` bytes below `rbp`. The scratch size depends only on `m`. -/
structure Layout where
  image : List Fragment
  locals : Nat
  space : Nat → Nat

def Layout.frame (L : Layout) : Nat := 48 + L.locals

structure Call where
  regs : RegFile
  stackMem0 : Mem
  input : Array UInt8
  xo : Nat
  yo : Nat
  m : Nat
  n : Nat

def Call.ctx (a : Call) := a.regs .rdi
def Call.io (a : Call) := a.regs .rsi
def Call.sp (a : Call) := a.regs .rsp
def Call.base (a : Call) := a.ctx + 16
def Call.xptr (a : Call) := a.io + w a.xo
def Call.yptr (a : Call) := a.io + w a.yo
def Call.x (a : Call) : List UInt8 := (a.input.toList.drop a.xo).take a.m
def Call.y (a : Call) : List UInt8 := (a.input.toList.drop a.yo).take a.n

def apart (a n b m : Nat) : Bool := a+n ≤ b || b+m ≤ a

/-- Shorter-first spans in bounds, scratch for the shorter length, aligned
entry stack, and disjoint context, input and stack regions. -/
def valid (L : Layout) (a : Call) : Bool :=
  let ctx := a.ctx.toNat
  let src := a.io.toNat
  let sp := a.sp.toNat
  let size := 16 + L.space a.m
  let len := a.input.size
  (a.regs .rdx).toNat == a.m && (a.regs .rcx).toNat == a.n &&
  a.m ≤ a.n && a.n ≤ 1073741823 && a.xo + a.m ≤ len && a.yo + a.n ≤ len &&
  L.frame ≤ sp && sp % 16 == 8 && sp + 8 < 2^64 && ctx + size ≤ 2^64 && src + len ≤ 2^64 &&
  apart ctx size src len && apart ctx size (sp-L.frame) (L.frame+8) &&
  apart src len (sp-L.frame) (L.frame+8)

structure Cpu where
  pc : Nat
  r : RegFile
  flags : Option X86Flags
  stack : Nat → Option W -- indexed by byte distance below entry RSP
  scratch : Array (Option UInt8)
  returned : Option W
  ok : Bool

def entry (L : Layout) (a : Call) : Cpu :=
  ⟨0, a.regs, none, fun _ => none, Array.replicate (L.space a.m) none, none, true⟩

def Cpu.slot (s : Cpu) (d : Nat) : W := (s.stack (48+d)).getD 0

def put (s : Cpu) (r : Gpr) (v : W) : Cpu := {s with r := updateReg s.r r v}
def requireB (s : Cpu) (b : Bool) : Cpu := {s with ok := s.ok && b}
def arith (s : Cpu) (r : Gpr) (v : W) : Cpu := {put s r v with flags := none}
def save (s : Cpu) (k : Nat) (v : W) : Cpu :=
  {s with stack := fun i => if i == k then some v else s.stack i}

def inFrame (L : Layout) (a : Call) (s : Cpu) (d : Nat) : Bool :=
  s.r .rbp == a.sp - 48 && s.r .rsp == a.sp - w L.frame && 8 ≤ d && d ≤ L.locals && d % 8 == 0

def readSlot (L : Layout) (a : Call) (s : Cpu) (d : Nat) : Cpu :=
  requireB s (inFrame L a s d && (s.stack (48+d)).isSome)

def effective (s : Cpu) (p : Address) : W :=
  let base := match p.index with
    | none => s.r p.base
    | some i => s.r p.base + s.r i
  if p.disp == 0 then base else base + p.disp

def loadBytes (buf : Array (Option UInt8)) (i : Nat) : Nat → Option W
  | 0 => some 0
  | k+1 => do
    let b ← buf[i+k]?.join
    let prev ← loadBytes buf i k
    return prev ||| (b.toBitVec.setWidth 64 <<< (8*k))

def writeBytes (i : Nat) (v : W) : Nat → Array (Option UInt8) → Array (Option UInt8)
  | 0, buf => buf
  | k+1, buf => writeBytes i v k (buf.setIfInBounds (i+k) (some (v >>> (8*k)).toNat.toUInt8))

def loadHeap (a : Call) (s : Cpu) (addr : W) (byteOp : Bool) : Option W :=
  let j := addr.toNat
  let ctx := a.ctx.toNat
  if !byteOp && j == ctx then some (BitVec.ofNat 64 a.xo)
  else if !byteOp && j == ctx+8 then some (BitVec.ofNat 64 a.yo)
  else if byteOp && a.io.toNat ≤ j && j < a.io.toNat + a.input.size then
    a.input[j-a.io.toNat]?.map fun b => b.toBitVec.setWidth 64
  else if ctx+16 ≤ j then loadBytes s.scratch (j-(ctx+16)) (if byteOp then 1 else 8)
  else none

def storeHeap (a : Call) (s : Cpu) (addr v : W) (byteOp : Bool) : Cpu :=
  let start := a.ctx.toNat + 16
  let j := addr.toNat
  let n := if byteOp then 1 else 8
  if start ≤ j && j+n ≤ start + s.scratch.size then
    {s with scratch := writeBytes (j-start) v n s.scratch}
  else {s with ok := false}

/-- `n` little-endian input bytes from offset `i`. -/
def loadInput (a : Call) (i : Nat) : Nat → Option W
  | 0 => some 0
  | k+1 => do
    let b ← a.input[i+k]?
    let prev ← loadInput a i k
    return prev ||| (b.toBitVec.setWidth 64 <<< (8*k))

/-- An `n`-byte little-endian read from the call's regions: the two header
qwords, input reads of at most four bytes, scratch reads of any width.
`loadHeap` is the one- and eight-byte case (`loadAt_byte`, `loadAt_qword`). -/
def loadAt (a : Call) (s : Cpu) (addr : W) (n : Nat) : Option W :=
  let j := addr.toNat
  let ctx := a.ctx.toNat
  if n == 8 && j == ctx then some (BitVec.ofNat 64 a.xo)
  else if n == 8 && j == ctx+8 then some (BitVec.ofNat 64 a.yo)
  else if n ≤ 4 && a.io.toNat ≤ j && j < a.io.toNat + a.input.size then
    loadInput a (j-a.io.toNat) n
  else if ctx+16 ≤ j then loadBytes s.scratch (j-(ctx+16)) n
  else none

/-- An `n`-byte little-endian write; only scratch is writable. `storeHeap` is
the one- and eight-byte case (`storeAt_legacy`). -/
def storeAt (a : Call) (s : Cpu) (addr v : W) (n : Nat) : Cpu :=
  let start := a.ctx.toNat + 16
  let j := addr.toNat
  if start ≤ j && j+n ≤ start + s.scratch.size then
    {s with scratch := writeBytes (j-start) v n s.scratch}
  else {s with ok := false}

theorem loadAt_qword (a : Call) (s : Cpu) (addr : W) : loadAt a s addr 8 = loadHeap a s addr false := by
  simp [loadAt, loadHeap]

theorem loadAt_byte (a : Call) (s : Cpu) (addr : W) : loadAt a s addr 1 = loadHeap a s addr true := by
  simp only [loadAt, loadHeap]
  by_cases hr : a.io.toNat ≤ addr.toNat ∧ addr.toNat < a.io.toNat + a.input.size
  · simp only [hr, loadInput]
    cases a.input[addr.toNat - a.io.toNat]? <;> simp
  · simp [hr]

theorem storeAt_legacy (a : Call) (s : Cpu) (addr v : W) (b : Bool) :
    storeAt a s addr v (if b then 1 else 8) = storeHeap a s addr v b := rfl

def branch (s : Cpu) (d : BitVec 32) : Cpu :=
  match applyRel32 s.pc d with
  | some pc => {s with pc}
  | none => {s with ok := false}

def regOp (a : Call) (s : Cpu) : X86Inst → Cpu
  | .pushReg r =>
    let sp := s.r .rsp - 8
    let d := a.sp.toNat - sp.toNat
    save (requireB (put s .rsp sp) (8 ≤ d && d ≤ 48 && d % 8 == 0)) d (s.r r)
  | .popReg r =>
    let d := a.sp.toNat - (s.r .rsp).toNat
    let v := s.stack d
    let t := put (put s .rsp (s.r .rsp + 8)) r (v.getD 0)
    requireB t (8 ≤ d && d ≤ 48 && d % 8 == 0 && v.isSome)
  | .movRR r q => put s r (s.r q)
  | .movImm64 r w => put s r w
  | .movImm32Z r w => put s r (w.setWidth 64)
  | .movImm32S r w => put s r (w.signExtend 64)
  | .xorSelf32 r => arith s r 0
  | .aluRR op r q => arith s r (evalAluOp op (s.r r) (s.r q))
  | .aluRI8 op r v => arith s r (evalAluOp op (s.r r) (v.signExtend 64))
  | .aluRI32 op r v => arith s r (evalAluOp op (s.r r) (v.signExtend 64))
  | .imulRR r q => arith s r (s.r r * s.r q)
  | .shiftCl op r => arith s r (evalShiftOp op (s.r r) (s.r .rcx).toNat)
  | .shiftImm8 op r n => arith s r (evalShiftOp op (s.r r) n.toNat)
  | .cmpRR r q => {s with flags := some (flagsOfSub (s.r r) (s.r q))}
  | .cmpRI8 r v => {s with flags := some (flagsOfSub (s.r r) (v.signExtend 64))}
  | .cmpRI32 r v => {s with flags := some (flagsOfSub (s.r r) (v.signExtend 64))}
  | .testSelf r => {s with flags := some (flagsOfTest (s.r r))}
  | .incReg r => arith s r (s.r r + 1)
  | .setccAl cc =>
    let bit := evalCond cc (s.flags.getD .zero)
    let x := (s.r .rax &&& 0xffffffffffffff00) ||| BitVec.ofNat 64 bit.toNat
    requireB (put s .rax x) s.flags.isSome
  | .movzxAl r => put s r (s.r .rax &&& 255)
  | .jccRel32 cc d =>
    let t := requireB s s.flags.isSome
    if evalCond cc (s.flags.getD .zero) then branch t d else t
  | .jmpRel32 d => branch s d
  | .ret =>
    let sp := s.r .rsp
    {put s .rsp (sp + 8) with returned := some (readMem64Le a.stackMem0 sp), ok := s.ok && sp == a.sp}
  | .loadSpill .. | .storeSpill .. | .loadMemIdx .. | .storeMemIdx .. => {s with ok := false}

def step (L : Layout) (a : Call) (s : Cpu) : Inst → Cpu
  | .reg i => regOp a s i
  | .lea r p => put s r (effective s p)
  | .imul r q k => arith s r (s.r q * k)
  | .cmpSlot d imm => {readSlot L a s d with flags := some (flagsOfSub (s.slot d) imm)}
  | .load byteOp r p =>
    if p.base == .rbp && p.index.isNone && !byteOp then
      let d := (-p.disp).toNat
      put (readSlot L a s d) r (s.slot d)
    else
      let v := loadHeap a s (effective s p) byteOp
      put (requireB s v.isSome) r (v.getD 0)
  | .store byteOp p r =>
    if p.base == .rbp && p.index.isNone && !byteOp then
      let d := (-p.disp).toNat
      save (requireB s (inFrame L a s d)) (48+d) (s.r r)
    else storeHeap a s (effective s p) (s.r r) byteOp
  | .loadZ wd r p =>
    let v := loadAt a s (effective s p) wd.bytes
    put (requireB s v.isSome) r (v.getD 0)
  | .storeN wd p r => storeAt a s (effective s p) (s.r r) wd.bytes
  | .mov32 r q => put s r (((s.r q).setWidth 32).setWidth 64)

/-- Compact the finite register and stack maps across backedges. No branch
may read an unaligned or out-of-frame entry. -/
def compact (L : Layout) (s : Cpu) : Cpu :=
  let slots := ((List.range (L.frame/8 + 1)).map fun i => s.stack (8*i)).toArray
  let rs := [Gpr.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
             .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
  let vals := (rs.map s.r).toArray
  {s with r := fun r => vals[r.enc.toNat]?.getD 0, stack := fun d => slots[d/8]?.join}

theorem compact_preserves (L : Layout) (s : Cpu) (d : Nat) (aligned : d % 8 = 0)
    (bound : d ≤ L.frame) : (compact L s).r = s.r ∧ (compact L s).stack d = s.stack d := by
  constructor
  · funext r; cases r <;> rfl
  · have h : d / 8 < L.frame/8 + 1 := by omega
    simp [compact, h, show 8 * (d / 8) = d by omega]

theorem compact_pc (L : Layout) (s : Cpu) : (compact L s).pc = s.pc := rfl
theorem compact_ok (L : Layout) (s : Cpu) : (compact L s).ok = s.ok := rfl
theorem compact_scratch (L : Layout) (s : Cpu) : (compact L s).scratch = s.scratch := rfl
theorem compact_returned (L : Layout) (s : Cpu) : (compact L s).returned = s.returned := rfl
theorem compact_flags (L : Layout) (s : Cpu) : (compact L s).flags = s.flags := rfl

/-- The cursor starts at the fallthrough PC. Only the final instruction
may branch, so its displacement is relative to exactly this address. -/
structure Code where
  pc : Nat
  nextPC : Nat
  ops : List Inst

def compile (f : Fragment) : Option Code :=
  f.decoded.map fun ops => ⟨f.pc, f.nextPC, ops⟩

def program (L : Layout) : List Code := L.image.filterMap compile

def evalCode (L : Layout) (a : Call) (b : Code) (s : Cpu) : Cpu :=
  b.ops.foldl (step L a) {s with pc := b.nextPC}

def atPC (L : Layout) (pc : Nat) := (program L).find? (fun b => b.pc == pc)

/-- Backedges compact. Generated step equations keep this outer test. -/
def shrink (L : Layout) (t : Cpu) (pc : Nat) : Cpu := if t.pc ≤ pc then compact L t else t

def tick (L : Layout) (a : Call) (pc : Nat) (s : Cpu) : Cpu :=
  match atPC L pc with
  | none => {s with ok := false}
  | some b => shrink L (evalCode L a b s) pc

def advance (L : Layout) (a : Call) (s : Cpu) : Option Cpu :=
  let t := tick L a s.pc s
  if s.ok && s.returned.isNone && t.ok then some t else none

/-- Plain machine run: no observer and no expected result. Fuel counts
fragments. -/
def runMachine (L : Layout) (a : Call) : Nat → Cpu → Option Cpu
  | 0, s => if s.returned.isSome then some s else none
  | n+1, s => if s.returned.isSome then some s else (advance L a s).bind (runMachine L a n)

theorem shrink_ite (L : Layout) (c : Bool) (t u : Cpu) (pc : Nat) :
    shrink L (if c = true then t else u) pc = if c = true then shrink L t pc else shrink L u pc := by
  cases c <;> rfl

theorem shrink_fwd (L : Layout) (t : Cpu) {pc : Nat} (h : pc < t.pc) : shrink L t pc = t := by
  simp [shrink, Nat.not_le.mpr h]

theorem shrink_back (L : Layout) (t : Cpu) {pc : Nat} (h : t.pc ≤ pc) :
    shrink L t pc = compact L t := by
  simp [shrink, h]

theorem advance_some {L : Layout} {a : Call} {s : Cpu} {pc : Nat} (here : s.pc = pc)
    (ok : s.ok = true) (live : s.returned = none) (next : (tick L a pc s).ok = true) :
    advance L a s = some (tick L a pc s) := by
  subst pc
  simp [advance, ok, live, next]

theorem advance_eq {L : Layout} {a : Call} {s t : Cpu} {pc : Nat} (here : s.pc = pc)
    (h : advance L a s = some t) : t = tick L a pc s := by
  subst pc
  simp only [advance] at h
  split at h <;> simp_all

theorem advance_live {L : Layout} {a : Call} {s t : Cpu} (h : advance L a s = some t) :
    s.returned = none := by
  simp only [advance] at h
  split at h; rotate_left; · cases h
  rename_i e
  exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1).2

/-- A bounded path of `k` or fewer committed fragments. -/
inductive Path (L : Layout) (a : Call) : Nat → Cpu → Cpu → Prop where
  | nil (s) : Path L a 0 s s
  | step {s t} : advance L a s = some t → Path L a 1 s t
  | cat {k l s t u} : Path L a k s t → Path L a l t u → Path L a (k+l) s u
  | mono {k l s t} : Path L a k s t → k ≤ l → Path L a l s t

theorem more_run {L : Layout} {a : Call} {s t : Cpu} {d f : Nat}
    (h : runMachine L a d s = some t) (hf : d ≤ f) : runMachine L a f s = some t := by
  induction d generalizing s f with
  | zero =>
    rw [runMachine] at h
    split at h; rotate_left; · cases h
    rename_i e
    cases f <;> simp only [runMachine, e, ↓reduceIte, h]
  | succ d ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [runMachine] at h ⊢
      split at h <;> rename_i e
      · rw [ite_eq_left e]; exact h
      · rw [ite_eq_right e]
        obtain ⟨z,step,rest⟩ := Option.bind_eq_some_iff.mp h
        exact Option.bind_eq_some_iff.mpr ⟨z,step,ih rest (by omega)⟩

theorem run_step {L : Layout} {a : Call} {s t u : Cpu} {d f : Nat}
    (st : advance L a s = some t) (h : runMachine L a d t = some u) (hf : 1+d ≤ f) :
    runMachine L a f s = some u := by
  cases f with
  | zero => omega
  | succ f =>
    rw [runMachine, advance_live st, st]
    exact more_run h (by omega)

theorem path_run {L : Layout} {a : Call} {s t u : Cpu} {k d f : Nat}
    (p : Path L a k s t) (h : runMachine L a d t = some u) (hf : k+d ≤ f) :
    runMachine L a f s = some u := by
  induction p generalizing d f with
  | nil => exact more_run h (by omega)
  | step st => exact run_step st h hf
  | @cat m n _ _ _ _ _ ih jh => exact ih (jh h (f := n+d) (by omega)) (by omega)
  | mono _ _ ih => exact ih h (by omega)

/-- A state that has returned is its own run, for any fuel. -/
theorem run_done {L : Layout} {a : Call} {t : Cpu} (done : t.returned.isSome = true) (f : Nat) :
    runMachine L a f t = some t := by
  cases f <;> simp [runMachine, done]

end NobleByteLev.Native
