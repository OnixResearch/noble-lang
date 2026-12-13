import NobleBlocksBytes

/-!
Deterministic execution for the leaf's SysV ABI. The address space is split
into disjoint scratch, immutable input/header and private stack. Only aligned
stack qwords are supported. A stack word or scratch byte not written in this
call cannot be read, regardless of what the caller left there. The first
failure is sticky and prevents the fragment committing. Flags are available
only from cmp and test; in particular shifts cannot supply a stale carry.
-/
set_option autoImplicit false
namespace NobleByteLev.Blocks.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem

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
def Call.space (a : Call) := 8 * (a.m + 1)

def apart (a n b m : Nat) : Bool := a+n ≤ b || b+m ≤ a

def Call.valid (a : Call) : Bool :=
  let ctx := a.ctx.toNat
  let src := a.io.toNat
  let sp := a.sp.toNat
  let size := 16 + a.space
  let len := a.input.size
  (a.regs .rdx).toNat == a.m && (a.regs .rcx).toNat == a.n &&
  a.m ≤ a.n && a.n ≤ 1073741823 && a.xo + a.m ≤ len && a.yo + a.n ≤ len &&
  272 ≤ sp && sp % 16 == 8 && sp + 8 < 2^64 && ctx + size ≤ 2^64 && src + len ≤ 2^64 &&
  apart ctx size src len && apart ctx size (sp-272) 280 && apart src len (sp-272) 280

structure Cpu where
  pc : Nat
  r : RegFile
  flags : Option X86Flags
  stack : Nat → Option W -- indexed by byte distance below entry RSP
  scratch : Array (Option UInt8)
  returned : Option W
  ok : Bool

def entry (a : Call) : Cpu :=
  ⟨0, a.regs, none, fun _ => none, Array.replicate a.space none, none, true⟩

def Cpu.slot (s : Cpu) (d : Nat) : W := (s.stack (48+d)).getD 0

private def put (s : Cpu) (r : Gpr) (v : W) : Cpu := {s with r := updateReg s.r r v}
private def requireB (s : Cpu) (b : Bool) : Cpu := {s with ok := s.ok && b}
private def arith (s : Cpu) (r : Gpr) (v : W) : Cpu := {put s r v with flags := none}
private def save (s : Cpu) (k : Nat) (v : W) : Cpu :=
  {s with stack := fun i => if i == k then some v else s.stack i}

def inFrame (a : Call) (s : Cpu) (d : Nat) : Bool :=
  s.r .rbp == a.sp - 48 && s.r .rsp == a.sp - 272 && 8 ≤ d && d ≤ 224 && d % 8 == 0

private def readSlot (a : Call) (s : Cpu) (d : Nat) : Cpu :=
  requireB s (inFrame a s d && (s.stack (48+d)).isSome)

private def effective (s : Cpu) (p : Address) : W :=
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

-- Narrow accesses, as in `NobleNativeMachine`; the Blocks image never uses them.
def loadInput (a : Call) (i : Nat) : Nat → Option W
  | 0 => some 0
  | k+1 => do
    let b ← a.input[i+k]?
    let prev ← loadInput a i k
    return prev ||| (b.toBitVec.setWidth 64 <<< (8*k))

def loadAt (a : Call) (s : Cpu) (addr : W) (n : Nat) : Option W :=
  let j := addr.toNat
  let ctx := a.ctx.toNat
  if n == 8 && j == ctx then some (BitVec.ofNat 64 a.xo)
  else if n == 8 && j == ctx+8 then some (BitVec.ofNat 64 a.yo)
  else if n ≤ 4 && a.io.toNat ≤ j && j < a.io.toNat + a.input.size then
    loadInput a (j-a.io.toNat) n
  else if ctx+16 ≤ j then loadBytes s.scratch (j-(ctx+16)) n
  else none

def storeAt (a : Call) (s : Cpu) (addr v : W) (n : Nat) : Cpu :=
  let start := a.ctx.toNat + 16
  let j := addr.toNat
  if start ≤ j && j+n ≤ start + s.scratch.size then
    {s with scratch := writeBytes (j-start) v n s.scratch}
  else {s with ok := false}

private def branch (s : Cpu) (d : BitVec 32) : Cpu :=
  match applyRel32 s.pc d with
  | some pc => {s with pc}
  | none => {s with ok := false}

private def regOp (a : Call) (s : Cpu) : X86Inst → Cpu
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

def step (a : Call) (s : Cpu) : Inst → Cpu
  | .reg i => regOp a s i
  | .lea r p => put s r (effective s p)
  | .imul r q k => arith s r (s.r q * k)
  | .cmpSlot d imm => {readSlot a s d with flags := some (flagsOfSub (s.slot d) imm)}
  | .load byteOp r p =>
    if p.base == .rbp && p.index.isNone && !byteOp then
      let d := (-p.disp).toNat
      put (readSlot a s d) r (s.slot d)
    else
      let v := loadHeap a s (effective s p) byteOp
      put (requireB s v.isSome) r (v.getD 0)
  | .store byteOp p r =>
    if p.base == .rbp && p.index.isNone && !byteOp then
      let d := (-p.disp).toNat
      save (requireB s (inFrame a s d)) (48+d) (s.r r)
    else storeHeap a s (effective s p) (s.r r) byteOp
  | .loadZ wd r p =>
    let v := loadAt a s (effective s p) wd.bytes
    put (requireB s v.isSome) r (v.getD 0)
  | .storeN wd p r => storeAt a s (effective s p) (s.r r) wd.bytes
  | .mov32 r q => put s r (((s.r q).setWidth 32).setWidth 64)

-- Compact the finite register and stack maps across backedges. No branch
-- may read an unaligned or out-of-frame entry.
def compact (s : Cpu) : Cpu :=
  let slots := ((List.range 35).map fun i => s.stack (8*i)).toArray
  let rs := [Gpr.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
             .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
  let vals := (rs.map s.r).toArray
  {s with r := fun r => vals[r.enc.toNat]?.getD 0, stack := fun d => slots[d/8]?.join}

-- Compaction cannot alter any register or readable stack slot.
theorem compact_preserves (s : Cpu) (d : Nat) (aligned : d % 8 = 0) (bound : d ≤ 272) :
    (compact s).r = s.r ∧ (compact s).stack d = s.stack d := by
  constructor
  · funext r; cases r <;> rfl
  · have h : d / 8 < 35 := by omega
    simp [compact, h, show 8 * (d / 8) = d by omega]

-- The cursor starts at the fallthrough PC. Only the final instruction
-- may branch, so its displacement is relative to exactly this address.
structure Code where
  pc : Nat
  nextPC : Nat
  ops : List Inst

def compile (f : Fragment) : Option Code :=
  f.decoded.map fun ops => ⟨f.pc, f.nextPC, ops⟩

def program : List Code := image.filterMap compile

def evalCode (a : Call) (b : Code) (s : Cpu) : Cpu :=
  b.ops.foldl (step a) {s with pc := b.nextPC}

def atPC (pc : Nat) := program.find? (fun b => b.pc == pc)

def tick (a : Call) (pc : Nat) (s : Cpu) : Cpu :=
  match atPC pc with
  | none => {s with ok := false}
  | some b =>
    let t := evalCode a b s
    if t.pc ≤ pc then compact t else t

def advance (a : Call) (s : Cpu) : Option Cpu :=
  let t := tick a s.pc s
  if s.ok && s.returned.isNone && t.ok then some t else none

inductive Reaches (a : Call) : Cpu → Cpu → Prop where
  | refl (s) : Reaches a s s
  | step {s t} : advance a s = some t → Reaches a s t
  | trans {s t u} : Reaches a s t → Reaches a t u → Reaches a s u

theorem advance_eq {a : Call} {s t : Cpu} {pc : Nat} (atPc : s.pc = pc)
    (h : advance a s = some t) : t = tick a pc s := by
  subst pc
  simp only [advance] at h
  split at h <;> simp_all

/-- Stop before the next selected fragment. Fuel is per gap, not per pair. -/
def seek (a : Call) (stop : Nat → Bool) : Nat → Cpu → Option Cpu
  | 0, _ => none
  | k+1, s => if stop s.pc then some s else (advance a s).bind (seek a stop k)

theorem seek_sound {a : Call} {stop : Nat → Bool} {k : Nat} {s t : Cpu}
    (h : seek a stop k s = some t) : Reaches a s t ∧ stop t.pc = true := by
  induction k generalizing s with
  | zero => simp [seek] at h
  | succ k ih =>
    rw [seek] at h
    split at h
    · exact Option.some.inj h ▸ ⟨.refl _, ‹_›⟩
    · obtain ⟨u, step, run⟩ := Option.bind_eq_some_iff.mp h
      have done := ih run
      exact ⟨.trans (.step step) done.1, done.2⟩

/-- Plain machine run: no observer, row schedule, distance or expected result.
Fuel counts fragments here, not gaps between arithmetic sites. -/
def runMachine (a : Call) : Nat → Cpu → Option Cpu
  | 0, s => if s.returned.isSome then some s else none
  | n+1, s => if s.returned.isSome then some s else (advance a s).bind (runMachine a n)

private theorem continue_run {a : Call} {s t : Cpu} (h : Reaches a s t) :
    ∃ k, ∀ n, runMachine a (k+n) s = runMachine a n t := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | @step s t step =>
    have live : s.returned = none := by
      have aux := step
      simp only [advance] at aux
      split at aux; rotate_left; · cases aux
      rename_i e
      exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1).2
    refine ⟨1, fun n => ?_⟩
    rw [Nat.add_comm, runMachine, live]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, step, Option.bind_some]
  | trans _ _ ih ih' =>
    obtain ⟨k,h⟩ := ih
    obtain ⟨l,g⟩ := ih'
    exact ⟨k+l, fun n => by rw [Nat.add_assoc, h, g]⟩

theorem reaches_return {a : Call} {s t : Cpu} (h : Reaches a s t) (done : t.returned.isSome = true) :
    ∃ k, ∀ n, runMachine a (k+n) s = some t := by
  obtain ⟨k, e⟩ := continue_run h
  refine ⟨k, fun n => ?_⟩
  rw [e]
  cases n <;> simp only [runMachine, done, ↓reduceIte]

end NobleByteLev.Blocks.Native
