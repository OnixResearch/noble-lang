import NobleNativeMemory

/-!
Deterministic execution of a SysV leaf over memory regions the caller
describes. A region is a base address, a size and a writability bit; the
caller supplies the initial bytes of all regions laid end to end, with `none`
for bytes not yet written (scratch). A load reads initialized bytes inside
one region; a store writes inside one writable region. The prologue pushes
`Layout.saved` in order, then `rbp` when the frame has locals.

The remaining rules are those of `NobleNativeMachine`, which fixes the
byte-levenshtein/v1 call. Here the call contract is data: a kernel's `@pre`
regions become a `Call`, and nothing in this file depends on a particular
kernel, region layout or set of saved registers.

Only aligned stack qwords inside the frame are addressable. A stack word or
heap byte not written in this call cannot be read. The first failure is
sticky and prevents the fragment committing. Flags come only from cmp and test.
-/
set_option autoImplicit false
namespace NobleNative
open X86_64ScalarSuperoptSem X86_64RegAllocSem
export NobleByteLev.Native (w Buf apart loadBytes writeBytes Code compile)
export NobleByteLev.Native (w_toNat writeBytes_size writeBytes_get_of_lt writeBytes_get_of_le
  writeBytes_get_written loadBytes_congr_on roundtrip8 preserve)

/-- The prologue pushes `saved` in order, then `rbp` when `locals` is nonzero,
and reserves `locals` bytes below `rbp`. -/
structure Layout where
  image : List Fragment
  saved : List Gpr
  locals : Nat

/-- Words the prologue pushes. -/
def Layout.pushes (L : Layout) : Nat := L.saved.length + if L.locals = 0 then 0 else 1

/-- Bytes from the entry stack pointer down to the last push (`rbp`'s target). -/
def Layout.top (L : Layout) : Nat := 8 * L.pushes

def Layout.frame (L : Layout) : Nat := L.top + L.locals

theorem Layout.top_mod (L : Layout) : L.top % 8 = 0 := Nat.mul_mod_right 8 L.pushes

/-- `size` bytes from `base`. Stores to a read-only region fault. -/
structure Region where
  base : W
  size : Nat
  writable : Bool
  deriving DecidableEq, Repr

/-- Registers and stack at entry, the regions, and their initial bytes in
region order (`none`: not yet written). -/
structure Call where
  regs : RegFile
  stackMem0 : Mem
  regions : List Region
  heap0 : Buf

def Call.sp (a : Call) := a.regs .rsp

/-- The heap offset and writability of `[j, j+n)` in the first region that
holds it whole; `off` is the heap offset of the first region listed. -/
def locate : List Region → Nat → Nat → Nat → Option (Nat × Bool)
  | [], _, _, _ => none
  | r :: rs, off, j, n =>
    if r.base.toNat ≤ j && j + n ≤ r.base.toNat + r.size then
      some (off + (j - r.base.toNat), r.writable)
    else locate rs (off + r.size) j n

/-- Bytes in all regions. -/
def total : List Region → Nat
  | [] => 0
  | r :: rs => r.size + total rs

def disjoint : List Region → Bool
  | [] => true
  | r :: rs => rs.all (fun q => apart r.base.toNat r.size q.base.toNat q.size) && disjoint rs

/-- Regions in range, pairwise disjoint and clear of the stack frame, the heap
sized to them, and an aligned entry stack. -/
def valid (L : Layout) (a : Call) : Bool :=
  let sp := a.sp.toNat
  a.heap0.size == total a.regions && disjoint a.regions &&
  a.regions.all (fun r => decide (r.base.toNat + r.size ≤ 2^64) &&
    apart r.base.toNat r.size (sp - L.frame) (L.frame + 8)) &&
  L.frame ≤ sp && sp % 16 == 8 && sp + 8 < 2^64

structure Cpu where
  pc : Nat
  r : RegFile
  flags : Option X86Flags
  stack : Nat → Option W -- indexed by byte distance below entry RSP
  heap : Buf
  returned : Option W
  ok : Bool

def entry (a : Call) : Cpu := ⟨0, a.regs, none, fun _ => none, a.heap0, none, true⟩

def Cpu.slot (L : Layout) (s : Cpu) (d : Nat) : W := (s.stack (L.top+d)).getD 0

def put (s : Cpu) (r : Gpr) (v : W) : Cpu := {s with r := updateReg s.r r v}
def requireB (s : Cpu) (b : Bool) : Cpu := {s with ok := s.ok && b}
def arith (s : Cpu) (r : Gpr) (v : W) : Cpu := {put s r v with flags := none}
def save (s : Cpu) (k : Nat) (v : W) : Cpu :=
  {s with stack := fun i => if i == k then some v else s.stack i}

def inFrame (L : Layout) (a : Call) (s : Cpu) (d : Nat) : Bool :=
  s.r .rbp == a.sp - w L.top && s.r .rsp == a.sp - w L.frame && 8 ≤ d && d ≤ L.locals &&
  d % 8 == 0

def readSlot (L : Layout) (a : Call) (s : Cpu) (d : Nat) : Cpu :=
  requireB s (inFrame L a s d && (s.stack (L.top+d)).isSome)

def effective (s : Cpu) (p : Address) : W :=
  let base := match p.index with
    | none => s.r p.base
    | some i => s.r p.base + s.r i
  if p.disp == 0 then base else base + p.disp

/-- An `n`-byte little-endian read of initialized bytes in one region. -/
def loadAt (a : Call) (s : Cpu) (addr : W) (n : Nat) : Option W :=
  match locate a.regions 0 addr.toNat n with
  | some (o, _) => loadBytes s.heap o n
  | none => none

/-- An `n`-byte little-endian write inside one writable region. -/
def storeAt (a : Call) (s : Cpu) (addr v : W) (n : Nat) : Cpu :=
  match locate a.regions 0 addr.toNat n with
  | some (o, true) => {s with heap := writeBytes o v n s.heap}
  | _ => {s with ok := false}

def branch (s : Cpu) (d : BitVec 32) : Cpu :=
  match applyRel32 s.pc d with
  | some pc => {s with pc}
  | none => {s with ok := false}

def regOp (L : Layout) (a : Call) (s : Cpu) : X86Inst → Cpu
  | .pushReg r =>
    let sp := s.r .rsp - 8
    let d := a.sp.toNat - sp.toNat
    save (requireB (put s .rsp sp) (8 ≤ d && d ≤ L.top && d % 8 == 0)) d (s.r r)
  | .popReg r =>
    let d := a.sp.toNat - (s.r .rsp).toNat
    let v := s.stack d
    let t := put (put s .rsp (s.r .rsp + 8)) r (v.getD 0)
    requireB t (8 ≤ d && d ≤ L.top && d % 8 == 0 && v.isSome)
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
  | .reg i => regOp L a s i
  | .lea r p => put s r (effective s p)
  | .imul r q k => arith s r (s.r q * k)
  | .cmpSlot d imm => {readSlot L a s d with flags := some (flagsOfSub (s.slot L d) imm)}
  | .load byteOp r p =>
    if p.base == .rbp && p.index.isNone && !byteOp then
      let d := (-p.disp).toNat
      put (readSlot L a s d) r (s.slot L d)
    else
      let v := loadAt a s (effective s p) (if byteOp then 1 else 8)
      put (requireB s v.isSome) r (v.getD 0)
  | .store byteOp p r =>
    if p.base == .rbp && p.index.isNone && !byteOp then
      let d := (-p.disp).toNat
      save (requireB s (inFrame L a s d)) (L.top+d) (s.r r)
    else storeAt a s (effective s p) (s.r r) (if byteOp then 1 else 8)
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
theorem compact_heap (L : Layout) (s : Cpu) : (compact L s).heap = s.heap := rfl
theorem compact_returned (L : Layout) (s : Cpu) : (compact L s).returned = s.returned := rfl
theorem compact_flags (L : Layout) (s : Cpu) : (compact L s).flags = s.flags := rfl

def program (L : Layout) : List Code := L.image.filterMap compile

def evalCode (L : Layout) (a : Call) (b : Code) (s : Cpu) : Cpu :=
  b.ops.foldl (step L a) {s with pc := b.nextPC}

def atPC (L : Layout) (pc : Nat) := (program L).find? (fun b => b.pc == pc)

/-- Backedges compact. -/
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

/-! ### Regions

`locate` finds the region holding an access; the offsets it returns for
different regions never meet, and inside disjoint regions each byte of an
access is located where the access starts plus its index. -/

/-- A located access lies inside the heap span of the regions. -/
theorem locate_range : ∀ (rs : List Region) (off j n o : Nat) (wr : Bool),
    locate rs off j n = some (o, wr) → off ≤ o ∧ o + n ≤ off + total rs
  | [], _, _, _, _, _, h => by cases h
  | r :: rs, off, j, n, o, wr, h => by
    simp only [locate] at h
    split at h
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      cases h
      simp only [total]; omega
    · have := locate_range rs (off + r.size) j n o wr h
      simp only [total]; omega

/-- Two bytes at the same heap offset are the same address. -/
theorem locate_inj : ∀ (rs : List Region) (off j j' o : Nat) (wr wr' : Bool),
    locate rs off j 1 = some (o, wr) → locate rs off j' 1 = some (o, wr') → j = j'
  | [], _, _, _, _, _, _, h, _ => by cases h
  | r :: rs, off, j, j', o, wr, wr', h, h' => by
    simp only [locate] at h h'
    split at h <;> split at h' <;> rename_i hin hin'
    · simp only [Option.some.injEq, Prod.mk.injEq] at h h'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin hin'
      omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      have := locate_range rs (off + r.size) j' 1 _ wr' h'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at h'
      have := locate_range rs (off + r.size) j 1 _ wr h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin'
      omega
    · exact locate_inj rs (off + r.size) j j' o wr wr' h h'

theorem locate_none_of_apart : ∀ (rs : List Region) (off b sz j : Nat),
    rs.all (fun q => apart b sz q.base.toNat q.size) = true → b ≤ j → j + 1 ≤ b + sz →
    locate rs off j 1 = none
  | [], _, _, _, _, _, _, _ => rfl
  | q :: rs, off, b, sz, j, hall, hlo, hhi => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hq, hrest⟩ := hall
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at hq
    simp only [locate]
    split
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      omega
    · exact locate_none_of_apart rs (off + q.size) b sz j hrest hlo hhi

/-- In disjoint regions, byte `k` of a located access is located at the
access offset plus `k`, in the same region. -/
theorem locate_sub : ∀ (rs : List Region) (off j n o : Nat) (wr : Bool) (k : Nat),
    disjoint rs = true → locate rs off j n = some (o, wr) → k < n →
    locate rs off (j + k) 1 = some (o + k, wr)
  | [], _, _, _, _, _, _, _, h, _ => by cases h
  | r :: rs, off, j, n, o, wr, k, hd, h, hk => by
    simp only [disjoint, Bool.and_eq_true] at hd
    simp only [locate] at h ⊢
    split at h
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      cases h
      have hin' : (decide (r.base.toNat ≤ j + k) && decide (j + k + 1 ≤ r.base.toNat + r.size)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      simp only [hin', ↓reduceIte]
      congr 2; omega
    · rename_i hout
      have hsub := locate_sub rs (off + r.size) j n o wr k hd.2 h hk
      have hnot : ¬ ((decide (r.base.toNat ≤ j + k) && decide (j + k + 1 ≤ r.base.toNat + r.size)) = true) := by
        intro hin
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
        have hnone := locate_none_of_apart rs (off + r.size) r.base.toNat r.size (j + k)
          hd.1 hin.1 hin.2
        rw [hnone] at hsub; cases hsub
      simp only [hnot]
      exact hsub

theorem loadAt_eq {a : Call} {s : Cpu} {addr : W} {n o : Nat} {wr : Bool}
    (h : locate a.regions 0 addr.toNat n = some (o, wr)) : loadAt a s addr n = loadBytes s.heap o n := by
  simp [loadAt, h]

theorem storeAt_eq {a : Call} {s : Cpu} {addr : W} {n o : Nat}
    (h : locate a.regions 0 addr.toNat n = some (o, true)) (v : W) :
    storeAt a s addr v n = {s with heap := writeBytes o v n s.heap} := by
  simp [storeAt, h]

/-- A located access ends inside the address space when its regions do. -/
theorem locate_fit : ∀ (rs : List Region) (off j n o : Nat) (wr : Bool),
    (∀ r ∈ rs, r.base.toNat + r.size ≤ 2^64) → locate rs off j n = some (o, wr) → j + n ≤ 2^64
  | [], _, _, _, _, _, _, h => by cases h
  | r :: rs, off, j, n, o, wr, hfit, h => by
    simp only [locate] at h
    split at h
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      have := hfit r (List.mem_cons_self ..)
      omega
    · exact locate_fit rs (off + r.size) j n o wr (fun q hq => hfit q (List.mem_cons_of_mem _ hq)) h

section
variable {L : Layout} {a : Call}

theorem valid_heap (h : valid L a = true) : a.heap0.size = total a.regions := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1

theorem valid_disjoint (h : valid L a = true) : disjoint a.regions = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

theorem valid_fit (h : valid L a = true) : ∀ r ∈ a.regions, r.base.toNat + r.size ≤ 2^64 := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact fun r hr => (h.1.1.1.2 r hr).1

theorem valid_frame (h : valid L a = true) : L.frame ≤ a.sp.toNat := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

end

theorem w_add (p : W) (k : Nat) : w (p.toNat + k) = p + w k := by
  apply BitVec.eq_of_toNat_eq
  simp only [w, BitVec.toNat_ofNat, BitVec.toNat_add, Nat.add_mod_mod]

/-! ### Caller-visible memory projection -/

/-- Caller-visible memory projection of a native heap over the call's declared
regions, explicitly separate from the private stack frame `[a.sp - L.frame, a.sp)`.
Returns `some b` when address `p` lies in a declared region and byte `o` is held
(`some b`), and `none` for uninitialized scratch or addresses outside all regions. -/
def callerVisibleMem (a : Call) (heap : Buf) (p : W) : Option UInt8 :=
  match locate a.regions 0 p.toNat 1 with
  | some (o, _) => heap[o]?.join
  | none => none

/-! ### Strict image binding

`program L` uses `L.image.filterMap compile`, which can silently drop undecodable
fragments. `compileImageStrict` and `ImageBound` reject any undecodable byte,
displaced/out-of-order/duplicate fragment offset, invalid jump target, extra
trailing/executable byte after `ret`, or mismatch against the loader byte slice. -/

/-- Concatenate all fragment byte slices in image order. -/
def imageBytes (fs : List Fragment) : List UInt8 :=
  fs.flatMap Fragment.bytes

/-- A non-ret fragment's terminal transfer, if any, must resolve in-bounds to a
declared fragment start. -/
def jumpTargetOK (starts : List Nat) (next : Nat) : Inst → Bool
  | .reg (.jccRel32 _ d) | .reg (.jmpRel32 d) =>
    match applyRel32 next d with
    | some target => starts.contains target
    | none => false
  | _ => true

/-- Strictly compile a contiguous fragment list starting at `pc`. -/
def compileImageStrictLoop (starts : List Nat) : List Fragment → Nat → Option (List Code)
  | [], _ => none
  | f :: fs, pc =>
    if pc == f.pc then
      match f.decoded with
      | none => none
      | some ops =>
        match ops.getLast? with
        | none => none
        | some last =>
          let next := f.nextPC
          let code : Code := ⟨f.pc, next, ops⟩
          match last with
          | .reg .ret =>
            if fs.isEmpty then some [code] else none
          | _ =>
            if jumpTargetOK starts next last then
              match compileImageStrictLoop starts fs next with
              | none => none
              | some rest => some (code :: rest)
            else none
    else none

/-- Strictly compile `fs` and bind its raw byte concatenation byte-for-byte to
`loaderBytes`. Returns `none` if any byte fails to decode, fragment offsets are
displaced/out-of-order/duplicated, a jump target is invalid, extra trailing or
executable bytes exist, or `imageBytes fs != loaderBytes`. -/
def compileImageStrict (loaderBytes : List UInt8) (fs : List Fragment) : Option (List Code) :=
  if imageBytes fs == loaderBytes then
    compileImageStrictLoop (fs.map Fragment.pc) fs 0
  else none

/-- Strict boolean image-binding predicate for a layout against `loaderBytes`. -/
def ImageBound (L : Layout) (loaderBytes : List UInt8) : Bool :=
  (compileImageStrict loaderBytes L.image).isSome

private theorem unpack_nonempty_bytes : ∀ (fuel : Nat) (bs : List UInt8) (ops : List Inst) (last : Inst),
    unpack fuel bs = some ops → ops.getLast? = some last → 0 < bs.length
  | 0, [], _, _, h, hlast => by
    simp [unpack] at h; subst h; simp at hlast
  | fuel+1, [], _, _, h, hlast => by
    simp [unpack] at h; subst h; simp at hlast
  | _, _ :: _, _, _, _, _ => Nat.succ_pos _

theorem compileImageStrictLoop_sound (starts : List Nat) :
    ∀ (fs : List Fragment) (pc : Nat) (codes : List Code),
      compileImageStrictLoop starts fs pc = some codes →
      fs.filterMap compile = codes ∧
      (∀ f ∈ fs, (compile f).isSome = true) ∧
      (fs.map Fragment.pc).Pairwise (· < ·) ∧
      (∀ f ∈ fs, pc ≤ f.pc)
  | [], _, _, h => by cases h
  | f :: fs, pc, codes, h => by
    unfold compileImageStrictLoop at h
    split at h
    · rename_i hpc
      rw [beq_iff_eq] at hpc
      split at h
      · cases h
      · rename_i ops hdec
        split at h
        · cases h
        · rename_i last hlast
          have hpos : 0 < f.bytes.length := unpack_nonempty_bytes f.bytes.length f.bytes ops last hdec hlast
          have hcomp : compile f = some ⟨f.pc, f.nextPC, ops⟩ := by
            simp [compile, hdec]
          split at h
          · split at h
            · rename_i hemp
              cases h
              have hfs : fs = [] := List.isEmpty_iff.mp hemp
              subst hfs
              refine ⟨by simp [hcomp], ?_, ?_, ?_⟩
              · intro g hg
                simp only [List.mem_singleton] at hg
                subst hg; simp [hcomp]
              · simp
              · intro g hg
                simp only [List.mem_singleton] at hg
                subst hg; omega
            · cases h
          · dsimp only at h
            split at h
            · split at h
              · cases h
              · rename_i rest hrest
                cases h
                obtain ⟨hfm, hall, hpw, hge⟩ := compileImageStrictLoop_sound starts fs f.nextPC rest hrest
                refine ⟨by simp [hcomp, hfm], ?_, ?_, ?_⟩
                · intro g hg
                  rcases List.mem_cons.mp hg with rfl | hg
                  · simp [hcomp]
                  · exact hall g hg
                · simp only [List.map_cons, List.pairwise_cons]
                  refine ⟨?_, hpw⟩
                  intro p hp
                  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
                  have hgf := hge g hg
                  unfold Fragment.nextPC at hgf
                  omega
                · intro g hg
                  rcases List.mem_cons.mp hg with rfl | hg
                  · omega
                  · have hgf := hge g hg
                    unfold Fragment.nextPC at hgf
                    omega
            · cases h
    · cases h

/-- If `compileImageStrict loaderBytes L.image = some codes`, then `program L = codes`
(zero dropped bytes), `imageBytes L.image = loaderBytes`, every fragment decodes,
and fragment offsets are strictly increasing (no duplicates or displacements). -/
theorem compileImageStrict_sound {loaderBytes : List UInt8} {L : Layout} {codes : List Code}
    (h : compileImageStrict loaderBytes L.image = some codes) :
    program L = codes ∧
    imageBytes L.image = loaderBytes ∧
    (∀ f ∈ L.image, (compile f).isSome = true) ∧
    (L.image.map Fragment.pc).Pairwise (· < ·) := by
  unfold compileImageStrict at h
  split at h
  · rename_i hbytes
    obtain ⟨hfm, hall, hpw, _⟩ := compileImageStrictLoop_sound (L.image.map Fragment.pc) L.image 0 codes h
    exact ⟨hfm, beq_iff_eq.mp hbytes, hall, hpw⟩
  · cases h

/-- `ImageBound_sound`: strict image binding discharges `program L = codes`, proves
exact loader-byte equality, rules out silently dropped undecodable fragments, and
establishes strictly increasing fragment offsets. -/
theorem ImageBound_sound {L : Layout} {loaderBytes : List UInt8}
    (hb : ImageBound L loaderBytes = true) :
    compileImageStrict loaderBytes L.image = some (program L) ∧
    imageBytes L.image = loaderBytes ∧
    (∀ f ∈ L.image, (compile f).isSome = true) ∧
    (L.image.map Fragment.pc).Pairwise (· < ·) := by
  unfold ImageBound at hb
  cases hc : compileImageStrict loaderBytes L.image with
  | none => rw [hc] at hb; cases hb
  | some codes =>
    obtain ⟨hp, hbytes, hall, hpw⟩ := compileImageStrict_sound hc
    exact ⟨by rw [hp], hbytes, hall, hpw⟩

/-! ### Strict image-binding negative controls -/

/-- Bad image 1a: displaced fragment offset (`0x2` instead of `0x0`). -/
theorem neg_imageBound_displaced :
    compileImageStrict [0xc3] [⟨0x2, [0xc3]⟩] = none ∧
    ImageBound ⟨[⟨0x2, [0xc3]⟩], [], 0⟩ [0xc3] = false := ⟨rfl, rfl⟩

/-- Bad image 1b: duplicate fragment offset (`0x0` repeated). -/
theorem neg_imageBound_duplicate :
    compileImageStrict [0x48, 0x89, 0xc0, 0xc3] [⟨0x0, [0x48, 0x89, 0xc0]⟩, ⟨0x0, [0xc3]⟩] = none ∧
    ImageBound ⟨[⟨0x0, [0x48, 0x89, 0xc0]⟩, ⟨0x0, [0xc3]⟩], [], 0⟩ [0x48, 0x89, 0xc0, 0xc3] = false :=
  ⟨rfl, rfl⟩

/-- Bad image 2: undecodable bytes (scaled SIB `4e 8b 0c 5a` before `ret`).
`program` (`filterMap compile`) silently drops the undecodable fragment and keeps `[ret]`,
whereas `compileImageStrict` / `ImageBound` fail closed. -/
theorem neg_imageBound_undecodable :
    (program ⟨[⟨0x0, [0x4e, 0x8b, 0x0c, 0x5a]⟩, ⟨0x4, [0xc3]⟩], [], 0⟩).length = 1 ∧
    compileImageStrict [0x4e, 0x8b, 0x0c, 0x5a, 0xc3]
      [⟨0x0, [0x4e, 0x8b, 0x0c, 0x5a]⟩, ⟨0x4, [0xc3]⟩] = none ∧
    ImageBound ⟨[⟨0x0, [0x4e, 0x8b, 0x0c, 0x5a]⟩, ⟨0x4, [0xc3]⟩], [], 0⟩
      [0x4e, 0x8b, 0x0c, 0x5a, 0xc3] = false :=
  ⟨rfl, rfl, rfl⟩

/-- Bad image 3: extra trailing executable bytes after `ret`. -/
theorem neg_imageBound_extra_exec :
    compileImageStrict [0xc3, 0xc3] [⟨0x0, [0xc3]⟩, ⟨0x1, [0xc3]⟩] = none ∧
    ImageBound ⟨[⟨0x0, [0xc3]⟩, ⟨0x1, [0xc3]⟩], [], 0⟩ [0xc3, 0xc3] = false :=
  ⟨rfl, rfl⟩

/-- Bad image 4: differing loader bytes (image `[0xc3]` vs loader `[0x90]`). -/
theorem neg_imageBound_loader_mismatch :
    compileImageStrict [0x90] [⟨0x0, [0xc3]⟩] = none ∧
    ImageBound ⟨[⟨0x0, [0xc3]⟩], [], 0⟩ [0x90] = false :=
  ⟨rfl, rfl⟩

/-- Bad image 5: invalid jump target not aligned to any declared fragment start. -/
theorem neg_imageBound_bad_jump :
    compileImageStrict [0xe9, 0x10, 0x00, 0x00, 0x00, 0xc3]
      [⟨0x0, [0xe9, 0x10, 0x00, 0x00, 0x00]⟩, ⟨0x5, [0xc3]⟩] = none ∧
    ImageBound ⟨[⟨0x0, [0xe9, 0x10, 0x00, 0x00, 0x00]⟩, ⟨0x5, [0xc3]⟩], [], 0⟩
      [0xe9, 0x10, 0x00, 0x00, 0x00, 0xc3] = false :=
  ⟨rfl, rfl⟩

/-! ### Layout constants and inclusive native-instruction counting -/

/-- Number of native x86-64 instructions executed by the fragment at `pc`. -/
def fragInsnCount (L : Layout) (pc : Nat) : Nat :=
  match atPC L pc with
  | some b => b.ops.length
  | none => 0

/-- Maximum number of native x86-64 instructions in any single fragment of `L`. -/
def maxFragInsns (L : Layout) : Nat :=
  (program L).foldl (fun acc b => max acc b.ops.length) 0

/-- Maximum number of fragments permitted per validator sync segment. -/
def maxStepFrags (L : Layout) : Nat :=
  (program L).length

/-- Per-build layout constants derived from `L` alone, yielding the computable
inclusive native-instruction bound `A(L) * S + B(L)` (`insnPerSeg * S + insnOverhead`)
from any source sync-segment measure `S`. -/
structure LayoutConstants where
  fragCount : Nat
  maxFragInsns : Nat
  maxStepFrags : Nat
  totalImageInsns : Nat
  insnPerSeg : Nat
  insnOverhead : Nat
  deriving DecidableEq, Repr

def layoutConstants (L : Layout) : LayoutConstants :=
  let cs := program L
  let mfi := cs.foldl (fun acc b => max acc b.ops.length) 0
  let fc := cs.length
  let tot := cs.foldl (fun acc b => acc + b.ops.length) 0
  ⟨fc, mfi, fc, tot, fc * mfi, mfi⟩

/-- Computable fragment-step bound `maxStepFrags L * S + 1` for source measure `S`. -/
def fragBound (L : Layout) (S : Nat) : Nat :=
  (layoutConstants L).maxStepFrags * S + 1

/-- Computable inclusive native-instruction bound `A(L) * S + B(L)` for source measure `S`. -/
def insnBound (L : Layout) (S : Nat) : Nat :=
  (layoutConstants L).insnPerSeg * S + (layoutConstants L).insnOverhead

/-- Plain machine run returning BOTH the final CPU state and the exact inclusive
count of native x86-64 instructions executed along the run. -/
def execRegionInsns (L : Layout) (a : Call) : Nat → Cpu → Option (Cpu × Nat)
  | 0, s => if s.returned.isSome then some (s, 0) else none
  | n+1, s =>
    if s.returned.isSome then some (s, 0)
    else match advance L a s with
      | none => none
      | some t =>
        match execRegionInsns L a n t with
        | none => none
        | some (u, insns) => some (u, fragInsnCount L s.pc + insns)

private theorem foldl_max_ge (init : Nat) : ∀ (cs : List Code),
    init ≤ cs.foldl (fun acc b => max acc b.ops.length) init
  | [] => Nat.le_refl _
  | b :: bs =>
    Nat.le_trans (Nat.le_max_left init b.ops.length) (foldl_max_ge (max init b.ops.length) bs)

private theorem foldl_max_mem : ∀ (cs : List Code) (init : Nat) (b : Code),
    b ∈ cs → b.ops.length ≤ cs.foldl (fun acc c => max acc c.ops.length) init
  | [], _, _, h => by cases h
  | c :: cs, init, b, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hb
    · exact Nat.le_trans (Nat.le_max_right init b.ops.length) (foldl_max_ge (max init b.ops.length) cs)
    · exact foldl_max_mem cs (max init c.ops.length) b hb

theorem fragInsnCount_le_max (L : Layout) (pc : Nat) :
    fragInsnCount L pc ≤ maxFragInsns L := by
  unfold fragInsnCount maxFragInsns
  cases hf : atPC L pc with
  | none => exact Nat.zero_le _
  | some b =>
    exact foldl_max_mem (program L) 0 b (List.mem_of_find?_eq_some hf)

theorem execRegionInsns_runMachine {L : Layout} {a : Call} :
    ∀ {f : Nat} {s u : Cpu} {insns : Nat},
      execRegionInsns L a f s = some (u, insns) → runMachine L a f s = some u
  | 0, s, u, insns, h => by
    simp only [execRegionInsns] at h
    split at h
    · rename_i hd; cases h; simp [runMachine, hd]
    · cases h
  | f+1, s, u, insns, h => by
    simp only [execRegionInsns] at h
    split at h
    · rename_i hd; cases h; simp [runMachine, hd]
    · rename_i hd
      rw [runMachine, ite_eq_right hd]
      cases ha : advance L a s with
      | none => simp only [ha] at h; cases h
      | some t =>
        simp only [ha] at h ⊢
        cases hr : execRegionInsns L a f t with
        | none => simp only [hr] at h; cases h
        | some p =>
          simp only [hr] at h
          cases h
          exact execRegionInsns_runMachine hr

theorem execRegionInsns_more {L : Layout} {a : Call} :
    ∀ {d f : Nat} {s u : Cpu} {insns : Nat},
      execRegionInsns L a d s = some (u, insns) → d ≤ f →
      execRegionInsns L a f s = some (u, insns)
  | 0, f, s, u, insns, h, _ => by
    simp only [execRegionInsns] at h
    split at h
    · rename_i hd; cases h
      cases f <;> simp [execRegionInsns, hd]
    · cases h
  | d+1, f, s, u, insns, h, hf => by
    cases f with
    | zero => omega
    | succ f =>
      simp only [execRegionInsns] at h ⊢
      split at h <;> rename_i hd
      · rw [ite_eq_left hd]; exact h
      · rw [ite_eq_right hd]
        cases ha : advance L a s with
        | none => simp only [ha] at h; cases h
        | some t =>
          simp only [ha] at h ⊢
          cases hr : execRegionInsns L a d t with
          | none => simp only [hr] at h; cases h
          | some p =>
            simp only [hr] at h
            cases h
            rw [execRegionInsns_more hr (by omega)]

theorem execRegionInsns_done {L : Layout} {a : Call} {t : Cpu}
    (done : t.returned.isSome = true) (f : Nat) :
    execRegionInsns L a f t = some (t, 0) := by
  cases f <;> simp [execRegionInsns, done]

theorem execRegionInsns_step {L : Layout} {a : Call} {s t u : Cpu} {d f insns : Nat}
    (st : advance L a s = some t) (h : execRegionInsns L a d t = some (u, insns))
    (hf : 1 + d ≤ f) :
    execRegionInsns L a f s = some (u, fragInsnCount L s.pc + insns) := by
  cases f with
  | zero => omega
  | succ f =>
    simp only [execRegionInsns, advance_live st, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, st]
    rw [execRegionInsns_more h (by omega)]

theorem path_execRegionInsns {L : Layout} {a : Call} {s t u : Cpu} {k d f insns : Nat}
    (p : Path L a k s t) (h : execRegionInsns L a d t = some (u, insns)) (hf : k + d ≤ f) :
    ∃ insns', execRegionInsns L a f s = some (u, insns') ∧ insns' ≤ k * maxFragInsns L + insns := by
  induction p generalizing d f insns with
  | nil =>
    exact ⟨insns, execRegionInsns_more h (by omega), by omega⟩
  | @step s1 t1 st =>
    refine ⟨fragInsnCount L s1.pc + insns, execRegionInsns_step st h hf, ?_⟩
    have hle := fragInsnCount_le_max L s1.pc
    omega
  | @cat m n s1 t1 u1 p1 p2 ih1 ih2 =>
    obtain ⟨insns2, h2, hb2⟩ := ih2 h (f := n + d) (by omega)
    obtain ⟨insns1, h1, hb1⟩ := ih1 h2 (f := f) (by omega)
    refine ⟨insns1, h1, ?_⟩
    rw [Nat.add_mul]
    omega
  | @mono m n s1 t1 p1 hmn ih =>
    obtain ⟨insns', h1, hb1⟩ := ih h (f := f) (by omega)
    refine ⟨insns', h1, ?_⟩
    have := Nat.mul_le_mul_right (maxFragInsns L) hmn
    omega

/-- Fragment-to-native-instruction conversion theorem: any bounded machine path of at most
`fragBound L S` fragments reaching a returned state `u` executes in `execRegionInsns` with
exact inclusive native instruction count `≤ A(L) * S + B(L)` (`insnBound L S`). -/
theorem fragment_to_native_insns_bound {L : Layout} {a : Call} {u : Cpu} {S : Nat}
    (hp : Path L a (fragBound L S) (entry a) u) (done : u.returned.isSome = true) :
    ∃ insns, (∀ f, fragBound L S ≤ f → execRegionInsns L a f (entry a) = some (u, insns)) ∧
      insns ≤ insnBound L S := by
  obtain ⟨insns, hrun, hb⟩ :=
    path_execRegionInsns hp (execRegionInsns_done done 0) (f := fragBound L S) (by omega)
  refine ⟨insns, fun f hf => execRegionInsns_more hrun hf, ?_⟩
  have heq : fragBound L S * maxFragInsns L + 0 = insnBound L S := by
    simp only [fragBound, insnBound, layoutConstants, maxFragInsns, Nat.add_zero, Nat.add_mul,
      Nat.one_mul, Nat.mul_assoc]
    rw [Nat.mul_comm S]
  omega

end NobleNative
