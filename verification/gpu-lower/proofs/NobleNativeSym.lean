import NobleNativeMemory

/-!
Symbolic execution of `NobleNativeMachine` fragments, proved sound once.

A run starts from a concrete state `c.s`. Every register value is a word over
that state: its registers and known stack words, caller-supplied heap load
results and literals. A heap load or store must use an address and width
listed for the run, and the caller states what that access does. Each conditional
branch follows a listed decision and records its condition as an obligation.
`run_sound` turns an accepted run into a machine path whose final state
agrees with the symbolic result. Nothing here depends on a particular kernel
image or calling convention.
-/
set_option autoImplicit false
namespace NobleByteLev.Native.Sym
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native

/-! ### Symbolic words -/

/-- Words over the start state: its registers and stack keys, the `i`-th
caller-supplied load value, literals and the machine's operations. -/
inductive E where
  | reg (r : Gpr)
  | slot (k : Nat)
  | val (i : Nat)
  | lit (v : W)
  | alu (op : AluOp) (x y : E)
  | mul (x y : E)
  | shift (op : ShiftOp) (x : E) (n : Nat)
  | shiftv (op : ShiftOp) (x y : E)
  | setsub (cc : CondCode) (x y d : E)
  | settest (cc : CondCode) (x d : E)
  | low8 (x : E)
  | zext32 (x : E)
  deriving DecidableEq, Repr

/-- Flags from `cmp x, y` or `test x, x`. -/
inductive F where
  | sub (x y : E)
  | test (x : E)
  deriving DecidableEq, Repr

/-- A branch decision the caller must justify. -/
inductive Obl where
  | cond (cc : CondCode) (f : F) (taken : Bool)
  deriving DecidableEq, Repr

structure Ctx where
  s : Cpu
  vals : List W
  offs : List Nat

def E.eval (c : Ctx) : E → W
  | .reg r => c.s.r r
  | .slot k => (c.s.stack k).getD 0
  | .val i => c.vals.getD i 0
  | .lit v => v
  | .alu op x y => evalAluOp op (x.eval c) (y.eval c)
  | .mul x y => x.eval c * y.eval c
  | .shift op x n => evalShiftOp op (x.eval c) n
  | .shiftv op x y => evalShiftOp op (x.eval c) (y.eval c).toNat
  | .setsub cc x y d =>
    (d.eval c &&& 0xffffffffffffff00) ||| BitVec.ofNat 64 (evalCond cc (flagsOfSub (x.eval c) (y.eval c))).toNat
  | .settest cc x d =>
    (d.eval c &&& 0xffffffffffffff00) ||| BitVec.ofNat 64 (evalCond cc (flagsOfTest (x.eval c))).toNat
  | .low8 x => x.eval c &&& 255
  | .zext32 x => ((x.eval c).setWidth 32).setWidth 64

def F.eval (c : Ctx) : F → X86Flags
  | .sub x y => flagsOfSub (x.eval c) (y.eval c)
  | .test x => flagsOfTest (x.eval c)

def Obl.Holds (c : Ctx) : Obl → Prop
  | .cond cc f b => evalCond cc (f.eval c) = b

/-! ### Symbolic state -/

structure Regs where
  rax : E
  rcx : E
  rdx : E
  rbx : E
  rsp : E
  rbp : E
  rsi : E
  rdi : E
  r8 : E
  r9 : E
  r10 : E
  r11 : E
  r12 : E
  r13 : E
  r14 : E
  r15 : E
  deriving DecidableEq, Repr

def Regs.get (g : Regs) : Gpr → E
  | .rax => g.rax | .rcx => g.rcx | .rdx => g.rdx | .rbx => g.rbx
  | .rsp => g.rsp | .rbp => g.rbp | .rsi => g.rsi | .rdi => g.rdi
  | .r8 => g.r8 | .r9 => g.r9 | .r10 => g.r10 | .r11 => g.r11
  | .r12 => g.r12 | .r13 => g.r13 | .r14 => g.r14 | .r15 => g.r15

def Regs.set (g : Regs) (r : Gpr) (e : E) : Regs :=
  match r with
  | .rax => {g with rax := e} | .rcx => {g with rcx := e}
  | .rdx => {g with rdx := e} | .rbx => {g with rbx := e}
  | .rsp => {g with rsp := e} | .rbp => {g with rbp := e}
  | .rsi => {g with rsi := e} | .rdi => {g with rdi := e}
  | .r8 => {g with r8 := e} | .r9 => {g with r9 := e}
  | .r10 => {g with r10 := e} | .r11 => {g with r11 := e}
  | .r12 => {g with r12 := e} | .r13 => {g with r13 := e}
  | .r14 => {g with r14 := e} | .r15 => {g with r15 := e}

def Regs.init : Regs :=
  ⟨.reg .rax, .reg .rcx, .reg .rdx, .reg .rbx, .reg .rsp, .reg .rbp, .reg .rsi, .reg .rdi,
   .reg .r8, .reg .r9, .reg .r10, .reg .r11, .reg .r12, .reg .r13, .reg .r14, .reg .r15⟩

theorem Regs.get_set (g : Regs) (r : Gpr) (e : E) (q : Gpr) :
    (g.set r e).get q = if q == r then e else g.get q := by
  cases r <;> cases q <;> rfl

theorem Regs.get_init (r : Gpr) : Regs.init.get r = .reg r := by
  cases r <;> rfl

/-- Why a run stopped: the fragment PC and, where useful, what was missing. -/
inductive Fail where
  | code (pc : Nat)
  | inst (pc : Nat)
  | frame (pc : Nat)
  | slot (pc k : Nat)
  | load (pc : Nat) (e : E) (bytes : Nat)
  | store (pc : Nat) (e : E) (bytes : Nat)
  | flags (pc : Nat)
  | decision (pc : Nat)
  | target (pc : Nat)
  deriving DecidableEq, Repr

/-- Stack words written so far (the first entry for a key wins), heap writes
as (store index, value, bytes) in program order, the obligations so far and
the branch decisions not yet used. -/
structure St where
  pc : Nat
  regs : Regs
  flags : Option F
  stack : List (Nat × E)
  writes : List (Nat × E × Nat)
  obls : List Obl
  dec : List Bool
  deriving DecidableEq, Repr

inductive R where
  | ok (S : St)
  | fail (f : Fail)
  deriving DecidableEq, Repr

/-! ### The executor -/

def lookup (k : Nat) : List (Nat × E) → Option E
  | [] => none
  | (k', v) :: rest => if k' == k then some v else lookup k rest

/-- Bind a stack key, dropping its older entry. -/
def assign (k : Nat) (v : E) (l : List (Nat × E)) : List (Nat × E) :=
  (k, v) :: l.filter fun e => e.1 != k

/-- A stack word: written during the run, or a listed start word. -/
def slotVal (known : List Nat) (S : St) (k : Nat) : Option E :=
  match lookup k S.stack with
  | some v => some v
  | none => if known.contains k then some (.slot k) else none

def indexOf (x : E × Nat) : List (E × Nat) → Option Nat
  | [] => none
  | y :: ys => if y == x then some 0 else (indexOf x ys).map (· + 1)

/-- Static part of `inFrame`; the register part holds because a run never
writes `rsp` or `rbp`. -/
def frameOK (L : Layout) (d : Nat) : Bool := 8 ≤ d && d ≤ L.locals && d % 8 == 0

def addr (g : Regs) (p : Address) : E :=
  let base := match p.index with
    | none => g.get p.base
    | some i => .alu .add (g.get p.base) (g.get i)
  if p.disp == 0 then base else .alu .add base (.lit p.disp)

def St.put (S : St) (here : Nat) (r : Gpr) (e : E) : R :=
  if r == .rsp || r == .rbp then .fail (.frame here) else .ok {S with regs := S.regs.set r e}

def St.arith (S : St) (here : Nat) (r : Gpr) (e : E) : R :=
  if r == .rsp || r == .rbp then .fail (.frame here)
  else .ok {S with regs := S.regs.set r e, flags := none}

def St.branch (S : St) (here : Nat) (d : BitVec 32) : R :=
  match applyRel32 S.pc d with
  | some pc => .ok {S with pc}
  | none => .fail (.target here)

def symReg (S : St) (here : Nat) : X86Inst → R
  | .movRR r q => S.put here r (S.regs.get q)
  | .movImm64 r v => S.put here r (.lit v)
  | .movImm32Z r v => S.put here r (.lit (v.setWidth 64))
  | .movImm32S r v => S.put here r (.lit (v.signExtend 64))
  | .xorSelf32 r => S.arith here r (.lit 0)
  | .aluRR op r q => S.arith here r (.alu op (S.regs.get r) (S.regs.get q))
  | .aluRI8 op r v => S.arith here r (.alu op (S.regs.get r) (.lit (v.signExtend 64)))
  | .aluRI32 op r v => S.arith here r (.alu op (S.regs.get r) (.lit (v.signExtend 64)))
  | .imulRR r q => S.arith here r (.mul (S.regs.get r) (S.regs.get q))
  | .shiftCl op r => S.arith here r (.shiftv op (S.regs.get r) (S.regs.get .rcx))
  | .shiftImm8 op r n => S.arith here r (.shift op (S.regs.get r) n.toNat)
  | .cmpRR r q => .ok {S with flags := some (.sub (S.regs.get r) (S.regs.get q))}
  | .cmpRI8 r v => .ok {S with flags := some (.sub (S.regs.get r) (.lit (v.signExtend 64)))}
  | .cmpRI32 r v => .ok {S with flags := some (.sub (S.regs.get r) (.lit (v.signExtend 64)))}
  | .testSelf r => .ok {S with flags := some (.test (S.regs.get r))}
  | .incReg r => S.arith here r (.alu .add (S.regs.get r) (.lit 1))
  | .setccAl cc =>
    match S.flags with
    | some (.sub x y) => S.put here .rax (.setsub cc x y (S.regs.get .rax))
    | some (.test x) => S.put here .rax (.settest cc x (S.regs.get .rax))
    | none => .fail (.flags here)
  | .movzxAl r => S.put here r (.low8 (S.regs.get .rax))
  | .jccRel32 cc d =>
    match S.flags, S.dec with
    | some f, b :: rest =>
      if b then {S with dec := rest, obls := S.obls ++ [Obl.cond cc f b]}.branch here d
      else .ok {S with dec := rest, obls := S.obls ++ [Obl.cond cc f b]}
    | none, _ => .fail (.flags here)
    | some _, [] => .fail (.decision here)
  | .jmpRel32 d => S.branch here d
  | _ => .fail (.inst here)

def symStep (L : Layout) (known : List Nat) (loads stores : List (E × Nat)) (here : Nat) (S : St) :
    Inst → R
  | .reg i => symReg S here i
  | .lea r p => S.put here r (addr S.regs p)
  | .imul r q k => S.arith here r (.mul (S.regs.get q) (.lit k))
  | .cmpSlot d imm =>
    if frameOK L d then
      match slotVal known S (48+d) with
      | some v => .ok {S with flags := some (.sub v (.lit imm))}
      | none => .fail (.slot here (48+d))
    else .fail (.frame here)
  | .load b r p =>
    if p.base == .rbp && p.index.isNone && !b then
      if frameOK L (-p.disp).toNat then
        match slotVal known S (48+(-p.disp).toNat) with
        | some v => S.put here r v
        | none => .fail (.slot here (48+(-p.disp).toNat))
      else .fail (.frame here)
    else if S.writes.isEmpty then
      match indexOf (addr S.regs p, if b then 1 else 8) loads with
      | some i => S.put here r (.val i)
      | none => .fail (.load here (addr S.regs p) (if b then 1 else 8))
    else .fail (.load here (addr S.regs p) (if b then 1 else 8))
  | .store b p r =>
    if p.base == .rbp && p.index.isNone && !b then
      if frameOK L (-p.disp).toNat then
        .ok {S with stack := assign (48+(-p.disp).toNat) (S.regs.get r) S.stack}
      else .fail (.frame here)
    else
      match indexOf (addr S.regs p, if b then 1 else 8) stores with
      | some i => .ok {S with writes := S.writes ++ [(i, S.regs.get r, if b then 1 else 8)]}
      | none => .fail (.store here (addr S.regs p) (if b then 1 else 8))
  | .loadZ wd r p =>
    if S.writes.isEmpty then
      match indexOf (addr S.regs p, wd.bytes) loads with
      | some i => S.put here r (.val i)
      | none => .fail (.load here (addr S.regs p) wd.bytes)
    else .fail (.load here (addr S.regs p) wd.bytes)
  | .storeN wd p r =>
    match indexOf (addr S.regs p, wd.bytes) stores with
    | some i => .ok {S with writes := S.writes ++ [(i, S.regs.get r, wd.bytes)]}
    | none => .fail (.store here (addr S.regs p) wd.bytes)
  | .mov32 r q => S.put here r (.zext32 (S.regs.get q))

def symOps (L : Layout) (known : List Nat) (loads stores : List (E × Nat)) (here : Nat) :
    St → List Inst → R
  | S, [] => .ok S
  | S, i :: is =>
    match symStep L known loads stores here S i with
    | .ok S' => symOps L known loads stores here S' is
    | .fail f => .fail f

/-- One fragment, looked up in the decoded program `codes`. Compaction at a
backedge keeps every tracked register and stack key, so it is invisible here. -/
def symFrag (L : Layout) (codes : List Code) (known : List Nat) (loads stores : List (E × Nat))
    (S : St) : R :=
  match codes.find? (fun b => b.pc == S.pc) with
  | none => .fail (.code S.pc)
  | some b => symOps L known loads stores S.pc {S with pc := b.nextPC} b.ops

def symRun (L : Layout) (codes : List Code) (known : List Nat) (loads stores : List (E × Nat)) :
    Nat → St → R
  | 0, S => .ok S
  | n+1, S =>
    match symFrag L codes known loads stores S with
    | .ok S' => symRun L codes known loads stores n S'
    | .fail f => .fail f

def start (pc : Nat) (dec : List Bool) : St := ⟨pc, Regs.init, none, [], [], [], dec⟩

/-- Heap writes in program order. Recursive rather than a fold so that
unfolding it reaches `writeBytes` before `writeBytes` itself unfolds. -/
def applyWrites (c : Ctx) : List (Nat × E × Nat) → Buf → Buf
  | [], buf => buf
  | (i, e, n) :: ws, buf => applyWrites c ws (writeBytes (c.offs.getD i 0) (e.eval c) n buf)

/-! ### Soundness -/

/-- What the caller proves about the start state of a run. Loads read the
start scratch (the executor refuses a heap load after a heap store); each
listed store address writes scratch at the matching offset. -/
structure Env (L : Layout) (a : Call) (c : Ctx) (known : List Nat) (loads stores : List (E × Nat)) :
    Prop where
  bp : c.s.r .rbp = a.sp - 48
  sp : c.s.r .rsp = a.sp - w L.frame
  known : ∀ k ∈ known, (c.s.stack k).isSome = true
  load : ∀ i e n, loads[i]? = some (e, n) → loadAt a c.s (e.eval c) n = some (c.vals.getD i 0)
  store : ∀ i e n, stores[i]? = some (e, n) → ∀ (t : Cpu) (v : W),
    t.scratch.size = c.s.scratch.size →
    storeAt a t (e.eval c) v n = {t with scratch := writeBytes (c.offs.getD i 0) v n t.scratch}

/-- A machine state agreeing with a symbolic state over the start state. -/
structure Rel (L : Layout) (a : Call) (c : Ctx) (S : St) (t : Cpu) : Prop where
  pc : t.pc = S.pc
  ok : t.ok = true
  live : t.returned = none
  regs : ∀ r, t.r r = (S.regs.get r).eval c
  sp : S.regs.rsp = .reg .rsp
  bp : S.regs.rbp = .reg .rbp
  flags : ∀ f, S.flags = some f → t.flags = some (f.eval c)
  slots : ∀ k v, lookup k S.stack = some v → t.stack k = some (v.eval c)
  aligned : ∀ k v, lookup k S.stack = some v → k % 8 = 0 ∧ k ≤ L.frame
  keep : ∀ k, k % 8 = 0 → k ≤ L.frame → lookup k S.stack = none → t.stack k = c.s.stack k
  scratch : t.scratch = applyWrites c S.writes c.s.scratch

theorem indexOf_get {x : E × Nat} : ∀ {l : List (E × Nat)} {i : Nat},
    indexOf x l = some i → l[i]? = some x
  | [], _, h => by simp [indexOf] at h
  | y :: ys, i, h => by
    simp only [indexOf] at h
    split at h
    · rename_i e
      cases h
      rw [beq_iff_eq] at e
      rw [e]; rfl
    · cases hj : indexOf x ys with
      | none => rw [hj] at h; cases h
      | some j =>
        rw [hj] at h
        cases h
        show (y :: ys)[j + 1]? = some x
        rw [List.getElem?_cons_succ]
        exact indexOf_get hj

theorem lookup_filter {j k : Nat} (hne : k ≠ j) : ∀ l : List (Nat × E),
    lookup j (l.filter fun e => e.1 != k) = lookup j l
  | [] => rfl
  | (k', v) :: rest => by
    by_cases hk : k' = k
    · subst hk
      have hj : (k' == j) = false := by simpa using hne
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lookup, hj]
      exact lookup_filter hne rest
    · have hb : (k' != k) = true := by simpa using hk
      simp only [List.filter_cons, hb, ↓reduceIte, lookup]
      split
      · rfl
      · exact lookup_filter hne rest

theorem lookup_assign (j k : Nat) (v : E) (l : List (Nat × E)) :
    lookup j (assign k v l) = if k == j then some v else lookup j l := by
  simp only [assign, lookup]
  split
  · rfl
  · rename_i h
    exact lookup_filter (by simpa using h) l

theorem lookup_none {k : Nat} : ∀ {l : List (Nat × E)}, k ∉ l.map Prod.fst → lookup k l = none
  | [], _ => rfl
  | (k', v) :: rest, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [lookup]
    have hb : (k' == k) = false := by
      rw [beq_eq_false_iff_ne]; exact fun e => h.1 e.symm
    rw [hb]
    exact lookup_none h.2

theorem addr_eval {c : Ctx} {t : Cpu} {g : Regs} (hr : ∀ r, t.r r = (g.get r).eval c)
    (p : Address) : effective t p = (addr g p).eval c := by
  rcases p with ⟨b, i, d⟩
  by_cases hd : d = 0#64 <;> cases i <;> simp [effective, addr, hd, E.eval, evalAluOp, hr]

theorem applyWrites_size (c : Ctx) : ∀ (ws : List (Nat × E × Nat)) (buf : Buf),
    (applyWrites c ws buf).size = buf.size
  | [], _ => rfl
  | (_, _, _) :: ws, _ => (applyWrites_size c ws _).trans (writeBytes_size _ _ _ _)

theorem applyWrites_snoc (c : Ctx) (wr : Nat × E × Nat) : ∀ (ws : List (Nat × E × Nat)) (buf : Buf),
    applyWrites c (ws ++ [wr]) buf =
      writeBytes (c.offs.getD wr.1 0) (wr.2.1.eval c) wr.2.2 (applyWrites c ws buf)
  | [], _ => rfl
  | (_, _, _) :: ws, _ => applyWrites_snoc c wr ws _

theorem loadAt_congr {a : Call} {s t : Cpu} (h : s.scratch = t.scratch) :
    loadAt a s = loadAt a t := by
  funext adr n
  simp only [loadAt, h]

theorem loadHeap_loadAt (a : Call) (s : Cpu) (adr : W) (b : Bool) :
    loadHeap a s adr b = loadAt a s adr (if b then 1 else 8) := by
  cases b
  · exact (loadAt_qword a s adr).symm
  · exact (loadAt_byte a s adr).symm

theorem requireB_true (s : Cpu) : requireB s true = s := by
  cases s; simp [requireB]

private theorem not_frame {r : Gpr} (h : (r == .rsp || r == .rbp) = false) :
    (Gpr.rsp == r) = false ∧ (Gpr.rbp == r) = false := by
  cases r <;> simp_all

theorem Rel.set {L : Layout} {a : Call} {c : Ctx} {S : St} {t : Cpu} (rel : Rel L a c S t)
    {r : Gpr} (hr : (r == .rsp || r == .rbp) = false) (e : E) :
    Rel L a c {S with regs := S.regs.set r e} (put t r (e.eval c)) where
  pc := rel.pc
  ok := rel.ok
  live := rel.live
  regs q := by
    show updateReg t.r r (e.eval c) q = ((S.regs.set r e).get q).eval c
    rw [Regs.get_set, updateReg]
    cases hq : q == r
    · simp only [Bool.false_eq_true, ite_false]; exact rel.regs q
    · rfl
  sp := by
    have h := Regs.get_set S.regs r e .rsp
    rw [(not_frame hr).1] at h
    exact h.trans rel.sp
  bp := by
    have h := Regs.get_set S.regs r e .rbp
    rw [(not_frame hr).2] at h
    exact h.trans rel.bp
  flags := rel.flags
  slots := rel.slots
  aligned := rel.aligned
  keep := rel.keep
  scratch := rel.scratch

theorem Rel.arith {L : Layout} {a : Call} {c : Ctx} {S : St} {t : Cpu} (rel : Rel L a c S t)
    {r : Gpr} (hr : (r == .rsp || r == .rbp) = false) (e : E) :
    Rel L a c {S with regs := S.regs.set r e, flags := none} (arith t r (e.eval c)) :=
  let h := rel.set hr e
  { pc := h.pc, ok := h.ok, live := h.live, regs := h.regs, sp := h.sp, bp := h.bp,
    flags := fun _ hf => (by cases hf), slots := h.slots, aligned := h.aligned, keep := h.keep,
    scratch := h.scratch }

theorem Rel.setFlags {L : Layout} {a : Call} {c : Ctx} {S : St} {t : Cpu} (rel : Rel L a c S t)
    (f : F) : Rel L a c {S with flags := some f} {t with flags := some (f.eval c)} where
  pc := rel.pc
  ok := rel.ok
  live := rel.live
  regs := rel.regs
  sp := rel.sp
  bp := rel.bp
  flags _ hf := by cases hf; rfl
  slots := rel.slots
  aligned := rel.aligned
  keep := rel.keep
  scratch := rel.scratch

theorem Rel.inFrame {L : Layout} {a : Call} {c : Ctx} {S : St} {t : Cpu} {known : List Nat} {loads stores : List (E × Nat)}
    (env : Env L a c known loads stores) (rel : Rel L a c S t) {d : Nat} (h : frameOK L d = true) :
    inFrame L a t d = true := by
  have hbp : t.r .rbp = a.sp - 48 := by
    rw [rel.regs, show S.regs.get .rbp = S.regs.rbp from rfl, rel.bp]; exact env.bp
  have hsp : t.r .rsp = a.sp - w L.frame := by
    rw [rel.regs, show S.regs.get .rsp = S.regs.rsp from rfl, rel.sp]; exact env.sp
  simp only [frameOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp [NobleByteLev.Native.inFrame, hbp, hsp, h.1.1, h.1.2, h.2]

theorem Rel.slotRead {L : Layout} {a : Call} {c : Ctx} {S : St} {t : Cpu} {known : List Nat}
    {loads stores : List (E × Nat)} (env : Env L a c known loads stores) (rel : Rel L a c S t)
    {d : Nat} {v : E} (hf : frameOK L d = true) (h : slotVal known S (48+d) = some v) :
    t.stack (48+d) = some (v.eval c) := by
  unfold slotVal at h
  split at h
  · rename_i v' hv'
    cases h
    exact rel.slots _ _ hv'
  · rename_i hnone
    split at h
    · rename_i hc
      cases h
      have hs := env.known _ (by simpa using hc)
      simp only [frameOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
      rw [rel.keep (48+d) (by omega) (by simp only [Layout.frame]; omega) hnone]
      show c.s.stack (48+d) = some ((c.s.stack (48+d)).getD 0)
      cases hc' : c.s.stack (48+d) with
      | none => rw [hc'] at hs; cases hs
      | some x => rfl
    · cases h

private theorem put_ok {S S' : St} {here : Nat} {r : Gpr} {e : E} (h : S.put here r e = .ok S') :
    (r == .rsp || r == .rbp) = false ∧ S' = {S with regs := S.regs.set r e} := by
  unfold St.put at h
  split at h
  · cases h
  · rename_i hc
    cases h
    exact ⟨by simpa using hc, rfl⟩

private theorem arith_ok {S S' : St} {here : Nat} {r : Gpr} {e : E}
    (h : S.arith here r e = .ok S') :
    (r == .rsp || r == .rbp) = false ∧ S' = {S with regs := S.regs.set r e, flags := none} := by
  unfold St.arith at h
  split at h
  · cases h
  · rename_i hc
    cases h
    exact ⟨by simpa using hc, rfl⟩

private theorem branch_ok {S S' : St} {here : Nat} {d : BitVec 32} (h : S.branch here d = .ok S') :
    ∃ pc, applyRel32 S.pc d = some pc ∧ S' = {S with pc} := by
  unfold St.branch at h
  split at h
  · rename_i pc hpc
    cases h
    exact ⟨pc, hpc, rfl⟩
  · cases h

/-- Moving to a new PC, or recording a decision, keeps the relation. -/
theorem Rel.withPC {L : Layout} {a : Call} {c : Ctx} {S : St} {t : Cpu} (rel : Rel L a c S t)
    (pc : Nat) : Rel L a c {S with pc} {t with pc} where
  pc := rfl
  ok := rel.ok
  live := rel.live
  regs := rel.regs
  sp := rel.sp
  bp := rel.bp
  flags := rel.flags
  slots := rel.slots
  aligned := rel.aligned
  keep := rel.keep
  scratch := rel.scratch

theorem Rel.bookkeep {L : Layout} {a : Call} {c : Ctx} {S : St} {t : Cpu} (rel : Rel L a c S t)
    (o : List Obl) (d : List Bool) : Rel L a c {S with obls := o, dec := d} t where
  pc := rel.pc
  ok := rel.ok
  live := rel.live
  regs := rel.regs
  sp := rel.sp
  bp := rel.bp
  flags := rel.flags
  slots := rel.slots
  aligned := rel.aligned
  keep := rel.keep
  scratch := rel.scratch

/-- Obligations only grow, and with all of them the step is faithful. -/
theorem symReg_sound {L : Layout} {a : Call} {c : Ctx} {S S' : St} {t : Cpu} {here : Nat}
    (rel : Rel L a c S t) (i : X86Inst) (h : symReg S here i = .ok S') :
    (∀ o ∈ S.obls, o ∈ S'.obls) ∧ ((∀ o ∈ S'.obls, o.Holds c) → Rel L a c S' (regOp a t i)) := by
  cases i with
  | movRR r q =>
    obtain ⟨hr, rfl⟩ := put_ok h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ (put t r (t.r q))
    rw [rel.regs q]; exact rel.set hr _
  | movImm64 r v =>
    obtain ⟨hr, rfl⟩ := put_ok h
    exact ⟨fun _ ho => ho, fun _ => rel.set hr (.lit v)⟩
  | movImm32Z r v =>
    obtain ⟨hr, rfl⟩ := put_ok h
    exact ⟨fun _ ho => ho, fun _ => rel.set hr (.lit (v.setWidth 64))⟩
  | movImm32S r v =>
    obtain ⟨hr, rfl⟩ := put_ok h
    exact ⟨fun _ ho => ho, fun _ => rel.set hr (.lit (v.signExtend 64))⟩
  | xorSelf32 r =>
    obtain ⟨hr, rfl⟩ := arith_ok h
    exact ⟨fun _ ho => ho, fun _ => rel.arith hr (.lit 0)⟩
  | aluRR op r q =>
    obtain ⟨hr, rfl⟩ := arith_ok h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ (arith t r (evalAluOp op (t.r r) (t.r q)))
    rw [rel.regs r, rel.regs q]; exact rel.arith hr (.alu op _ _)
  | aluRI8 op r v =>
    obtain ⟨hr, rfl⟩ := arith_ok h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ (arith t r (evalAluOp op (t.r r) (v.signExtend 64)))
    rw [rel.regs r]; exact rel.arith hr (.alu op _ (.lit _))
  | aluRI32 op r v =>
    obtain ⟨hr, rfl⟩ := arith_ok h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ (arith t r (evalAluOp op (t.r r) (v.signExtend 64)))
    rw [rel.regs r]; exact rel.arith hr (.alu op _ (.lit _))
  | imulRR r q =>
    obtain ⟨hr, rfl⟩ := arith_ok h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ (arith t r (t.r r * t.r q))
    rw [rel.regs r, rel.regs q]; exact rel.arith hr (.mul _ _)
  | shiftCl op r =>
    obtain ⟨hr, rfl⟩ := arith_ok h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ (arith t r (evalShiftOp op (t.r r) (t.r .rcx).toNat))
    rw [rel.regs r, rel.regs .rcx]; exact rel.arith hr (.shiftv op _ _)
  | shiftImm8 op r n =>
    obtain ⟨hr, rfl⟩ := arith_ok h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ (arith t r (evalShiftOp op (t.r r) n.toNat))
    rw [rel.regs r]; exact rel.arith hr (.shift op _ _)
  | cmpRR p q =>
    cases h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ {t with flags := some (flagsOfSub (t.r p) (t.r q))}
    rw [rel.regs p, rel.regs q]; exact rel.setFlags (.sub _ _)
  | cmpRI8 p v =>
    cases h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ {t with flags := some (flagsOfSub (t.r p) (v.signExtend 64))}
    rw [rel.regs p]; exact rel.setFlags (.sub _ (.lit _))
  | cmpRI32 p v =>
    cases h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ {t with flags := some (flagsOfSub (t.r p) (v.signExtend 64))}
    rw [rel.regs p]; exact rel.setFlags (.sub _ (.lit _))
  | testSelf p =>
    cases h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ {t with flags := some (flagsOfTest (t.r p))}
    rw [rel.regs p]; exact rel.setFlags (.test _)
  | incReg r =>
    obtain ⟨hr, rfl⟩ := arith_ok h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ (arith t r (t.r r + 1))
    rw [rel.regs r]; exact rel.arith hr (.alu .add _ (.lit 1))
  | setccAl cc =>
    simp only [symReg] at h
    split at h
    · rename_i x y hf
      obtain ⟨hr, rfl⟩ := put_ok h
      refine ⟨fun _ ho => ho, fun _ => ?_⟩
      have tf := rel.flags _ hf
      show Rel L a c _ (requireB (put t .rax ((t.r .rax &&& 0xffffffffffffff00) |||
        BitVec.ofNat 64 (evalCond cc (t.flags.getD .zero)).toNat)) t.flags.isSome)
      rw [tf, Option.getD_some, Option.isSome_some, requireB_true, rel.regs .rax]
      exact rel.set hr (.setsub cc x y _)
    · rename_i x hf
      obtain ⟨hr, rfl⟩ := put_ok h
      refine ⟨fun _ ho => ho, fun _ => ?_⟩
      have tf := rel.flags _ hf
      show Rel L a c _ (requireB (put t .rax ((t.r .rax &&& 0xffffffffffffff00) |||
        BitVec.ofNat 64 (evalCond cc (t.flags.getD .zero)).toNat)) t.flags.isSome)
      rw [tf, Option.getD_some, Option.isSome_some, requireB_true, rel.regs .rax]
      exact rel.set hr (.settest cc x _)
    · cases h
  | movzxAl r =>
    obtain ⟨hr, rfl⟩ := put_ok h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ (put t r (t.r .rax &&& 255))
    rw [rel.regs .rax]; exact rel.set hr (.low8 _)
  | jccRel32 cc d =>
    simp only [symReg] at h
    split at h
    · rename_i f b rest hf hd
      have tf := rel.flags _ hf
      have incl : ∀ o ∈ S.obls, o ∈ S.obls ++ [Obl.cond cc f b] := fun o ho =>
        List.mem_append_left _ ho
      have last : Obl.cond cc f b ∈ S.obls ++ [Obl.cond cc f b] :=
        List.mem_append_right _ (List.mem_singleton_self _)
      have rel' := rel.bookkeep (S.obls ++ [Obl.cond cc f b]) rest
      cases b with
      | false =>
        cases h
        refine ⟨incl, fun hO => ?_⟩
        have hc : evalCond cc (f.eval c) = false := hO _ last
        show Rel L a c _ (if evalCond cc ((requireB t t.flags.isSome).flags.getD .zero) then
          branch (requireB t t.flags.isSome) d else requireB t t.flags.isSome)
        rw [tf, Option.isSome_some, requireB_true, tf, Option.getD_some, hc]
        exact rel'
      | true =>
        simp only [ite_true] at h
        obtain ⟨pc, hpc, rfl⟩ := branch_ok h
        refine ⟨incl, fun hO => ?_⟩
        have hc : evalCond cc (f.eval c) = true := hO _ last
        show Rel L a c _ (if evalCond cc ((requireB t t.flags.isSome).flags.getD .zero) then
          branch (requireB t t.flags.isSome) d else requireB t t.flags.isSome)
        rw [tf, Option.isSome_some, requireB_true, tf, Option.getD_some, hc]
        show Rel L a c _ (match applyRel32 t.pc d with
          | some pc => {t with pc} | none => {t with ok := false})
        rw [rel.pc]
        simp only at hpc
        rw [hpc]
        exact rel'.withPC pc
    · cases h
    · cases h
  | jmpRel32 d =>
    obtain ⟨pc, hpc, rfl⟩ := branch_ok h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ (match applyRel32 t.pc d with
      | some pc => {t with pc} | none => {t with ok := false})
    rw [rel.pc, hpc]
    exact rel.withPC pc
  | pushReg _ | popReg _ | loadSpill _ _ | storeSpill _ _ | loadMemIdx _ _ _
  | storeMemIdx _ _ _ | ret => cases h

theorem Rel.save {L : Layout} {a : Call} {c : Ctx} {S : St} {t : Cpu} (rel : Rel L a c S t)
    {d : Nat} (hf : frameOK L d = true) (r : Gpr) :
    Rel L a c {S with stack := assign (48+d) (S.regs.get r) S.stack} (save t (48+d) (t.r r)) where
  pc := rel.pc
  ok := rel.ok
  live := rel.live
  regs := rel.regs
  sp := rel.sp
  bp := rel.bp
  flags := rel.flags
  slots k v hk := by
    simp only [lookup_assign] at hk
    show (if k == 48+d then some (t.r r) else t.stack k) = some (v.eval c)
    split at hk
    · rename_i he
      cases hk
      rw [beq_iff_eq] at he
      rw [← he]
      simp only [beq_self_eq_true, ↓reduceIte, rel.regs]
    · rename_i he
      have hne : (k == 48+d) = false := by
        simp only [Bool.not_eq_true, beq_eq_false_iff_ne] at he ⊢; omega
      rw [hne]
      exact rel.slots k v hk
  aligned k v hk := by
    simp only [lookup_assign] at hk
    split at hk
    · rename_i he
      rw [beq_iff_eq] at he
      subst he
      simp only [frameOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
      refine ⟨by omega, ?_⟩
      simp only [Layout.frame]; omega
    · exact rel.aligned k v hk
  keep k ha hb hk := by
    simp only [lookup_assign] at hk
    show (if k == 48+d then some (t.r r) else t.stack k) = c.s.stack k
    split at hk
    · cases hk
    · rename_i he
      have hne : (k == 48+d) = false := by
        simp only [Bool.not_eq_true, beq_eq_false_iff_ne] at he ⊢; omega
      rw [hne]
      exact rel.keep k ha hb hk
  scratch := rel.scratch

theorem Rel.write {L : Layout} {a : Call} {c : Ctx} {S : St} {t : Cpu} (rel : Rel L a c S t)
    (i : Nat) (r : Gpr) (n : Nat) :
    Rel L a c {S with writes := S.writes ++ [(i, S.regs.get r, n)]}
      {t with scratch := writeBytes (c.offs.getD i 0) (t.r r) n t.scratch} where
  pc := rel.pc
  ok := rel.ok
  live := rel.live
  regs := rel.regs
  sp := rel.sp
  bp := rel.bp
  flags := rel.flags
  slots := rel.slots
  aligned := rel.aligned
  keep := rel.keep
  scratch := by
    show writeBytes _ (t.r r) _ t.scratch = _
    rw [applyWrites_snoc, rel.scratch, rel.regs r]

theorem Rel.compact {L : Layout} {a : Call} {c : Ctx} {S : St} {t : Cpu} (rel : Rel L a c S t) :
    Rel L a c S (compact L t) where
  pc := (compact_pc L t).trans rel.pc
  ok := (compact_ok L t).trans rel.ok
  live := (compact_returned L t).trans rel.live
  regs r := by rw [(compact_preserves L t 0 rfl (Nat.zero_le _)).1]; exact rel.regs r
  sp := rel.sp
  bp := rel.bp
  flags f hf := (compact_flags L t).trans (rel.flags f hf)
  slots k v hk := by
    obtain ⟨ha, hb⟩ := rel.aligned k v hk
    rw [(compact_preserves L t k ha hb).2]
    exact rel.slots k v hk
  aligned := rel.aligned
  keep k ha hb hk := by
    rw [(compact_preserves L t k ha hb).2]
    exact rel.keep k ha hb hk
  scratch := (compact_scratch L t).trans rel.scratch

theorem symStep_sound {L : Layout} {a : Call} {c : Ctx} {known : List Nat} {loads stores : List (E × Nat)}
    {S S' : St} {t : Cpu} {here : Nat} (env : Env L a c known loads stores) (rel : Rel L a c S t)
    (i : Inst) (h : symStep L known loads stores here S i = .ok S') :
    (∀ o ∈ S.obls, o ∈ S'.obls) ∧ ((∀ o ∈ S'.obls, o.Holds c) → Rel L a c S' (step L a t i)) := by
  cases i with
  | reg x => exact symReg_sound rel x h
  | lea r p =>
    obtain ⟨hr, rfl⟩ := put_ok h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ (put t r (effective t p))
    rw [addr_eval rel.regs p]; exact rel.set hr _
  | imul r q k =>
    obtain ⟨hr, rfl⟩ := arith_ok h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ (arith t r (t.r q * k))
    rw [rel.regs q]; exact rel.arith hr (.mul _ (.lit k))
  | cmpSlot d imm =>
    simp only [symStep] at h
    split at h
    · rename_i hf
      split at h
      · rename_i v hv
        cases h
        refine ⟨fun _ ho => ho, fun _ => ?_⟩
        have hk := rel.slotRead env hf hv
        have hin := rel.inFrame env hf
        show Rel L a c _ {readSlot L a t d with flags := some (flagsOfSub (t.slot d) imm)}
        have hrd : readSlot L a t d = t := by
          rw [readSlot, hin, hk, Option.isSome_some, Bool.and_self, requireB_true]
        rw [hrd, Cpu.slot, hk, Option.getD_some]
        exact rel.setFlags (.sub v (.lit imm))
      · cases h
    · cases h
  | load b r p =>
    simp only [symStep] at h
    simp only [step]
    split
    · rename_i hc
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
      split at h
      · rename_i hf
        split at h
        · rename_i v hv
          obtain ⟨hr, rfl⟩ := put_ok h
          refine ⟨fun _ ho => ho, fun _ => ?_⟩
          have hk := rel.slotRead env hf hv
          have hin := rel.inFrame env hf
          have hrd : readSlot L a t (-p.disp).toNat = t := by
            rw [readSlot, hin, hk, Option.isSome_some, Bool.and_self, requireB_true]
          rw [hrd, Cpu.slot, hk, Option.getD_some]
          exact rel.set hr v
        · cases h
      · cases h
    · rename_i hc
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
      split at h
      · rename_i hw
        split at h
        · rename_i j hj
          obtain ⟨hr, rfl⟩ := put_ok h
          refine ⟨fun _ ho => ho, fun _ => ?_⟩
          have hl := env.load j _ _ (indexOf_get hj)
          have hscr : t.scratch = c.s.scratch := by
            rw [rel.scratch, List.isEmpty_iff.mp hw]; rfl
          rw [addr_eval rel.regs p, loadHeap_loadAt, loadAt_congr hscr, hl, Option.isSome_some,
            requireB_true, Option.getD_some]
          exact rel.set hr (.val j)
        · cases h
      · cases h
  | store b p r =>
    simp only [symStep] at h
    simp only [step]
    split
    · rename_i hc
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
      split at h
      · rename_i hf
        cases h
        refine ⟨fun _ ho => ho, fun _ => ?_⟩
        rw [rel.inFrame env hf, requireB_true]
        exact rel.save hf r
      · cases h
    · rename_i hc
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
      split at h
      · rename_i j hj
        cases h
        refine ⟨fun _ ho => ho, fun _ => ?_⟩
        have hsz : t.scratch.size = c.s.scratch.size := by rw [rel.scratch, applyWrites_size]
        rw [addr_eval rel.regs p, ← storeAt_legacy, env.store j _ _ (indexOf_get hj) t (t.r r) hsz]
        exact rel.write j r _
      · cases h
  | loadZ wd r p =>
    simp only [symStep] at h
    split at h
    · rename_i hw
      split at h
      · rename_i j hj
        obtain ⟨hr, rfl⟩ := put_ok h
        refine ⟨fun _ ho => ho, fun _ => ?_⟩
        have hl := env.load j _ _ (indexOf_get hj)
        have hscr : t.scratch = c.s.scratch := by
          rw [rel.scratch, List.isEmpty_iff.mp hw]; rfl
        show Rel L a c _ (put (requireB t (loadAt a t (effective t p) wd.bytes).isSome) r
          ((loadAt a t (effective t p) wd.bytes).getD 0))
        rw [addr_eval rel.regs p, loadAt_congr hscr, hl, Option.isSome_some, requireB_true,
          Option.getD_some]
        exact rel.set hr (.val j)
      · cases h
    · cases h
  | storeN wd p r =>
    simp only [symStep] at h
    split at h
    · rename_i j hj
      cases h
      refine ⟨fun _ ho => ho, fun _ => ?_⟩
      have hsz : t.scratch.size = c.s.scratch.size := by rw [rel.scratch, applyWrites_size]
      show Rel L a c _ (storeAt a t (effective t p) (t.r r) wd.bytes)
      rw [addr_eval rel.regs p, env.store j _ _ (indexOf_get hj) t (t.r r) hsz]
      exact rel.write j r _
    · cases h
  | mov32 r q =>
    obtain ⟨hr, rfl⟩ := put_ok h
    refine ⟨fun _ ho => ho, fun _ => ?_⟩
    show Rel L a c _ (put t r (((t.r q).setWidth 32).setWidth 64))
    rw [rel.regs q]; exact rel.set hr (.zext32 _)

private theorem put_obls {S S' : St} {here : Nat} {r : Gpr} {e : E}
    (h : S.put here r e = .ok S') : S'.obls = S.obls := by
  obtain ⟨_, rfl⟩ := put_ok h; rfl

private theorem arith_obls {S S' : St} {here : Nat} {r : Gpr} {e : E}
    (h : S.arith here r e = .ok S') : S'.obls = S.obls := by
  obtain ⟨_, rfl⟩ := arith_ok h; rfl

private theorem branch_obls {S S' : St} {here : Nat} {d : BitVec 32}
    (h : S.branch here d = .ok S') : S'.obls = S.obls := by
  obtain ⟨_, _, rfl⟩ := branch_ok h; rfl

theorem symReg_obls {S S' : St} {here : Nat} (i : X86Inst) (h : symReg S here i = .ok S') :
    ∀ o ∈ S.obls, o ∈ S'.obls := by
  intro o ho
  cases i with
  | movRR | movImm64 | movImm32Z | movImm32S | movzxAl => rw [put_obls h]; exact ho
  | xorSelf32 | aluRR | aluRI8 | aluRI32 | imulRR | shiftCl | shiftImm8 | incReg =>
    rw [arith_obls h]; exact ho
  | cmpRR | cmpRI8 | cmpRI32 | testSelf => cases h; exact ho
  | setccAl cc =>
    simp only [symReg] at h
    split at h
    · rw [put_obls h]; exact ho
    · rw [put_obls h]; exact ho
    · cases h
  | jccRel32 cc d =>
    simp only [symReg] at h
    split at h
    · rename_i f b rest _ _
      cases b with
      | false => cases h; exact List.mem_append_left _ ho
      | true =>
        simp only [ite_true] at h
        rw [branch_obls h]; exact List.mem_append_left _ ho
    · cases h
    · cases h
  | jmpRel32 d => rw [branch_obls h]; exact ho
  | pushReg _ | popReg _ | loadSpill _ _ | storeSpill _ _ | loadMemIdx _ _ _
  | storeMemIdx _ _ _ | ret => cases h

theorem symStep_obls {L : Layout} {known : List Nat} {loads stores : List (E × Nat)} {S S' : St} {here : Nat}
    (i : Inst) (h : symStep L known loads stores here S i = .ok S') : ∀ o ∈ S.obls, o ∈ S'.obls := by
  intro o ho
  cases i with
  | reg x => exact symReg_obls x h o ho
  | lea => rw [put_obls h]; exact ho
  | imul => rw [arith_obls h]; exact ho
  | cmpSlot d imm =>
    simp only [symStep] at h
    split at h
    · split at h
      · cases h; exact ho
      · cases h
    · cases h
  | load b r p =>
    simp only [symStep] at h
    split at h
    · split at h
      · split at h
        · rw [put_obls h]; exact ho
        · cases h
      · cases h
    · split at h
      · split at h
        · rw [put_obls h]; exact ho
        · cases h
      · cases h
  | store b p r =>
    simp only [symStep] at h
    split at h
    · split at h
      · cases h; exact ho
      · cases h
    · split at h
      · cases h; exact ho
      · cases h
  | loadZ wd r p =>
    simp only [symStep] at h
    split at h
    · split at h
      · rw [put_obls h]; exact ho
      · cases h
    · cases h
  | storeN wd p r =>
    simp only [symStep] at h
    split at h
    · cases h; exact ho
    · cases h
  | mov32 => rw [put_obls h]; exact ho

theorem symOps_obls {L : Layout} {known : List Nat} {loads stores : List (E × Nat)} {here : Nat} :
    ∀ (ops : List Inst) (S S' : St), symOps L known loads stores here S ops = .ok S' →
      ∀ o ∈ S.obls, o ∈ S'.obls
  | [], S, S', h => by cases h; exact fun _ ho => ho
  | i :: is, S, S', h => by
    simp only [symOps] at h
    split at h
    · rename_i S1 h1
      exact fun o ho => symOps_obls is S1 S' h o (symStep_obls i h1 o ho)
    · cases h

theorem symOps_sound {L : Layout} {a : Call} {c : Ctx} {known : List Nat} {loads stores : List (E × Nat)}
    {here : Nat} (env : Env L a c known loads stores) :
    ∀ (ops : List Inst) (S S' : St) (t : Cpu), Rel L a c S t →
      symOps L known loads stores here S ops = .ok S' → (∀ o ∈ S'.obls, o.Holds c) →
      Rel L a c S' (ops.foldl (step L a) t)
  | [], S, S', t, rel, h, _ => by cases h; exact rel
  | i :: is, S, S', t, rel, h, hO => by
    simp only [symOps] at h
    split at h
    · rename_i S1 h1
      have hO1 : ∀ o ∈ S1.obls, o.Holds c := fun o ho => hO o (symOps_obls is S1 S' h o ho)
      exact symOps_sound env is S1 S' _ ((symStep_sound env rel i h1).2 hO1) h hO
    · cases h

theorem symFrag_obls {L : Layout} {codes : List Code} {known : List Nat} {loads stores : List (E × Nat)}
    {S S' : St} (h : symFrag L codes known loads stores S = .ok S') : ∀ o ∈ S.obls, o ∈ S'.obls := by
  unfold symFrag at h
  split at h
  · cases h
  · exact fun o ho => symOps_obls _ _ S' h o ho

theorem symFrag_sound {L : Layout} {a : Call} {c : Ctx} {codes : List Code}
    {known : List Nat} {loads stores : List (E × Nat)} {S S' : St} {t : Cpu} (env : Env L a c known loads stores)
    (hprog : program L = codes) (rel : Rel L a c S t)
    (h : symFrag L codes known loads stores S = .ok S') (hO : ∀ o ∈ S'.obls, o.Holds c) :
    Rel L a c S' (tick L a S.pc t) := by
  unfold symFrag at h
  split at h
  · cases h
  · rename_i b hb
    have hat : atPC L S.pc = some b := by rw [atPC, hprog]; exact hb
    have re := symOps_sound env b.ops _ S' _ (rel.withPC b.nextPC) h hO
    show Rel L a c S' (match atPC L S.pc with
      | none => {t with ok := false}
      | some b => shrink L (evalCode L a b t) S.pc)
    rw [hat]
    show Rel L a c S' (if (evalCode L a b t).pc ≤ S.pc then
      compact L (evalCode L a b t) else evalCode L a b t)
    split
    · exact re.compact
    · exact re

theorem symRun_obls {L : Layout} {codes : List Code} {known : List Nat} {loads stores : List (E × Nat)} :
    ∀ (n : Nat) (S S' : St), symRun L codes known loads stores n S = .ok S' →
      ∀ o ∈ S.obls, o ∈ S'.obls
  | 0, S, S', h => by cases h; exact fun _ ho => ho
  | n+1, S, S', h => by
    simp only [symRun] at h
    split at h
    · rename_i S1 h1
      exact fun o ho => symRun_obls n S1 S' h o (symFrag_obls h1 o ho)
    · cases h

theorem symRun_sound {L : Layout} {a : Call} {c : Ctx} {codes : List Code}
    {known : List Nat} {loads stores : List (E × Nat)} (env : Env L a c known loads stores) (hprog : program L = codes) :
    ∀ (n : Nat) (S S' : St) (t : Cpu), Rel L a c S t →
      symRun L codes known loads stores n S = .ok S' → (∀ o ∈ S'.obls, o.Holds c) →
      ∃ u, Path L a n t u ∧ Rel L a c S' u
  | 0, S, S', t, rel, h, _ => by cases h; exact ⟨t, .nil t, rel⟩
  | n+1, S, S', t, rel, h, hO => by
    simp only [symRun] at h
    split at h
    · rename_i S1 h1
      have hO1 : ∀ o ∈ S1.obls, o.Holds c := fun o ho => hO o (symRun_obls n S1 S' h o ho)
      have rel1 := symFrag_sound env hprog rel h1 hO1
      have adv : advance L a t = some (tick L a S.pc t) := by
        show (if t.ok && t.returned.isNone && (tick L a t.pc t).ok then
          some (tick L a t.pc t) else none) = _
        rw [rel.pc, rel.ok, rel.live, rel1.ok]
        rfl
      obtain ⟨u, hp, hu⟩ := symRun_sound env hprog n S1 S' _ rel1 h hO
      refine ⟨u, ?_, hu⟩
      have hc := Path.cat (Path.step adv) hp
      rwa [Nat.add_comm] at hc
    · cases h

theorem start_rel {L : Layout} {a : Call} {c : Ctx} {dec : List Bool}
    (hok : c.s.ok = true) (hlive : c.s.returned = none) : Rel L a c (start c.s.pc dec) c.s where
  pc := rfl
  ok := hok
  live := hlive
  regs r := by rw [start, Regs.get_init]; rfl
  sp := rfl
  bp := rfl
  flags _ hf := by cases hf
  slots _ _ h := by cases h
  aligned _ _ h := by cases h
  keep _ _ _ _ := rfl
  scratch := rfl

/-- An accepted run is a machine path from the start state that ends related
to the symbolic result, given the caller's facts and the recorded branch
conditions. -/
theorem run_sound {L : Layout} {a : Call} {c : Ctx} {codes : List Code} {known : List Nat}
    {loads stores : List (E × Nat)} {n : Nat} {dec : List Bool} {S : St}
    (env : Env L a c known loads stores) (hprog : program L = codes)
    (hok : c.s.ok = true) (hlive : c.s.returned = none)
    (hrun : symRun L codes known loads stores n (start c.s.pc dec) = .ok S)
    (hO : ∀ o ∈ S.obls, o.Holds c) :
    ∃ t, Path L a n c.s t ∧ Rel L a c S t :=
  symRun_sound env hprog n _ S c.s (start_rel hok hlive) hrun hO

end NobleByteLev.Native.Sym
