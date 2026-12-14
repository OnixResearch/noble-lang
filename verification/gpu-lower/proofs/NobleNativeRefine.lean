import NobleNativeSym
import NobleBoundedBreakSem

/-!
Translation validation of a decoded native image against its NSSA source.

`validate` walks the source statement tree (`NobleBoundedBreakSem.SWBreakStmt`)
and the native image together. Source statements are evaluated symbolically
over the values held at the start of the current path; native fragments are
run by the symbolic executor of `NobleNativeSym`. Paths end at loop heads,
loop exits and the epilogue, where the slots live there must sit in their
reported locations with equal values (up to `norm`). Branches are matched by
comparing each native jump condition with the source condition it decides.

The lowering's location report supplies slot locations, loop heads and exits
with their live slots, the epilogue offset, the saved registers and the frame
size. It is untrusted: a wrong hint makes `validate` return `false`. The
prologue and epilogue are checked against the layout by effect, in either
immediate width.
-/
set_option autoImplicit false
namespace NobleNative.Refine
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleNative NobleNative.Sym
open NobleBoundedBreakSem (SWBreakStmt SWBreakProg swBreakSlotNotWritten)
open X86_64CallLinkSem (ScalarBinOp LoadWidth)
open X86_64StoreWorldSem (StoreWidth MemRegionClass)

/-! ### Hints from the location report -/

/-- Where the lowering keeps a slot: a register, the stack word at `rbp - d`,
a folded constant, nowhere (consumed by a fused instruction) or never read. -/
inductive SLoc where
  | reg (r : Gpr)
  | stack (d : Nat)
  | const (v : W)
  | none
  | dead
  deriving DecidableEq, Repr

/-- A loop: head and exit offsets and the slots live at each. -/
structure LoopInfo where
  head : Nat
  exit : Nat
  live : List Nat
  exitLive : List Nat
  deriving DecidableEq, Repr

structure Hints where
  locs : List SLoc
  loops : List LoopInfo
  epi : Nat
  deriving DecidableEq, Repr

def Hints.loc (H : Hints) (k : Nat) : SLoc := H.locs.getD k .none

def Hints.loop (H : Hints) (pc : Nat) : Option LoopInfo := H.loops.find? (·.head == pc)

/-- The value of a located slot at the start of a path. -/
def SLoc.start (L : Layout) : SLoc → Option E
  | .reg r => some (.reg r)
  | .stack d => some (.slot (L.top+d))
  | .const v => some (.lit v)
  | .none | .dead => Option.none

/-! ### Source operations as expressions -/

def srcOp : ScalarBinOp → E → E → E
  | .add, x, y => .alu .add x y
  | .sub, x, y => .alu .sub x y
  | .mul, x, y => .mul x y
  | .band, x, y => .alu .band x y
  | .bor, x, y => .alu .bor x y
  | .bxor, x, y => .alu .bxor x y
  | .shl, x, y => .shiftv .shl x y
  | .shr, x, y => .shiftv .shr x y
  | .eq, x, y => .low8 (.setsub .eq x y (.lit 0))
  | .ne, x, y => .low8 (.setsub .ne x y (.lit 0))
  | .ult, x, y => .low8 (.setsub .ult x y (.lit 0))
  | .ule, x, y => .low8 (.setsub .ule x y (.lit 0))
  | .slt, x, y => .low8 (.setsub .slt x y (.lit 0))
  | .sle, x, y => .low8 (.setsub .sle x y (.lit 0))

/-! ### Normal form

Sums are flattened, their summands ordered by a serialization key and their
literals folded into one trailing literal; the operands of other commutative
operations are ordered by the same key. Literal shift counts are folded, a
comparison read through `low8` ignores the bits `setcc` keeps, and `>`/`≥`
become `<`/`≤` with swapped operands. -/

def gprKey (r : Gpr) : Nat := r.enc.toNat

def aluKey : AluOp → Nat
  | .add => 0 | .sub => 1 | .band => 2 | .bor => 3 | .bxor => 4

def ccKey : CondCode → Nat
  | .eq => 0 | .ne => 1 | .ult => 2 | .uge => 3 | .ule => 4
  | .ugt => 5 | .slt => 6 | .sge => 7 | .sle => 8 | .sgt => 9

def shKey : ShiftOp → Nat
  | .shl => 0 | .shr => 1

def ekey : E → List Nat
  | .reg r => [0, gprKey r]
  | .slot k => [1, k]
  | .val i => [2, i]
  | .lit v => [3, v.toNat]
  | .alu op x y => [4, aluKey op] ++ ekey x ++ ekey y
  | .mul x y => [5] ++ ekey x ++ ekey y
  | .shift op x n => [6, shKey op, n] ++ ekey x
  | .shiftv op x y => [7, shKey op] ++ ekey x ++ ekey y
  | .setsub cc x y d => [8, ccKey cc] ++ ekey x ++ ekey y ++ ekey d
  | .settest cc x d => [9, ccKey cc] ++ ekey x ++ ekey d
  | .low8 x => [10] ++ ekey x
  | .zext32 x => [11] ++ ekey x

def keyLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && keyLt as bs)

def commAlu : AluOp → Bool
  | .add | .band | .bor | .bxor => true
  | .sub => false

/-- Order the operands of a commutative operation. -/
def ordered (x y : E) : E × E := if keyLt (ekey y) (ekey x) then (y, x) else (x, y)

/-- The summands of a sum and its literal part. -/
def summands : E → List E × W
  | .alu .add x y => ((summands x).1 ++ (summands y).1, (summands x).2 + (summands y).2)
  | .lit v => ([], v)
  | e => ([e], 0)

def insertKey (e : E) : List E → List E
  | [] => [e]
  | f :: fs => if keyLt (ekey f) (ekey e) then f :: insertKey e fs else e :: f :: fs

def sortKeys (l : List E) : List E := l.foldr insertKey []

/-- Summands added left to right, then the literal unless it is zero. -/
def sumOf : List E → W → E
  | [], c => .lit c
  | t :: ts, c =>
    let s := ts.foldl (fun acc u => .alu .add acc u) t
    if c == 0 then s else .alu .add s (.lit c)

def mkAlu (op : AluOp) (x y : E) : E :=
  match op with
  | .add => sumOf (sortKeys ((summands x).1 ++ (summands y).1)) ((summands x).2 + (summands y).2)
  | _ =>
    if commAlu op then
      let (p, q) := ordered x y
      .alu op p q
    else .alu op x y

def mkMul (x y : E) : E := let (p, q) := ordered x y; .mul p q

def mkShiftv (op : ShiftOp) (x y : E) : E :=
  match y with
  | .lit v => .shift op x (v.toNat % 64)
  | _ => .shiftv op x y

/-- The condition `cc` on `cmp x, y` as a canonical comparison. -/
def mkCmp (cc : CondCode) (x y : E) : E :=
  match cc with
  | .ugt => .low8 (.setsub .ult y x (.lit 0))
  | .uge => .low8 (.setsub .ule y x (.lit 0))
  | .sgt => .low8 (.setsub .slt y x (.lit 0))
  | .sge => .low8 (.setsub .sle y x (.lit 0))
  | .eq => let (p, q) := ordered x y; .low8 (.setsub .eq p q (.lit 0))
  | .ne => let (p, q) := ordered x y; .low8 (.setsub .ne p q (.lit 0))
  | cc => .low8 (.setsub cc x y (.lit 0))

def mkLow8 (x : E) : E :=
  match x with
  | .setsub cc a b _ => mkCmp cc a b
  | .settest .eq a _ => mkCmp .eq a (.lit 0)
  | .settest .ne a _ => mkCmp .ne a (.lit 0)
  | _ => .low8 x

def norm : E → E
  | .alu op x y => mkAlu op (norm x) (norm y)
  | .mul x y => mkMul (norm x) (norm y)
  | .shift op x n => .shift op (norm x) (n % 64)
  | .shiftv op x y => mkShiftv op (norm x) (norm y)
  | .setsub cc x y d => .setsub cc (norm x) (norm y) (norm d)
  | .settest cc x d => .settest cc (norm x) (norm d)
  | .low8 x => mkLow8 (norm x)
  | .zext32 x => .zext32 (norm x)
  | e => e

/-! ### Branch conditions

A path fact `(e, nz)` says the source value `e` is nonzero exactly when `nz`.
`decides cc f e` is the native decision `evalCond cc f` on a path where `e`
is nonzero, when the two are related by one of the rules below. -/

def negCC : CondCode → CondCode
  | .eq => .ne | .ne => .eq | .ult => .uge | .uge => .ult | .ule => .ugt
  | .ugt => .ule | .slt => .sge | .sge => .slt | .sle => .sgt | .sgt => .sle

def decides (cc : CondCode) (f : F) (e : E) : Option Bool :=
  let ne := norm e
  match f with
  | .sub x y =>
    if norm (.low8 (.setsub cc x y (.lit 0))) == ne then some true
    else if norm (.low8 (.setsub (negCC cc) x y (.lit 0))) == ne then some false
    else if norm y == .lit 0 && norm x == ne then
      (if cc == .ne then some true else if cc == .eq then some false else none)
    else none
  | .test x =>
    if norm x == ne then
      (if cc == .ne then some true else if cc == .eq then some false else none)
    else none

def oblOK : Obl → E × Bool → Bool
  | .cond cc f b, (e, nz) =>
    match decides cc f e with
    | some t => b == (t == nz)
    | none => false

/-! ### Paths -/

/-- A path from a sync point: native decisions and the source facts that
justify them, the source slot values as expressions, and the heap accesses
in source order. `seedL`/`seedS` are the native address forms of the same
accesses, position for position. `entry` marks the path that starts after
the prologue, inside fragment 0. -/
structure PS where
  pc0 : Nat
  entry : Bool
  known : List Nat
  dec : List Bool
  facts : List (E × Bool)
  env : List (Nat × E)
  loads : List (E × Nat)
  stores : List (E × Nat × E)
  seedL : List (E × Nat)
  seedS : List (E × Nat)
  deriving DecidableEq, Repr

def PS.val (ps : PS) (k : Nat) : Option E := lookup k ps.env

def PS.set (ps : PS) (k : Nat) (e : E) : PS := {ps with env := assign k e ps.env}

def PS.drop (ps : PS) (ks : List Nat) : PS :=
  {ps with env := ps.env.filter fun p => !ks.contains p.1}

def PS.branch (ps : PS) (b : Bool) (nz : Bool) (e : E) : PS :=
  {ps with dec := ps.dec ++ [b], facts := ps.facts ++ [(e, nz)]}

/-- The path starting at a sync point where `live` sit in their locations. -/
def fresh (L : Layout) (H : Hints) (pc : Nat) (live : List Nat) : PS :=
  let env := live.filterMap fun k => ((H.loc k).start L).map fun e => (k, e)
  let known := live.filterMap fun k => match H.loc k with
    | .stack d => some (L.top+d)
    | _ => none
  ⟨pc, false, known, [], [], env, [], [], [], []⟩

/-- Index of the first load with this address form and width. -/
def findLoad (a : E) (n : Nat) : List (E × Nat) → Option Nat
  | [] => none
  | (b, m) :: rest => if norm b == norm a && m == n then some 0 else (findLoad a n rest).map (· + 1)

/-- Register a heap load (refused after a heap store on the same path). -/
def PS.load (ps : PS) (k : Nat) (a : E) (n : Nat) : Option PS :=
  if !ps.stores.isEmpty then none
  else match findLoad a n ps.loads with
    | some i => some (ps.set k (.val i))
    | none =>
      some {ps.set k (.val ps.loads.length) with
        loads := ps.loads ++ [(a, n)], seedL := ps.seedL ++ [(a, n)]}

def PS.store (ps : PS) (a : E) (n : Nat) (v : E) : PS :=
  {ps with stores := ps.stores ++ [(a, n, v)], seedS := ps.seedS ++ [(a, n)]}

/-! ### Native runs -/

/-- `rsp ← rsp op n` with an 8- or 32-bit immediate. -/
def rspImm (op : AluOp) (n : Nat) : X86Inst → Bool
  | .aluRI8 op' r v => op' == op && r == .rsp && decide (n < 128) && v == BitVec.ofNat 8 n
  | .aluRI32 op' r v => op' == op && r == .rsp && decide (n < 2^31) && v == BitVec.ofNat 32 n
  | _ => false

def pushOps (rs : List Gpr) : List Inst := rs.map fun r => .reg (.pushReg r)

/-- Instructions in the prologue: the pushes, then `push rbp; mov rbp, rsp;
sub rsp, locals` when there are locals. -/
def proLen (L : Layout) : Nat := L.saved.length + if L.locals = 0 then 0 else 3

/-- The prologue of the layout at the start of `ops`. -/
def proOK (L : Layout) (ops : List Inst) : Bool :=
  ops.take L.saved.length == pushOps L.saved &&
  (L.locals == 0 ||
    match ops.drop L.saved.length with
    | .reg (.pushReg .rbp) :: .reg (.movRR .rbp .rsp) :: .reg i :: _ => rspImm .sub L.locals i
    | _ => false)

/-- The first step of a path: one fragment, or after the prologue the rest of
fragment 0. -/
def first (L : Layout) (codes : List Code) (ps : PS) (S : St) : R :=
  if ps.entry then
    match codes.find? (fun b => b.pc == 0) with
    | none => .fail (.code 0)
    | some b => symOps L ps.known ps.seedL ps.seedS 0 {S with pc := b.nextPC} (b.ops.drop (proLen L))
  else symFrag L codes ps.known ps.seedL ps.seedS S

/-- Run fragments until `pc` with every decision used. -/
def runTo (L : Layout) (codes : List Code) (ps : PS) (target : Nat) : Nat → Nat → St → Except Fail (Nat × St)
  | 0, _, S => .error (.code S.pc)
  | fuel+1, n, S =>
    if S.dec.isEmpty && S.pc == target && !(ps.entry && n == 0) then .ok (n, S)
    else
      let r := if n == 0 then first L codes ps S
        else symFrag L codes ps.known ps.seedL ps.seedS S
      match r with
      | .ok S' => runTo L codes ps target fuel (n+1) S'
      | .fail f => .error f

/-- Run fragments until every decision is used; also the PC of the last fragment. -/
def runOut (L : Layout) (codes : List Code) (ps : PS) : Nat → Nat → Nat → St → Except Fail (Nat × St)
  | 0, _, _, S => .error (.code S.pc)
  | fuel+1, n, last, S =>
    if n != 0 && S.dec.isEmpty then .ok (last, S)
    else
      let r := if n == 0 then first L codes ps S
        else symFrag L codes ps.known ps.seedL ps.seedS S
      match r with
      | .ok S' => runOut L codes ps fuel (n+1) S.pc S'
      | .fail f => .error f

/-- Replace a seed with the native address form the code computes. -/
def reseed (ps : PS) : Fail → Option PS
  | .load _ e n =>
    match findLoad e n ps.loads with
    | some i => if ps.seedL[i]? == some (e, n) then none else some {ps with seedL := ps.seedL.set i (e, n)}
    | none => none
  | .store _ e n =>
    match findLoad e n (ps.stores.map fun s => (s.1, s.2.1)) with
    | some i => if ps.seedS[i]? == some (e, n) then none else some {ps with seedS := ps.seedS.set i (e, n)}
    | none => none
  | _ => none

/-- Run `k` with seed discovery. -/
def discover {α : Type} (k : PS → Except Fail α) : Nat → PS → Option (PS × α)
  | 0, _ => none
  | fuel+1, ps =>
    match k ps with
    | .ok x => some (ps, x)
    | .error f => (reseed ps f).bind (discover k fuel)

def runFuel : Nat := 4096

def PS.start (ps : PS) : St := Sym.start ps.pc0 ps.dec

/-- The decided jump at the end of the path: its fragment, condition and flags. -/
def probe (L : Layout) (codes : List Code) (ps : PS) : Option (PS × Nat × CondCode × F) :=
  let ps1 := {ps with dec := ps.dec ++ [true]}
  match discover (fun q => runOut L codes q runFuel 0 q.pc0 q.start) (ps.seedL.length + ps.seedS.length + 2) ps1 with
  | some (q, (here, S)) =>
    match S.obls.getLast? with
    | some (.cond cc f _) => some ({ps with seedL := q.seedL, seedS := q.seedS}, here, cc, f)
    | none => none
  | none => none

/-! ### Sync points -/

def slotOK (L : Layout) (H : Hints) (ps : PS) (S : St) (k : Nat) : Bool :=
  match H.loc k, ps.val k with
  | .reg r, some e => r != .rsp && r != .rbp && norm (S.regs.get r) == norm e
  | .stack d, some e => frameOK L d && match slotVal ps.known S (L.top+d) with
    | some e' => norm e' == norm e
    | none => false
  | .const v, some e => norm e == .lit v
  | _, _ => false

/-- The SysV callee-saved registers other than `rbp`. -/
def calleeSaved : List Gpr := [.rbx, .r12, .r13, .r14, .r15]

/-- Callee-saved registers the prologue does not save; a path must leave them
as it found them. -/
def unsaved (L : Layout) : List Gpr := calleeSaved.filter fun r => !L.saved.contains r

/-- A native heap write matches a source store: width, value, and the
address and width of the seed it used. -/
def wrOK (seeds : List (E × Nat)) : (Nat × E × Nat) × (E × Nat × E) → Bool
  | ((i, v, n), (a, n', v')) =>
    n == n' && norm v == norm v' &&
    match seeds[i]? with
    | some (a', m) => norm a' == norm a && m == n
    | none => false

def writesOK (ps : PS) (S : St) : Bool :=
  S.writes.length == ps.stores.length && (S.writes.zip ps.stores).all (wrOK ps.seedS)

/-- The path reaches `pc` within at most `codes.length` fragments, where `live`
sit in their locations. -/
def syncTo (L : Layout) (codes : List Code) (H : Hints) (ps : PS) (pc : Nat) (live : List Nat) : Bool :=
  match discover (fun q => runTo L codes q pc runFuel 0 q.start)
      (ps.seedL.length + ps.seedS.length + 2) ps with
  | some (q, (m, S)) =>
    decide (m ≤ codes.length) &&
    S.obls.length == q.facts.length &&
    (S.obls.zip q.facts).all (fun p => oblOK p.1 p.2) &&
    S.stack.all (fun p => L.top < p.1) &&
    (unsaved L).all (fun r => S.regs.get r == .reg r) &&
    live.all (slotOK L H q S) && writesOK q S
  | none => false

/-! ### The walk -/

/-- Leaf statements whose code the lowering omits: writes to slots without
storage. -/
def quiet (H : Hints) : SWBreakStmt → Bool
  | .nop => true
  | .setConst d _ => match H.loc d with | .const _ | .dead => true | _ => false
  | .copy d s => d == s || H.loc d == .dead
  | .binOp _ d _ _ => H.loc d == .dead
  | .pair a b => quiet H a && quiet H b
  | _ => false

def written : SWBreakStmt → List Nat
  | .setConst d _ | .copy d _ | .binOp _ d _ _ | .load _ _ d _ _ | .loadBE _ _ d _ _ => [d]
  | .call d _ _ _ | .callSW d _ _ _ => [d]
  | .ifNz _ t e => written t ++ written e
  | .forLoop _ i b => i :: written b
  | .pair a b => written a ++ written b
  | _ => []

def lw : LoadWidth → Option Nat
  | .u8 => some 1 | .u64 => some 8 | _ => none

def sw : StoreWidth → Option Nat
  | .u8 => some 1 | .u64 => some 8 | _ => none

inductive After where
  | back
  | done
  deriving DecidableEq, Repr

structure LoopCtx where
  info : LoopInfo
  iter : Nat
  deriving DecidableEq, Repr

def srcAddr (ps : PS) (b i : Nat) : Option E :=
  match ps.val b, ps.val i with
  | some x, some y => some (.alu .add x y)
  | _, _ => none

mutual

/-- Validate `ss` then `after` on the path `ps`. -/
def walk (L : Layout) (codes : List Code) (H : Hints) (ret : Nat) :
    Nat → Option LoopCtx → List SWBreakStmt → After → PS → Bool
  | 0, _, _, _, _ => false
  | _+1, lc, [], after, ps =>
    match after, lc with
    | .back, some c =>
      match ps.val c.iter with
      | some e => syncTo L codes H (ps.set c.iter (.alu .add e (.lit 1))) c.info.head c.info.live
      | none => false
    | .done, _ => syncTo L codes H ps H.epi [ret]
    | .back, none => false
  | fuel+1, lc, s :: rest, after, ps =>
    match s with
    | .pair a b => walk L codes H ret fuel lc (a :: b :: rest) after ps
    | .nop => walk L codes H ret fuel lc rest after ps
    | .setConst d v => walk L codes H ret fuel lc rest after (ps.set d (.lit v))
    | .copy d x => match ps.val x with
      | some e => walk L codes H ret fuel lc rest after (ps.set d e)
      | none => false
    | .binOp op d x y => match ps.val x, ps.val y with
      | some ex, some ey => walk L codes H ret fuel lc rest after (ps.set d (srcOp op ex ey))
      | _, _ => false
    | .load .ram width d b i => match srcAddr ps b i, lw width with
      | some a, some n => match ps.load d a n with
        | some ps' => walk L codes H ret fuel lc rest after ps'
        | none => false
      | _, _ => false
    | .store .ram width b i v => match srcAddr ps b i, sw width, ps.val v with
      | some a, some n, some ev => walk L codes H ret fuel lc rest after (ps.store a n ev)
      | _, _, _ => false
    | .ifNz c t e =>
      if quiet H t && quiet H e then
        walk L codes H ret fuel lc rest after (ps.drop (written t ++ written e))
      else match ps.val c with
      | some ec =>
        match norm ec with
        | .lit v => walk L codes H ret fuel lc ((if v != 0 then t else e) :: rest) after ps
        | _ =>
        match probe L codes ps with
        | some (ps', _, cc, f) =>
          match decides cc f ec with
          | some b =>
            walk L codes H ret fuel lc (t :: rest) after (ps'.branch b true ec) &&
            walk L codes H ret fuel lc (e :: rest) after (ps'.branch (!b) false ec)
          | none => false
        | none => false
      | none => false
    | .breakIf c => match lc, ps.val c, probe L codes ps with
      | some ctx, some ec, some (ps', _, cc, f) =>
        match decides cc f ec with
        | some b =>
          syncTo L codes H (ps'.branch b true ec) ctx.info.exit ctx.info.exitLive &&
          walk L codes H ret fuel lc rest after (ps'.branch (!b) false ec)
        | none => false
      | _, _, _ => false
    | .forLoop cnt it body =>
      let ps1 := ps.set it (.lit 0)
      match probe L codes ps1 with
      | some (_, hpc, _, _) =>
        match H.loop hpc with
        | some li =>
          syncTo L codes H ps1 li.head li.live &&
          loop L codes H ret fuel li cnt it body &&
          walk L codes H ret fuel lc rest after (fresh L H li.exit li.exitLive)
        | none => false
      | none => false
    | _ => false

/-- Validate a loop from its head: the exit path and the body back to the head. -/
def loop (L : Layout) (codes : List Code) (H : Hints) (ret : Nat) :
    Nat → LoopInfo → Nat → Nat → SWBreakStmt → Bool
  | 0, _, _, _, _ => false
  | fuel+1, li, cnt, it, body =>
    let ps0 := fresh L H li.head li.live
    cnt != it && swBreakSlotNotWritten cnt body && swBreakSlotNotWritten it body &&
    match ps0.val it, ps0.val cnt, probe L codes ps0 with
    | some ei, some ec, some (ps', hpc, cc, f) =>
      let go := srcOp .ult ei ec
      hpc == li.head &&
      match decides cc f go with
      | some b =>
        syncTo L codes H (ps'.branch (!b) false go) li.exit li.exitLive &&
        walk L codes H ret fuel (some ⟨li, it⟩) [body] .back (ps'.branch b true go)
      | none => false
    | _, _, _ => false

end

/-! ### Prologue, epilogue and the whole image -/

def popOps (rs : List Gpr) : List Inst := rs.reverse.map fun r => .reg (.popReg r)

/-- After the return value: release the frame, pop in reverse, return. -/
def tailOK (L : Layout) (ops : List Inst) : Bool :=
  if L.locals = 0 then ops == popOps L.saved ++ [.reg .ret]
  else match ops with
    | .reg i :: .reg (.popReg .rbp) :: rest => rspImm .add L.locals i && rest == popOps L.saved ++ [.reg .ret]
    | _ => false

/-- The epilogue: the return slot into `rax`, then the tail. -/
def epiOK (L : Layout) (ret : SLoc) (ops : List Inst) : Bool :=
  match ret, ops with
  | .stack d, .load false .rax p :: rest =>
    p == ⟨.rbp, none, -(BitVec.ofNat 64 d)⟩ && tailOK L rest
  | .reg r, .reg (.movRR .rax q) :: rest => r == q && tailOK L rest
  | _, _ => false

def entryPS : PS :=
  let env := [(0, .reg .rdi), (1, .reg .rsi), (2, .reg .rdx), (3, .reg .rcx)]
  ⟨0, true, [], [], [], env, [], [], [], []⟩

def validate (L : Layout) (codes : List Code) (H : Hints) (src : SWBreakProg) (fuel : Nat) : Bool :=
  L.saved.all calleeSaved.contains &&
  (match codes.find? (fun b => b.pc == 0) with
   | some b => proOK L b.ops
   | none => false) &&
  (match codes.find? (fun b => b.pc == H.epi) with
   | some b => epiOK L (H.loc src.retSlot) b.ops
   | none => false) &&
  walk L codes H src.retSlot fuel none [src.body] .done entryPS

/-- Strictly bound validation: compiles `L.image` via `compileImageStrict` against
`loaderBytes` (rejecting undecodable bytes, displaced/duplicate offsets, bad jump
targets, extra trailing executable bytes, and loader-byte mismatches), then runs
`validate` on the strictly compiled program. -/
def validateBound (L : Layout) (loaderBytes : List UInt8) (H : Hints) (src : SWBreakProg) (fuel : Nat) : Bool :=
  match compileImageStrict loaderBytes L.image with
  | some codes => validate L codes H src fuel
  | none => false

end NobleNative.Refine
