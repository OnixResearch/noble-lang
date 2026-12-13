import Lean.Data.Json
import X86_64ScalarSuperoptSem
import NobleNativeSym

/-!
Untrusted generator for the mechanical layer of a native superopt proof.

    lean --run verification/superopt/Generate.lean BIN PREFIX NAMESPACE LOCALS SPACE MAXLEN OUTDIR [PLANS|-] [LOCATIONS]

reads the raw image, decodes it with `X86_64ScalarSuperoptSem.decode`, and
writes `PREFIX`Bytes.lean (the fragment partition and `decoded_image`) and
`PREFIX`Steps.lean (per-fragment code, lookup, step equations and state
projections over `NobleNativeMachine`). Fragments start at 0, every branch
target, after every transfer and after every heap store, and hold at most
MAXLEN instructions. With PLANS it also writes `PREFIX`Runs.lean: one summary
per planned symbolic run (see `GenRuns`). With LOCATIONS, a lowering's
value-location report, it writes `PREFIX`Skeleton.lean (see `GenSkel`). Every emitted fact is re-checked by
Lean, by `rfl` or kernel evaluation; a wrong expression here fails the build
rather than the proof.
-/
open X86_64ScalarSuperoptSem X86_64RegAllocSem

namespace Gen

def hexDigits (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
def hex (n : Nat) : String := "0x" ++ hexDigits n
def lit (bits n : Nat) : String := s!"{hex n}#{bits}"
def tag (n : Nat) : String :=
  let h := hexDigits n
  String.ofList (List.replicate (3 - min 3 h.length) '0') ++ h

def allGpr : List Gpr :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

def gpr : Gpr → String
  | .rax => "rax" | .rcx => "rcx" | .rdx => "rdx" | .rbx => "rbx"
  | .rsp => "rsp" | .rbp => "rbp" | .rsi => "rsi" | .rdi => "rdi"
  | .r8 => "r8" | .r9 => "r9" | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

def alu : AluOp → String
  | .add => "add" | .sub => "sub" | .band => "band" | .bor => "bor" | .bxor => "bxor"

def sho : ShiftOp → String
  | .shl => "shl" | .shr => "shr"

def ccs : CondCode → String
  | .eq => "eq" | .ne => "ne" | .ult => "ult" | .uge => "uge" | .ule => "ule"
  | .ugt => "ugt" | .slt => "slt" | .sge => "sge" | .sle => "sle" | .sgt => "sgt"

def x86 : X86Inst → Except String String
  | .pushReg r => pure s!"X86Inst.pushReg .{gpr r}"
  | .popReg r => pure s!"X86Inst.popReg .{gpr r}"
  | .movRR d q => pure s!"X86Inst.movRR .{gpr d} .{gpr q}"
  | .movImm64 d i => pure s!"X86Inst.movImm64 .{gpr d} {lit 64 i.toNat}"
  | .movImm32Z d i => pure s!"X86Inst.movImm32Z .{gpr d} {lit 32 i.toNat}"
  | .movImm32S d i => pure s!"X86Inst.movImm32S .{gpr d} {lit 32 i.toNat}"
  | .xorSelf32 d => pure s!"X86Inst.xorSelf32 .{gpr d}"
  | .aluRR o d q => pure s!"X86Inst.aluRR .{alu o} .{gpr d} .{gpr q}"
  | .aluRI8 o d i => pure s!"X86Inst.aluRI8 .{alu o} .{gpr d} {lit 8 i.toNat}"
  | .aluRI32 o d i => pure s!"X86Inst.aluRI32 .{alu o} .{gpr d} {lit 32 i.toNat}"
  | .imulRR d q => pure s!"X86Inst.imulRR .{gpr d} .{gpr q}"
  | .shiftCl o d => pure s!"X86Inst.shiftCl .{sho o} .{gpr d}"
  | .shiftImm8 o d n => pure s!"X86Inst.shiftImm8 .{sho o} .{gpr d} {n.toNat}"
  | .cmpRR p q => pure s!"X86Inst.cmpRR .{gpr p} .{gpr q}"
  | .cmpRI8 p i => pure s!"X86Inst.cmpRI8 .{gpr p} {lit 8 i.toNat}"
  | .cmpRI32 p i => pure s!"X86Inst.cmpRI32 .{gpr p} {lit 32 i.toNat}"
  | .testSelf r => pure s!"X86Inst.testSelf .{gpr r}"
  | .incReg r => pure s!"X86Inst.incReg .{gpr r}"
  | .setccAl c => pure s!"X86Inst.setccAl .{ccs c}"
  | .movzxAl d => pure s!"X86Inst.movzxAl .{gpr d}"
  | .jccRel32 c d => pure s!"X86Inst.jccRel32 .{ccs c} {lit 32 d.toNat}"
  | .jmpRel32 d => pure s!"X86Inst.jmpRel32 {lit 32 d.toNat}"
  | .ret => pure "X86Inst.ret"
  | _ => throw "regalloc-only instruction"

def addr (p : Address) : String :=
  let i := match p.index with
    | none => "none"
    | some r => s!"some .{gpr r}"
  s!"⟨.{gpr p.base}, {i}, {lit 64 p.disp.toNat}⟩"

def width : Width → String
  | .w16 => "w16" | .w32 => "w32"

def inst : Inst → Except String String
  | .reg i => do return s!"Inst.reg ({← x86 i})"
  | .loadZ wd r p => pure s!"Inst.loadZ .{width wd} .{gpr r} {addr p}"
  | .storeN wd p r => pure s!"Inst.storeN .{width wd} {addr p} .{gpr r}"
  | .mov32 r q => pure s!"Inst.mov32 .{gpr r} .{gpr q}"
  | .load b r p => pure s!"Inst.load {b} .{gpr r} {addr p}"
  | .store b p r => pure s!"Inst.store {b} {addr p} .{gpr r}"
  | .lea r p => pure s!"Inst.lea .{gpr r} {addr p}"
  | .cmpSlot d k => pure s!"Inst.cmpSlot {d} {lit 64 k.toNat}"
  | .imul r q k => pure s!"Inst.imul .{gpr r} .{gpr q} {lit 64 k.toNat}"

def isSlot (b : Bool) (p : Address) : Bool := p.base == .rbp && p.index.isNone && !b

def heapStore : Inst → Bool
  | .store b p _ => !isSlot b p
  | .storeN _ _ _ => true
  | _ => false

-- Never split a flag consumer from the compare that feeds it.
def readsFlags : Inst → Bool
  | .reg (.setccAl _) | .reg (.jccRel32 _ _) => true
  | _ => false

def transfer? : Inst → Option (Option CondCode × Option (BitVec 32))
  | .reg (.jccRel32 c d) => some (some c, some d)
  | .reg (.jmpRel32 d) => some (none, some d)
  | .reg .ret => some (none, none)
  | _ => none

structure Decoded where
  pc : Nat
  len : Nat
  i : Inst

instance : Inhabited Decoded := ⟨⟨0, 0, .reg .ret⟩⟩

partial def sweep (bytes : List UInt8) (pc : Nat) (acc : Array Decoded) : Except String (Array Decoded) := do
  match bytes with
  | [] => return acc
  | _ =>
    let some (i, n) := decode bytes | throw s!"undecodable at {hex pc}"
    sweep (bytes.drop n) (pc + n) (acc.push ⟨pc, n, i⟩)

/-! ## Symbolic projection of a straight-line prefix -/

def par (e : String) : String := if e.any (· == ' ') then s!"({e})" else e

structure Sym where
  regs : Array String
  chain : String
  written : List Gpr
  flags : String
  known : Option String
  slots : List (Nat × String)
  ok : String
  frame : Bool

def Sym.init : Sym :=
  ⟨(allGpr.map fun r => s!"s.r .{gpr r}").toArray, "s.r", [], "s.flags", none, [], "s.ok", false⟩

def Sym.rd (st : Sym) (r : Gpr) : String := st.regs[r.enc.toNat]!

def Sym.put (st : Sym) (r : Gpr) (v : String) : Sym :=
  { st with regs := st.regs.set! r.enc.toNat v, chain := s!"updateReg ({st.chain}) .{gpr r} {par v}",
            written := st.written ++ [r], frame := st.frame || r == .rsp || r == .rbp }

def Sym.arith (st : Sym) (r : Gpr) (v : String) : Sym :=
  { st.put r v with flags := "none", known := none }

def Sym.req (st : Sym) (b : String) : Sym := { st with ok := s!"({st.ok} && {par b})" }

def Sym.setFlags (st : Sym) (f : String) : Sym := { st with flags := s!"some {par f}", known := some f }

def Sym.getD (st : Sym) : String :=
  match st.known with
  | some f => f
  | none => if st.flags == "none" then "X86Flags.zero" else "(s.flags.getD X86Flags.zero)"

def Sym.flagsSome (st : Sym) : String :=
  match st.known with
  | some _ => "true"
  | none => if st.flags == "none" then "false" else "s.flags.isSome"

def Sym.slotVal (st : Sym) (d : Nat) : String :=
  match st.slots.lookup (48+d) with
  | some v => v
  | none => s!"s.slot {d}"

def Sym.slotSome (st : Sym) (d : Nat) : String :=
  match st.slots.lookup (48+d) with
  | some _ => "true"
  | none => s!"(s.stack {48+d}).isSome"

def Sym.eff (st : Sym) (p : Address) : String :=
  let base := match p.index with
    | none => st.rd p.base
    | some i => s!"{par (st.rd p.base)} + {par (st.rd i)}"
  if p.disp == 0 then base else s!"{par base} + {lit 64 p.disp.toNat}"

def frameOk (d : Nat) : String := s!"inFrame layout a s {d}"

def Sym.exec (st : Sym) : Inst → Except String Sym
  | .reg i => match i with
    | .movRR r q => pure (st.put r (st.rd q))
    | .movImm64 r k => pure (st.put r (lit 64 k.toNat))
    | .movImm32Z r k => pure (st.put r s!"({lit 32 k.toNat}).setWidth 64")
    | .movImm32S r k => pure (st.put r s!"({lit 32 k.toNat}).signExtend 64")
    | .xorSelf32 r => pure (st.arith r "0#64")
    | .aluRR o r q => pure (st.arith r s!"evalAluOp .{alu o} {par (st.rd r)} {par (st.rd q)}")
    | .aluRI8 o r k => pure (st.arith r s!"evalAluOp .{alu o} {par (st.rd r)} (({lit 8 k.toNat}).signExtend 64)")
    | .aluRI32 o r k => pure (st.arith r s!"evalAluOp .{alu o} {par (st.rd r)} (({lit 32 k.toNat}).signExtend 64)")
    | .imulRR r q => pure (st.arith r s!"{par (st.rd r)} * {par (st.rd q)}")
    | .shiftCl o r => pure (st.arith r s!"evalShiftOp .{sho o} {par (st.rd r)} {par (st.rd .rcx)}.toNat")
    | .shiftImm8 o r n => pure (st.arith r s!"evalShiftOp .{sho o} {par (st.rd r)} {n.toNat}")
    | .cmpRR p q => pure (st.setFlags s!"flagsOfSub {par (st.rd p)} {par (st.rd q)}")
    | .cmpRI8 p k => pure (st.setFlags s!"flagsOfSub {par (st.rd p)} (({lit 8 k.toNat}).signExtend 64)")
    | .cmpRI32 p k => pure (st.setFlags s!"flagsOfSub {par (st.rd p)} (({lit 32 k.toNat}).signExtend 64)")
    | .testSelf r => pure (st.setFlags s!"flagsOfTest {par (st.rd r)}")
    | .incReg r => pure (st.arith r s!"{par (st.rd r)} + 1#64")
    | .setccAl c =>
      let x := s!"({par (st.rd .rax)} &&& 0xffffffffffffff00#64) ||| BitVec.ofNat 64 (evalCond .{ccs c} {par st.getD}).toNat"
      pure ((st.req st.flagsSome).put .rax x)
    | .movzxAl r => pure (st.put r s!"{par (st.rd .rax)} &&& 255#64")
    | .pushReg _ | .popReg _ => pure { st with frame := true }
    | _ => throw "unexpected instruction in a straight-line prefix"
  | .lea r p => pure (st.put r (st.eff p))
  | .imul r q k => pure (st.arith r s!"{par (st.rd q)} * {lit 64 k.toNat}")
  | .cmpSlot d k =>
    let st := st.req s!"{frameOk d} && {st.slotSome d}"
    pure (st.setFlags s!"flagsOfSub {par (st.slotVal d)} {lit 64 k.toNat}")
  | .load b r p =>
    if isSlot b p then
      let d := (-p.disp).toNat
      let v := st.slotVal d
      pure ((st.req s!"{frameOk d} && {st.slotSome d}").put r v)
    else
      let e := s!"loadHeap a s {par (st.eff p)} {b}"
      pure ((st.req s!"({e}).isSome").put r s!"({e}).getD 0")
  | .store b p r =>
    if isSlot b p then
      let d := (-p.disp).toNat
      let st := st.req (frameOk d)
      pure { st with slots := (48+d, st.rd r) :: st.slots }
    else throw "heap store inside a prefix"
  | .loadZ wd r p =>
    let e := s!"loadAt a s {par (st.eff p)} {wd.bytes}"
    pure ((st.req s!"({e}).isSome").put r s!"({e}).getD 0")
  | .storeN _ _ _ => throw "heap store inside a prefix"
  | .mov32 r q => pure (st.put r s!"BitVec.setWidth 64 (BitVec.setWidth 32 {par (st.rd q)})")

/-! ## Emission -/

structure Frag where
  pc : Nat
  next : Nat
  insts : Array Decoded

def stackChain (slots : List (Nat × String)) : String :=
  slots.foldl (fun acc (k, v) => s!"if k == {k} then some {par v} else {acc}") "s.stack k"

def emitPrefix (out : Array String) (t : String) (f : Frag) (st : Sym) : Array String := Id.run do
  let mut o := out
  let s := s!"s{t}"
  o := o.push s!"theorem {s}_pc (a : Call) (s : Cpu) : ({s} a s).pc = {f.next} := rfl"
  o := o.push s!"theorem {s}_scratch (a : Call) (s : Cpu) : ({s} a s).scratch = s.scratch := rfl"
  o := o.push s!"theorem {s}_returned (a : Call) (s : Cpu) : ({s} a s).returned = s.returned := rfl"
  o := o.push s!"theorem {s}_flags (a : Call) (s : Cpu) : ({s} a s).flags = {st.flags} := rfl"
  o := o.push s!"theorem {s}_ok (a : Call) (s : Cpu) : ({s} a s).ok = {st.ok} := rfl"
  if st.written.isEmpty then
    o := o.push s!"theorem {s}_regs (a : Call) (s : Cpu) : ({s} a s).r = s.r := rfl"
  else
    o := o.push s!"theorem {s}_regs (a : Call) (s : Cpu) : ({s} a s).r = {st.chain} := rfl"
    let distinct := allGpr.filter (st.written.contains ·)
    for r in distinct do
      o := o.push s!"theorem {s}_{gpr r} (a : Call) (s : Cpu) : ({s} a s).r .{gpr r} = {st.rd r} := rfl"
    let hyps := String.intercalate " " (distinct.map fun r => s!"(h{gpr r} : r ≠ .{gpr r})")
    let rws := String.intercalate ", " (st.written.reverse.map fun r => s!"updateReg_ne _ _ h{gpr r}")
    o := o.push s!"theorem {s}_keep (a : Call) (s : Cpu) (r : Gpr) {hyps} :\n    ({s} a s).r r = s.r r := by\n  rw [{s}_regs, {rws}]"
  if st.slots.isEmpty then
    o := o.push s!"theorem {s}_stack (a : Call) (s : Cpu) : ({s} a s).stack = s.stack := rfl"
  else
    o := o.push s!"theorem {s}_stack (a : Call) (s : Cpu) :\n    ({s} a s).stack = fun k => {stackChain st.slots.reverse} := rfl"
    let keys := (st.slots.map (·.1)).eraseDups
    for k in keys do
      o := o.push s!"theorem {s}_slot{k} (a : Call) (s : Cpu) : ({s} a s).stack {k} = some {par (st.slots.lookup k).get!} := rfl"
    let hyps := String.intercalate " " (keys.map fun k => s!"(h{k} : k ≠ {k})")
    let rws := String.intercalate ", " (keys.map fun k => s!"beq_false_of_ne h{k}")
    o := o.push s!"theorem {s}_stack_keep (a : Call) (s : Cpu) (k : Nat) {hyps} :\n    ({s} a s).stack k = s.stack k := by\n  simp only [{s}_stack, {rws}, Bool.false_eq_true, ite_false]"
  return o

def emitFrag (out : Array String) (f : Frag) : Except String (Array String) := do
  let t := tag f.pc
  let mut o := out
  let ops ← f.insts.toList.mapM (inst ·.i)
  o := o.push s!"\n/-! ### {hex f.pc} -/\n"
  o := o.push s!"def c{t} : Code := ⟨{f.pc}, {f.next}, [\n    {String.intercalate ",\n    " ops}]⟩"
  o := o.push s!"theorem at{t} : atPC layout {f.pc} = some c{t} := by rfl"
  let last := f.insts.back!.i
  let (preI, tail) := match transfer? last with
    | some _ => (f.insts.pop, some last)
    | none => if heapStore last then (f.insts.pop, some last) else (f.insts, none)
  let preOps ← preI.toList.mapM (inst ·.i)
  o := o.push s!"def s{t} (a : Call) (s : Cpu) : Cpu :=\n  List.foldl (step layout a) \{s with pc := {f.next}} [\n    {String.intercalate ",\n    " preOps}]"
  let mut st := Sym.init
  for d in preI do
    st ← st.exec d.i
  let head := s!"theorem tick{t} (a : Call) (s : Cpu) :\n    tick layout a {f.pc} s ="
  let proof := s!"by\n  unfold tick; rw [at{t}]; rfl"
  match tail with
  | none =>
    o := o.push s!"{head} s{t} a s := {proof}"
  | some i =>
    match transfer? i with
    | some (some c, some d) =>
      let some target := applyRel32 f.next d | throw s!"bad branch at {hex f.pc}"
      o := o.push s!"def j{t} (a : Call) (s : Cpu) : Cpu := requireB (s{t} a s) {st.flagsSome}"
      o := o.push s!"theorem j{t}_eq (a : Call) (s : Cpu) :\n    j{t} a s = \{s{t} a s with ok := (s{t} a s).ok && {st.flagsSome}} := rfl"
      let cond := s!"evalCond .{ccs c} {par st.getD}"
      o := o.push s!"{head}\n      shrink layout (if {cond} then \{j{t} a s with pc := {target}} else j{t} a s) {f.pc} := {proof}"
      let taken := if target ≤ f.pc then s!"compact layout \{j{t} a s with pc := {target}}"
        else s!"\{j{t} a s with pc := {target}}"
      o := o.push s!"theorem tick{t}_taken (a : Call) (s : Cpu) (h : {cond} = true) :\n    tick layout a {f.pc} s = {taken} := by\n  rw [tick{t}, h]; rfl"
      o := o.push s!"theorem tick{t}_fall (a : Call) (s : Cpu) (h : {cond} = false) :\n    tick layout a {f.pc} s = j{t} a s := by\n  rw [tick{t}, h]; rfl"
    | some (none, some d) =>
      let some target := applyRel32 f.next d | throw s!"bad jump at {hex f.pc}"
      let rhs := if target ≤ f.pc then s!"compact layout \{s{t} a s with pc := {target}}"
        else s!"\{s{t} a s with pc := {target}}"
      o := o.push s!"{head} {rhs} := {proof}"
    | some (none, none) =>
      o := o.push s!"{head} step layout a (s{t} a s) (Inst.reg X86Inst.ret) := {proof}"
    | _ =>
      let si ← inst i
      o := o.push s!"{head}\n      shrink layout (step layout a (s{t} a s) ({si})) {f.pc} := {proof}"
  if !st.frame then
    o := emitPrefix o t f st
  return o

def partition (ds : Array Decoded) (maxLen : Nat) : Except String (Array Frag) := do
  let mut starts : List Nat := [0]
  for d in ds do
    match transfer? d.i with
    | some (_, some rel) =>
      let some t := applyRel32 (d.pc + d.len) rel | throw s!"bad target at {hex d.pc}"
      starts := t :: (d.pc + d.len) :: starts
    | some (_, none) => starts := (d.pc + d.len) :: starts
    | none => if heapStore d.i then starts := (d.pc + d.len) :: starts
  let mut frags : Array Frag := #[]
  let mut cur : Array Decoded := #[]
  for d in ds do
    if (starts.contains d.pc || (maxLen ≤ cur.size && !readsFlags d.i)) && !cur.isEmpty then
      frags := frags.push ⟨cur[0]!.pc, d.pc, cur⟩
      cur := #[]
    cur := cur.push d
  if !cur.isEmpty then
    let l := cur.back!
    frags := frags.push ⟨cur[0]!.pc, l.pc + l.len, cur⟩
  return frags

def bytesModule (ns : String) (bytes : List UInt8) (fs : Array Frag) (count : Nat) : String := Id.run do
  let mut o : Array String := #[]
  o := o.push "import X86_64ScalarSuperoptSem\n"
  o := o.push "/- Generated by verification/superopt/Generate.lean from the raw kernel image.\nFragments split at branch targets, transfers and heap stores. -/"
  o := o.push s!"namespace {ns}\nopen X86_64ScalarSuperoptSem\n"
  for f in fs do
    let bs := (bytes.drop f.pc).take (f.next - f.pc)
    let rows := (List.range ((bs.length + 15) / 16)).map fun k =>
      String.intercalate ", " ((bs.drop (16*k)).take 16 |>.map fun b => s!"0x{String.ofList (List.replicate (2 - (hexDigits b.toNat).length) '0') ++ hexDigits b.toNat}")
    o := o.push s!"def b{tag f.pc} : Fragment := ⟨{hex f.pc}, [\n    {String.intercalate ",\n    " rows}]⟩\n"
  o := o.push s!"def image : List Fragment := [\n  {String.intercalate ", " (fs.toList.map fun f => s!"b{tag f.pc}")}]\n"
  o := o.push "set_option maxRecDepth 16384 in"
  o := o.push "set_option maxHeartbeats 5000000 in"
  o := o.push s!"theorem decoded_image : checkLayout image = some ({bytes.length}, {count}) := by rfl\n"
  o := o.push s!"end {ns}\n"
  return String.intercalate "\n" o.toList

def stepsModule (pfx ns locals space : String) (fs : Array Frag) : Except String String := do
  let mut o : Array String := #[]
  o := o.push s!"import NobleNativeMachine\nimport {pfx}Bytes\n"
  o := o.push "/-! Generated by verification/superopt/Generate.lean. For each fragment: decoded\ncode, its lookup, the straight-line prefix `s…`, the step equation `tick…` and\nprojections of the prefix. Every statement is checked by Lean. -/"
  o := o.push s!"set_option autoImplicit false\nset_option maxHeartbeats 1000000\nset_option maxRecDepth 20000\nnamespace {ns}\nopen X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native\n"
  o := o.push s!"def layout : Layout := ⟨image, {locals}, fun m => {space}⟩"
  for f in fs do
    o ← emitFrag o f
  o := o.push s!"\nend {ns}\n"
  return String.intercalate "\n" o.toList

end Gen

/-! ## Run summaries

Each plan line `NAME PC COUNT DECISIONS` (decisions as `0`/`1` digits, `-`
for none) runs the symbolic executor of `NobleNativeSym` over COUNT
fragments from PC. Loads, stores and stack keys it needs are discovered by
rerunning until the run succeeds. The emitted module checks the run with
`decide +kernel` and states it over the start state through `run_sound`. -/
namespace GenRuns
open Gen NobleByteLev.Native NobleByteLev.Native.Sym

def eLean : E → String
  | .reg r => s!"(.reg .{gpr r})"
  | .slot k => s!"(.slot {k})"
  | .val i => s!"(.val {i})"
  | .lit v => s!"(.lit {lit 64 v.toNat})"
  | .alu o x y => s!"(.alu .{alu o} {eLean x} {eLean y})"
  | .mul x y => s!"(.mul {eLean x} {eLean y})"
  | .shift o x n => s!"(.shift .{sho o} {eLean x} {n})"
  | .shiftv o x y => s!"(.shiftv .{sho o} {eLean x} {eLean y})"
  | .setsub cc x y d => s!"(.setsub .{ccs cc} {eLean x} {eLean y} {eLean d})"
  | .settest cc x d => s!"(.settest .{ccs cc} {eLean x} {eLean d})"
  | .low8 x => s!"(.low8 {eLean x})"
  | .zext32 x => s!"(.zext32 {eLean x})"

/-- The word as an expression over the start state `s` and load values `v…`;
definitionally equal to `E.eval`. -/
def eNat : E → String
  | .reg r => s!"s.r .{gpr r}"
  | .slot k => if 48 ≤ k then s!"s.slot {k - 48}" else s!"(s.stack {k}).getD 0"
  | .val i => s!"v{i}"
  | .lit v => lit 64 v.toNat
  | .alu .add x y => s!"{par (eNat x)} + {par (eNat y)}"
  | .alu .sub x y => s!"{par (eNat x)} - {par (eNat y)}"
  | .alu .band x y => s!"{par (eNat x)} &&& {par (eNat y)}"
  | .alu .bor x y => s!"{par (eNat x)} ||| {par (eNat y)}"
  | .alu .bxor x y => s!"{par (eNat x)} ^^^ {par (eNat y)}"
  | .mul x y => s!"{par (eNat x)} * {par (eNat y)}"
  | .shift o x n => s!"evalShiftOp .{sho o} {par (eNat x)} {n}"
  | .shiftv o x y => s!"evalShiftOp .{sho o} {par (eNat x)} {par (eNat y)}.toNat"
  | .setsub cc x y d =>
    s!"({par (eNat d)} &&& 0xffffffffffffff00#64) ||| BitVec.ofNat 64 (evalCond .{ccs cc} (flagsOfSub {par (eNat x)} {par (eNat y)})).toNat"
  | .settest cc x d =>
    s!"({par (eNat d)} &&& 0xffffffffffffff00#64) ||| BitVec.ofNat 64 (evalCond .{ccs cc} (flagsOfTest {par (eNat x)})).toNat"
  | .low8 x => s!"{par (eNat x)} &&& 255#64"
  | .zext32 x => s!"BitVec.setWidth 64 (BitVec.setWidth 32 {par (eNat x)})"

def fLean : F → String
  | .sub x y => s!"(.sub {eLean x} {eLean y})"
  | .test x => s!"(.test {eLean x})"

def fNat : F → String
  | .sub x y => s!"flagsOfSub {par (eNat x)} {par (eNat y)}"
  | .test x => s!"flagsOfTest {par (eNat x)}"

def bool (b : Bool) : String := if b then "true" else "false"

def oblLean : Obl → String
  | .cond cc f b => s!"Obl.cond .{ccs cc} {fLean f} {bool b}"

def list (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

def stLean (S : St) : String :=
  let regs := ", ".intercalate (allGpr.map fun r => eLean (S.regs.get r))
  let flags := match S.flags with
    | some f => s!"some {fLean f}"
    | none => "none"
  let stack := list (S.stack.map fun (k, e) => s!"({k}, {eLean e})")
  let writes := list (S.writes.map fun (i, e, n) => s!"({i}, {eLean e}, {n})")
  s!"⟨{S.pc}, ⟨{regs}⟩, {flags},\n  {stack},\n  {writes},\n  {list (S.obls.map oblLean)}, {list (S.dec.map bool)}⟩"

structure Plan where
  name : String
  pc : Nat
  count : Nat
  dec : List Bool

def parseNum (t : String) : Option Nat :=
  if t.startsWith "0x" then
    (t.drop 2).foldl (fun acc c => acc.bind fun n =>
      if '0' ≤ c && c ≤ '9' then some (16*n + (c.toNat - '0'.toNat))
      else if 'a' ≤ c && c ≤ 'f' then some (16*n + (c.toNat - 'a'.toNat + 10))
      else none) (some 0)
  else t.toNat?

def parsePlans (txt : String) : Except String (List Plan) := do
  let mut out : List Plan := []
  for line in txt.splitOn "\n" do
    let ws := (line.splitOn " ").filter (· ≠ "")
    match ws with
    | [] => pure ()
    | w :: _ =>
      if w.startsWith "#" then continue
      let [name, pc, count, dec] := ws | throw s!"bad plan line: {line}"
      let some pc := parseNum pc | throw s!"bad pc: {line}"
      let some count := count.toNat? | throw s!"bad count: {line}"
      let dec := if dec == "-" then [] else dec.toList.map (· == '1')
      out := out ++ [⟨name, pc, count, dec⟩]
  return out

structure Found where
  plan : Plan
  known : List Nat
  loads : List (E × Nat)
  stores : List (E × Nat)
  final : St

partial def discover (L : Layout) (codes : List Code) (p : Plan) (known : List Nat)
    (loads stores : List (E × Nat)) : Except String Found :=
  match symRun L codes known loads stores p.count (start p.pc p.dec) with
  | .ok S =>
    if S.dec.isEmpty then .ok ⟨p, known, loads, stores, S⟩
    else .error s!"{p.name}: {S.dec.length} decisions unused"
  | .fail (.slot _ k) =>
    if known.contains k then .error s!"{p.name}: slot {k} again"
    else discover L codes p (known ++ [k]) loads stores
  | .fail (.load pc e b) =>
    if loads.contains (e, b) then .error s!"{p.name}: load at {hex pc} after a store"
    else discover L codes p known (loads ++ [(e, b)]) stores
  | .fail (.store _ e b) =>
    if stores.contains (e, b) then .error s!"{p.name}: store {eNat e} again"
    else discover L codes p known loads (stores ++ [(e, b)])
  | .fail (.code pc) => .error s!"{p.name}: no fragment at {hex pc}"
  | .fail (.inst pc) => .error s!"{p.name}: unsupported instruction in {hex pc}"
  | .fail (.frame pc) => .error s!"{p.name}: frame access in {hex pc}"
  | .fail (.flags pc) => .error s!"{p.name}: unknown flags in {hex pc}"
  | .fail (.decision pc) => .error s!"{p.name}: out of decisions in {hex pc}"
  | .fail (.target pc) => .error s!"{p.name}: bad branch target in {hex pc}"

def emitRun (f : Found) : Array String := Id.run do
  let n := f.plan.name
  let S := f.final
  let vs := (List.range f.loads.length).map fun i => s!"v{i}"
  let os := (List.range f.stores.length).map fun j => s!"o{j}"
  let ctx := s!"⟨s, {list vs}, {list os}⟩"
  let known := list (f.known.map toString)
  let dec := list (f.plan.dec.map bool)
  let mut o : Array String := #[]
  o := o.push s!"def loads_{n} : List (E × Nat) := {list (f.loads.map fun (e, k) => s!"({eLean e}, {k})")}\n"
  o := o.push s!"def stores_{n} : List (E × Nat) := {list (f.stores.map fun (e, k) => s!"({eLean e}, {k})")}\n"
  o := o.push s!"def final_{n} : St := {stLean S}\n"
  o := o.push s!"theorem sym_{n} : symRun layout (program layout) {known} loads_{n} stores_{n} {f.plan.count}\n    (start {f.plan.pc} {dec}) = .ok final_{n} := by\n  decide +kernel\n"
  -- statement
  let mut hyps : Array String := #[]
  if !f.stores.isEmpty then
    hyps := hyps.push "(hv : valid layout a = true) (hsize : s.scratch.size = layout.space a.m)"
  hyps := hyps.push "(hbp : s.r .rbp = a.sp - 48) (hsp : s.r .rsp = a.sp - w layout.frame)"
  hyps := hyps.push s!"(hok : s.ok = true) (hlive : s.returned = none) (hpc : s.pc = {hex f.plan.pc})"
  for k in f.known do
    hyps := hyps.push s!"(k{k} : (s.stack {k}).isSome = true)"
  for ((e, k), i) in f.loads.zipIdx do
    -- One- and eight-byte loads keep the legacy `loadHeap` form.
    let load := if k == 1 then s!"loadHeap a s ({eNat e}) true"
      else if k == 8 then s!"loadHeap a s ({eNat e}) false"
      else s!"loadAt a s ({eNat e}) {k}"
    hyps := hyps.push s!"(ld{i} : {load} = some v{i})"
  for ((e, k), j) in f.stores.zipIdx do
    hyps := hyps.push s!"(at{j} : {eNat e} = a.base + w o{j}) (fit{j} : o{j} + {k} ≤ layout.space a.m)"
  for (ob, i) in S.obls.zipIdx do
    match ob with
    | Obl.cond cc fl b => hyps := hyps.push s!"(ob{i} : evalCond .{ccs cc} ({fNat fl}) = {bool b})"
  let changed := allGpr.filter fun r => S.regs.get r != .reg r
  let tracked := S.stack.map (·.1)
  let mut concl : Array String := #[]
  concl := concl.push s!"Path layout a {f.plan.count} s t"
  concl := concl.push s!"t.pc = {hex S.pc}"
  concl := concl.push "t.ok = true"
  concl := concl.push "t.returned = none"
  for r in changed do
    concl := concl.push s!"t.r .{gpr r} = {eNat (S.regs.get r)}"
  concl := concl.push s!"(∀ r, r ∉ {list (changed.map fun r => s!"Gpr.{gpr r}")} → t.r r = s.r r)"
  if let some fl := S.flags then
    concl := concl.push s!"t.flags = some ({fNat fl})"
  for (k, e) in S.stack do
    concl := concl.push s!"t.stack {k} = some ({eNat e})"
  concl := concl.push s!"(∀ k, k % 8 = 0 → k ≤ layout.frame → k ∉ {list (tracked.map toString)} →\n        t.stack k = s.stack k)"
  let scratch := S.writes.foldl (fun acc (i, e, k) => s!"writeBytes o{i} ({eNat e}) {k} ({acc})") "s.scratch"
  concl := concl.push s!"t.scratch = {scratch}"
  let binders := (if vs.isEmpty then "" else s!" \{{" ".intercalate vs} : W}") ++
    (if os.isEmpty then "" else s!" \{{" ".intercalate os} : Nat}")
  o := o.push s!"/-- {f.plan.count} fragments from {hex f.plan.pc} to {hex S.pc}. -/"
  o := o.push s!"theorem run_{n} \{a : Call} \{s : Cpu}{binders}\n    {"\n    ".intercalate hyps.toList} :\n    ∃ t, {" ∧\n      ".intercalate concl.toList} := by"
  -- proof
  let loadCases := f.loads.zipIdx.map fun ((_, k), i) =>
    let conv := if k == 1 then s!"(loadAt_byte a s _).trans ld{i}"
      else if k == 8 then s!"(loadAt_qword a s _).trans ld{i}" else s!"ld{i}"
    s!"      | {i}, h => cases h; exact {conv}"
  let storeCases := f.stores.zipIdx.map fun ((_, k), j) =>
    s!"      | {j}, h => cases h; exact (congrArg (fun x => storeAt a t x v {k}) at{j}).trans (storeScratchN hv t (hsz.trans hsize) o{j} v {k} (by decide) fit{j})"
  let knownProof :=
    if f.known.isEmpty then "fun _ hk => by cases hk"
    else
      let pats := " | ".intercalate (f.known.map fun _ => "rfl")
      let facts := "".intercalate (f.known.map fun k => s!"\n        · exact k{k}")
      s!"by\n        intro k hk\n        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk\n        rcases hk with {pats}{facts}"
  o := o.push s!"  have env : Env layout a {ctx} {known} loads_{n} stores_{n} :=\n    \{ bp := hbp, sp := hsp\n      known := {knownProof}"
  o := o.push s!"      load := fun i e b h => by\n        match i, h with\n  {"\n  ".intercalate loadCases}{if loadCases.isEmpty then "" else "\n  "}      | _ + {f.loads.length}, h => cases h"
  o := o.push s!"      store := fun i e b h t v hsz => by\n        match i, h with\n  {"\n  ".intercalate storeCases}{if storeCases.isEmpty then "" else "\n  "}      | _ + {f.stores.length}, h => cases h }"
  let oblProof :=
    if S.obls.isEmpty then s!"(by intro o ho; simp only [final_{n}, List.not_mem_nil] at ho)"
    else
      let pats := " | ".intercalate (S.obls.map fun _ => "rfl")
      let facts := "".intercalate ((List.range S.obls.length).map fun i => s!"\n      · exact ob{i}")
      s!"(by\n      intro o ho\n      simp only [final_{n}, List.mem_cons, List.not_mem_nil, or_false] at ho\n      rcases ho with {pats}{facts})"
  o := o.push s!"  obtain ⟨t, hp, rel⟩ := run_sound (c := {ctx}) (codes := program layout)\n    (n := {f.plan.count}) (dec := {dec}) env rfl hok hlive\n    (by rw [hpc]; exact sym_{n})\n    {oblProof}"
  let mut parts : Array String := #["hp", "rel.pc", "rel.ok", "rel.live"]
  for _ in changed do
    parts := parts.push "rel.regs _"
  parts := parts.push "fun r hr => ?_"
  if let some fl := S.flags then
    parts := parts.push s!"rel.flags {fLean fl} rfl"
  for (k, e) in S.stack do
    parts := parts.push s!"rel.slots {k} {eLean e} rfl"
  parts := parts.push "fun k ha hb hk => rel.keep k ha hb (lookup_none hk)"
  parts := parts.push "rel.scratch"
  o := o.push s!"  refine ⟨t, {", ".intercalate parts.toList}⟩"
  o := o.push "  cases r <;> first | exact absurd (by decide) hr | exact rel.regs _\n"
  return o

def runsModule (pfx ns : String) (fs : List Found) : String := Id.run do
  let mut o : Array String := #[]
  o := o.push s!"import NobleNativeSym\nimport {pfx}Steps\n"
  o := o.push "/-! Generated by verification/superopt/Generate.lean: symbolic run summaries.\nEach `sym_…` is checked by kernel evaluation of the executor; each `run_…`\nrestates it over the start state through `run_sound`. -/"
  o := o.push s!"set_option autoImplicit false\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 20000\nnamespace {ns}\nopen X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev.Native.Sym\n"
  for f in fs do
    o := o ++ emitRun f
  o := o.push s!"end {ns}\n"
  return "\n".intercalate o.toList

end GenRuns

/-! ## Invariant skeletons

A lowering's value-location report (`noble-store-world-locations/v1`, written
by `--out-locations`) names where each SSA slot is stored and which slots are
live at each loop head, at each loop exit and at the epilogue. `PREFIX`Skeleton.lean
restates that as definitions over `NobleNativeMachine`: the prologue's frame
(`Saved`), stack words (`Has`), and one location structure per program point,
whose values are parameters. Proofs supply the values and establish the
fields; a wrong report yields unprovable structures, not a wrong theorem. -/
namespace GenSkel
open Gen
open Lean (Json)

/-- A slot's storage: a register, `rbp - off`, or none. -/
inductive Loc where
  | reg (name : String)
  | stack (off : Nat)
  | const (value : Nat)
  | folded
  | dead
  deriving BEq

structure LoopRep where
  ordinal : Nat
  head : Nat
  exit : Nat
  iter : Nat
  count : Nat
  live : List Nat
  exitLive : List Nat

structure Report where
  lowering : String
  textBytes : Nat
  saved : List String
  framePointer : Bool
  frameBytes : Nat
  retSlot : Nat
  epilogue : Nat
  slots : Array Loc
  loops : List LoopRep

def parseLoc (e : Json) : Except String Loc := do
  match ← e.getObjValAs? String "kind" with
  | "reg" => return .reg (← e.getObjValAs? String "reg")
  | "stack" => return .stack (← e.getObjValAs? Nat "rbp_offset")
  | "const" => return .const (← e.getObjValAs? Nat "value")
  | "folded" => return .folded
  | "dead" => return .dead
  | k => throw s!"unknown slot location kind {k}"

def parseReport (src : String) : Except String Report := do
  let j ← Json.parse src
  let schema ← j.getObjValAs? String "schema"
  unless schema == "noble-store-world-locations/v1" do throw s!"unexpected schema {schema}"
  let slots ← (← j.getObjValAs? (Array Json) "slots").mapM fun e => do
    let k ← e.getObjValAs? Nat "slot"
    return (k, ← parseLoc e)
  -- Slots are listed in order; reject anything else rather than reindexing.
  for (k, i) in slots.toList.map Prod.fst |>.zipIdx do
    unless k == i do throw s!"slot entry {i} names slot {k}"
  let loops ← (← j.getObjValAs? (Array Json) "loops").toList.mapM fun l => do
    return {
      ordinal := ← l.getObjValAs? Nat "ordinal", head := ← l.getObjValAs? Nat "head_offset",
      exit := ← l.getObjValAs? Nat "exit_offset", iter := ← l.getObjValAs? Nat "iter_slot",
      count := ← l.getObjValAs? Nat "count_slot", live := ← l.getObjValAs? (List Nat) "live_slots",
      exitLive := ← l.getObjValAs? (List Nat) "exit_live_slots" : LoopRep }
  return {
    lowering := ← j.getObjValAs? String "lowering", textBytes := ← j.getObjValAs? Nat "text_bytes",
    saved := ← j.getObjValAs? (List String) "saved_callee_regs",
    framePointer := ← j.getObjValAs? Bool "frame_pointer",
    frameBytes := ← j.getObjValAs? Nat "frame_bytes", retSlot := ← j.getObjValAs? Nat "ret_slot",
    epilogue := ← j.getObjValAs? Nat "epilogue_offset", slots := slots.map Prod.snd, loops }

def gprNames : List String :=
  ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
   "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]

/-- The stored slots among `ks`, checked: live slots have storage or a
constant, and no two share a register or stack word. -/
def stored (r : Report) (what : String) (ks : List Nat) : Except String (List (Nat × Loc)) := do
  let mut out : List (Nat × Loc) := []
  for k in ks do
    match r.slots[k]? with
    | none => throw s!"{what}: slot {k} has no location"
    | some .dead => throw s!"{what}: slot {k} is live but reported dead"
    | some (.const _) | some .folded => pure ()
    | some l =>
      if let some (k', _) := out.find? (·.2 == l) then
        throw s!"{what}: slots {k'} and {k} share one location"
      if let .reg n := l then
        unless gprNames.contains n && n != "rsp" && n != "rbp" do
          throw s!"{what}: slot {k} in register {n}"
      out := out ++ [(k, l)]
  return out

def locName : Loc → String
  | .reg n => n
  | .stack d => s!"rbp-{d}"
  | .const v => s!"constant {v}"
  | .folded => "folded"
  | .dead => "dead"

/-- `v` is in `l` (registers and stack words; `stored` keeps no others). -/
def holds : Loc → String → String
  | .reg n, v => s!"s.r .{n} = {v}"
  | .stack d, v => s!"Has s {d} {v}"
  | .const c, v => s!"{v} = {lit 64 c}"
  | .folded, _ | .dead, _ => "True"

/-- A value record and a location structure for one program point. -/
def point (name doc : String) (pc : Nat) (slots : List (Nat × Loc)) : String :=
  let vals := slots.map fun (k, l) => s!"  /-- Slot {k}, in {locName l}. -/\n  s{k} : W\n"
  let fields := slots.map fun (k, l) => s!"  s{k} : {holds l s!"v.s{k}"}\n"
  s!"/-- Values of the slots live at {doc}. -/\nstructure {name}.Vals where\n{String.join vals}\n" ++
  s!"/-- The slots live at {doc}, at their locations. -/\n" ++
  s!"structure {name} (a : Call) (s : Cpu) (v : {name}.Vals) : Prop extends Saved a s where\n" ++
  s!"  pc : s.pc = {hex pc}\n{String.join fields}\n"

def skeletonModule (pfx ns locals space : String) (r : Report) : Except String String := do
  let locals := locals.toNat!
  unless r.saved == ["rbx", "r12", "r13", "r14", "r15"] && r.framePointer && r.frameBytes == locals do
    throw s!"skeleton: the native machine models pushes of rbx, r12-r15 and rbp with {locals} local bytes; the report has {r.saved}, frame pointer {r.framePointer}, {r.frameBytes} bytes"
  let frame := 48 + locals
  let mut o := s!"import NobleNativeMachine\nimport {pfx}Steps\n\n"
  o := o ++ s!"/-! Generated by verification/superopt/Generate.lean from the {r.lowering} lowering's
value-location report (`noble-store-world-locations/v1`) for this image: the
prologue's frame, and the slots live at each loop head, at each loop exit and at
the epilogue, at their reported locations. The report is untrusted; these are
definitions, and proofs over the image establish them. -/
set_option autoImplicit false
namespace {ns}
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native

@[simp] theorem layout_locals : layout.locals = {locals} := rfl
@[simp] theorem layout_frame : layout.frame = {frame} := rfl
@[simp] theorem layout_space (m : Nat) : layout.space m = {space} := rfl

/-- The stack qword at `rbp - d`. -/
def Has (s : Cpu) (d : Nat) (v : W) : Prop := s.stack (48+d) = some v

theorem Has.val \{s : Cpu} \{d : Nat} \{v : W} (h : Has s d v) : s.slot d = v := by
  unfold Cpu.slot
  simp [show s.stack (48+d) = some v from h]

theorem Has.isSome \{s : Cpu} \{d : Nat} \{v : W} (h : Has s d v) :
    (s.stack (48+d)).isSome = true := by
  simp [show s.stack (48+d) = some v from h]

/-- A stack qword not written by a run. -/
theorem Has.run \{s t : Cpu} \{d : Nat} \{v : W} \{K : List Nat} (h : Has s d v)
    (keep : ∀ k, k % 8 = 0 → k ≤ layout.frame → k ∉ K → t.stack k = s.stack k)
    (al : d % 8 = 0 := by decide) (hi : d ≤ {locals} := by decide) (hK : 48 + d ∉ K := by decide) :
    Has t d v :=
  (keep (48+d) (by omega) (by simp only [layout_frame]; omega) hK).trans h

/-- The prologue's frame, kept until the epilogue: `rsp`, `rbp`, the pushed
registers and the scratch size. -/
structure Saved (a : Call) (s : Cpu) : Prop where
  ok : s.ok = true
  live : s.returned = none
  sp : s.r .rsp = a.sp - w layout.frame
  bp : s.r .rbp = a.sp - 48
  bx : s.stack 8 = some (a.regs .rbx)
  r12 : s.stack 16 = some (a.regs .r12)
  r13 : s.stack 24 = some (a.regs .r13)
  r14 : s.stack 32 = some (a.regs .r14)
  r15 : s.stack 40 = some (a.regs .r15)
  rbp : s.stack 48 = some (a.regs .rbp)
  size : s.scratch.size = layout.space a.m

/-- A step that keeps `rsp`, `rbp`, the pushed words and the scratch size
keeps the frame. -/
theorem Saved.carry \{a : Call} \{s t : Cpu} (h : Saved a s) (ok : t.ok = true)
    (live : t.returned = none) (sp : t.r .rsp = s.r .rsp) (bp : t.r .rbp = s.r .rbp)
    (stk : ∀ k, k % 8 = 0 → k ≤ 48 → t.stack k = s.stack k)
    (sz : t.scratch.size = s.scratch.size) : Saved a t where
  ok := ok
  live := live
  sp := sp.trans h.sp
  bp := bp.trans h.bp
  bx := (stk 8 rfl (by decide)).trans h.bx
  r12 := (stk 16 rfl (by decide)).trans h.r12
  r13 := (stk 24 rfl (by decide)).trans h.r13
  r14 := (stk 32 rfl (by decide)).trans h.r14
  r15 := (stk 40 rfl (by decide)).trans h.r15
  rbp := (stk 48 rfl (by decide)).trans h.rbp
  size := sz.trans h.size

"
  for l in r.loops do
    let head ← stored r s!"loop {l.ordinal} head" l.live
    let exit ← stored r s!"loop {l.ordinal} exit" l.exitLive
    let iter := (r.slots[l.iter]?).map locName |>.getD "?"
    let count := (r.slots[l.count]?).map locName |>.getD "?"
    o := o ++ s!"/-! ### Loop {l.ordinal}: slot {l.iter} ({iter}) counts up to slot {l.count} ({count}) -/\n\n"
    o := o ++ point s!"Loop{l.ordinal}.Head" s!"loop {l.ordinal}'s head" l.head head
    o := o ++ point s!"Loop{l.ordinal}.Exit" s!"loop {l.ordinal}'s exit" l.exit exit
  let ret ← match r.slots[r.retSlot]? with
    | some (.const v) => pure s!"  ret : v = {lit 64 v}\n"
    | some .folded | some .dead | none => throw s!"return slot {r.retSlot} has no value"
    | some l => pure s!"  ret : {holds l "v"}\n"
  o := o ++ s!"/-- The epilogue: the return slot {r.retSlot} ({(r.slots[r.retSlot]?).map locName |>.getD "?"}) holds `v`. -/\n"
  o := o ++ s!"structure Ret (a : Call) (s : Cpu) (v : W) : Prop extends Saved a s where\n"
  o := o ++ s!"  pc : s.pc = {hex r.epilogue}\n{ret}\nend {ns}\n"
  return o

end GenSkel

open Gen GenRuns GenSkel in
def main (args : List String) : IO UInt32 := do
  let (bin, pfx, ns, locals, space, maxLen, outDir, plans, report) ← match args with
    | [bin, pfx, ns, locals, space, maxLen, outDir] =>
      pure (bin, pfx, ns, locals, space, maxLen, outDir, none, none)
    | [bin, pfx, ns, locals, space, maxLen, outDir, plans] =>
      pure (bin, pfx, ns, locals, space, maxLen, outDir, some plans, none)
    | [bin, pfx, ns, locals, space, maxLen, outDir, plans, report] =>
      pure (bin, pfx, ns, locals, space, maxLen, outDir, if plans == "-" then none else some plans,
        some report)
    | _ => do
      IO.eprintln "usage: Generate BIN PREFIX NAMESPACE LOCALS SPACE MAXLEN OUTDIR [PLANS|-] [LOCATIONS]"
      return 2
  let bytes := (← IO.FS.readBinFile bin).toList
  match (do
      let ds ← sweep bytes 0 #[]
      let fs ← partition ds maxLen.toNat!
      let steps ← stepsModule pfx ns locals space fs
      pure (ds.size, fs, steps)) with
  | .error e => IO.eprintln e; return 1
  | .ok (count, fs, steps) =>
    IO.FS.writeFile s!"{outDir}/{pfx}Bytes.lean" (bytesModule ns bytes fs count)
    IO.FS.writeFile s!"{outDir}/{pfx}Steps.lean" steps
    IO.println s!"{pfx}: {bytes.length} bytes, {count} instructions, {fs.size} fragments"
    if let some reportFile := report then
      let src ← IO.FS.readFile reportFile
      match (do
          let r ← parseReport src
          unless r.textBytes == bytes.length do
            throw s!"the report describes {r.textBytes} text bytes, the image has {bytes.length}"
          pure (r, ← skeletonModule pfx ns locals space r)) with
      | .error e => IO.eprintln s!"{reportFile}: {e}"; return 1
      | .ok (r, text) =>
        IO.FS.writeFile s!"{outDir}/{pfx}Skeleton.lean" text
        IO.println s!"{pfx}Skeleton: {r.loops.length} loops"
    let some planFile := plans | return 0
    let image : List X86_64ScalarSuperoptSem.Fragment :=
      fs.toList.map fun f => ⟨f.pc, (bytes.drop f.pc).take (f.next - f.pc)⟩
    let L : NobleByteLev.Native.Layout := ⟨image, locals.toNat!, fun _ => 0⟩
    let codes := NobleByteLev.Native.program L
    match parsePlans (← IO.FS.readFile planFile) with
    | .error e => IO.eprintln e; return 1
    | .ok ps =>
      let mut found : List Found := []
      for p in ps do
        match discover L codes p [] [] [] with
        | .error e => IO.eprintln e; return 1
        | .ok f => found := found ++ [f]
      IO.FS.writeFile s!"{outDir}/{pfx}Runs.lean" (runsModule pfx ns found)
      IO.println s!"{pfx}Runs: {found.length} runs"
      return 0
