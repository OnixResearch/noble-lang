import Lean.Data.Json
import X86_64ScalarSuperoptSem

/-!
Untrusted generator for the mechanical layer of a native superopt proof.

    lean --run verification/superopt/Generate.lean BIN PREFIX NAMESPACE LOCALS SPACE MAXLEN OUTDIR
    lean --run verification/superopt/Generate.lean BIN PREFIX NAMESPACE MAXLEN OUTDIR LOCATIONS

reads the raw image, decodes it with `X86_64ScalarSuperoptSem.decode`, and
writes `PREFIX`Bytes.lean (the fragment partition and `decoded_image`).
Fragments start at 0, every branch target, after every transfer and after
every heap store, and hold at most MAXLEN instructions. The first form also
writes `PREFIX`Steps.lean (per-fragment code, lookup, step equations and
state projections over `NobleNativeMachine`, whose frame has LOCALS bytes
and whose scratch has SPACE bytes) for proofs that run the image fragment by
fragment. The second form takes LOCATIONS, a lowering's location report, and
writes `PREFIX`Source.lean instead: the image's `NobleRegionMachine` layout
(the report's saved registers and frame size), the source program and the
hints the validator checks the image against (see `GenSource`). Every
emitted fact is re-checked by Lean, by `rfl` or kernel evaluation; a wrong
expression here fails the build rather than the proof.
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

/-! ## Source program and validator hints

A lowering's location report (`noble-store-world-locations/v2`, written by
`--out-locations`) carries the parsed source body, where each SSA slot is
stored and which slots are live at each loop head, at each loop exit and at
the epilogue. `PREFIX`Source.lean states the body as a
`NobleBoundedBreakSem.SWBreakStmt` term and the locations, loops and epilogue
as `NobleNativeRefine.Hints`. Both are data; `validate` decides whether the
image implements the source, so a wrong report fails the check rather than
the proof. -/
namespace GenSource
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
  head : Nat
  exit : Nat
  live : List Nat
  exitLive : List Nat

structure Report where
  raw : Json
  lowering : String
  textBytes : Nat
  retSlot : Nat
  epilogue : Nat
  saved : List String
  frameBytes : Nat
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
  unless schema == "noble-store-world-locations/v2" do throw s!"unexpected schema {schema}"
  let slots ← (← j.getObjValAs? (Array Json) "slots").mapM fun e => do
    let k ← e.getObjValAs? Nat "slot"
    return (k, ← parseLoc e)
  -- Slots are listed in order; reject anything else rather than reindexing.
  for (k, i) in slots.toList.map Prod.fst |>.zipIdx do
    unless k == i do throw s!"slot entry {i} names slot {k}"
  let loops ← (← j.getObjValAs? (Array Json) "loops").toList.mapM fun l => do
    return {
      head := ← l.getObjValAs? Nat "head_offset", exit := ← l.getObjValAs? Nat "exit_offset",
      live := ← l.getObjValAs? (List Nat) "live_slots",
      exitLive := ← l.getObjValAs? (List Nat) "exit_live_slots" : LoopRep }
  let saved ← j.getObjValAs? (List String) "saved_callee_regs"
  for r in saved do
    unless allGpr.any (gpr · == r) do throw s!"unknown saved register {r}"
  let frameBytes ← j.getObjValAs? Nat "frame_bytes"
  unless (← j.getObjValAs? Bool "frame_pointer") == (frameBytes != 0) do
    throw "the report's frame pointer disagrees with its frame size"
  return {
    raw := j, lowering := ← j.getObjValAs? String "lowering",
    textBytes := ← j.getObjValAs? Nat "text_bytes", retSlot := ← j.getObjValAs? Nat "ret_slot",
    epilogue := ← j.getObjValAs? Nat "epilogue_offset", saved, frameBytes,
    slots := slots.map Prod.snd, loops }

def binOpName : String → Except String String
  | "add" => pure "add" | "sub" => pure "sub" | "mul" => pure "mul"
  | "band" => pure "band" | "bor" => pure "bor" | "bxor" => pure "bxor"
  | "shl" => pure "shl" | "shr" => pure "shr" | "eq" => pure "eq" | "ne" => pure "ne"
  | "ult" => pure "ult" | "ule" => pure "ule" | "slt" => pure "slt" | "sle" => pure "sle"
  | o => throw s!"unknown operator {o}"

def regionName : String → Except String String
  | "ram" => pure "ram" | "mmio_volatile" => pure "mmioVolatile"
  | r => throw s!"unknown region class {r}"

def widthName : String → Except String String
  | "u8" => pure "u8" | "u16" => pure "u16" | "u32" => pure "u32" | "u64" => pure "u64"
  | w => throw s!"unknown width {w}"

def ind (n : Nat) : String := String.ofList (List.replicate (2*n) ' ')

/-- Definitions hoisted so far, innermost first, and the next loop and
branch numbers (preorder over the statement tree). -/
abbrev Hoist := StateT (Nat × Nat × Array String) (Except String)

def liftExcept {α : Type} (x : Except String α) : Hoist α := StateT.lift x

/-- Whether the statement contains a loop. -/
partial def hasLoop (j : Json) : Bool :=
  match j.getObj? with
  | .error _ => false
  | .ok obj =>
    match obj.toList.head? with
    | some ("ForLoop", _) => true
    | some ("IfNz", v) =>
      (match v.getObjVal? "then_body" with | .ok t => hasLoop t | .error _ => false) ||
      (match v.getObjVal? "else_body" with | .ok e => hasLoop e | .error _ => false)
    | some ("Pair", v) =>
      match v.getArr? with
      | .ok ab => ab.any hasLoop
      | .error _ => false
    | _ => false

def hoistDef (name doc : String) (body : String) : Hoist String := do
  modify fun (k, b, defs) => (k, b, defs.push s!"/-- {doc} -/\ndef {name} : SWBreakStmt :=\n{body}\n")
  return name

/-- The statement as a term, one leaf per line. Each loop body becomes the
definition `loopN` and each branch containing a loop `branchN`, so proofs
can name them. -/
partial def stmtTerm (d : Nat) (j : Json) : Hoist String := do
  if let .ok s := j.getStr? then
    if s == "Nop" then return s!"{ind d}.nop" else throw s!"unknown statement {s}"
  let obj ← liftExcept j.getObj?
  let some (k, v) := obj.toList.head? | throw "empty statement"
  let nat (f : String) : Hoist Nat := liftExcept (v.getObjValAs? Nat f)
  let str (f : String) : Hoist String := liftExcept (v.getObjValAs? String f)
  let sub (f : String) : Hoist Json := liftExcept (v.getObjVal? f)
  match k with
  | "SetConst" => return s!"{ind d}(.setConst {← nat "dst"} {lit 64 (← nat "imm")})"
  | "Copy" => return s!"{ind d}(.copy {← nat "dst"} {← nat "src"})"
  | "BinOp" =>
    return s!"{ind d}(.binOp .{← liftExcept (binOpName (← str "op"))} {← nat "dst"} {← nat "lhs"} {← nat "rhs"})"
  | "Load" | "LoadBE" =>
    let c := if k == "Load" then "load" else "loadBE"
    return s!"{ind d}(.{c} .{← liftExcept (regionName (← str "rc"))} .{← liftExcept (widthName (← str "width"))} {← nat "dst"} {← nat "base"} {← nat "idx"})"
  | "Store" | "StoreBE" =>
    let c := if k == "Store" then "store" else "storeBE"
    return s!"{ind d}(.{c} .{← liftExcept (regionName (← str "rc"))} .{← liftExcept (widthName (← str "width"))} {← nat "base"} {← nat "idx"} {← nat "val"})"
  | "IfNz" =>
    let branch (f : String) : Hoist String := do
      let bj ← sub f
      if hasLoop bj then
        let (k, b, defs) ← get
        set (k, b+1, defs)
        let body ← stmtTerm 1 bj
        let name ← hoistDef s!"branch{b}" s!"Source branch {b}." body
        return s!"{ind (d+1)}{name}"
      else stmtTerm (d+1) bj
    let t ← branch "then_body"
    let e ← branch "else_body"
    return s!"{ind d}(.ifNz {← nat "cond"}\n{t}\n{e})"
  | "ForLoop" =>
    let (n, b, defs) ← get
    set (n+1, b, defs)
    let b ← stmtTerm 1 (← sub "body")
    let name ← hoistDef s!"loop{n}" s!"Body of source loop {n}." b
    return s!"{ind d}(.forLoop {← nat "count_slot"} {← nat "iter_slot"} {name})"
  | "BreakIf" => return s!"{ind d}(.breakIf {← nat "cond_slot"})"
  | "Pair" =>
    let ab ← liftExcept v.getArr?
    let (some a, some b) := (ab[0]?, ab[1]?) | throw "pair needs two statements"
    return s!"{ind d}(.pair\n{← stmtTerm (d+1) a}\n{← stmtTerm (d+1) b})"
  | k => throw s!"unsupported statement {k}"

def slocTerm : Loc → String
  | .reg n => s!".reg .{n}"
  | .stack d => s!".stack {d}"
  | .const v => s!".const {lit 64 v}"
  | .folded => ".none"
  | .dead => ".dead"

def natList (l : List Nat) : String := "[" ++ ", ".intercalate (l.map toString) ++ "]"

def sourceModule (pfx ns : String) (r : Report) : Except String String := do
  let (body, (_, _, loopDefs)) ← (stmtTerm 2 (← r.raw.getObjVal? "body")).run (0, 0, #[])
  let numSlots ← r.raw.getObjValAs? Nat "num_slots"
  let locs := ",\n    ".intercalate (r.slots.toList.map slocTerm)
  let loops := ",\n    ".intercalate (r.loops.map fun l =>
    s!"⟨{hex l.head}, {hex l.exit}, {natList l.live}, {natList l.exitLive}⟩")
  let saved := "[" ++ ", ".intercalate (r.saved.map (s!".{·}")) ++ "]"
  return s!"import NobleNativeRefine
import {pfx}Bytes

/-! Generated by verification/superopt/Generate.lean from the {r.lowering} lowering's
location report: the image's layout (saved registers and frame size), the
parsed source body and the report's locations, loops and epilogue. The body,
layout and hints are data; `NobleNativeRefine.validate` checks the image
against them. -/
set_option autoImplicit false
set_option maxRecDepth 20000
namespace {ns}
open X86_64RegAllocSem NobleNative NobleNative.Refine
open NobleBoundedBreakSem (SWBreakStmt SWBreakProg)

def layout : Layout := ⟨image, {saved}, {r.frameBytes}⟩

{"\n".intercalate loopDefs.toList}
/-- The source body (frame size not recorded: the semantics does not use it). -/
def source : SWBreakProg := ⟨{numSlots}, 0, {r.retSlot},
{body}⟩

def hints : Hints := ⟨[
    {locs}],
  [{loops}],
  {hex r.epilogue}⟩

end {ns}
"

end GenSource

open Gen GenSource in
def main (args : List String) : IO UInt32 := do
  let (bin, pfx, ns, maxLen, outDir, route) ← match args with
    | [bin, pfx, ns, locals, space, maxLen, outDir] =>
      pure (bin, pfx, ns, maxLen, outDir, Sum.inl (locals, space))
    | [bin, pfx, ns, maxLen, outDir, report] =>
      pure (bin, pfx, ns, maxLen, outDir, Sum.inr report)
    | _ => do
      IO.eprintln "usage: Generate BIN PREFIX NAMESPACE LOCALS SPACE MAXLEN OUTDIR\n       Generate BIN PREFIX NAMESPACE MAXLEN OUTDIR LOCATIONS"
      return 2
  let bytes := (← IO.FS.readBinFile bin).toList
  match (do
      let ds ← sweep bytes 0 #[]
      let fs ← partition ds maxLen.toNat!
      pure (ds.size, fs)) with
  | .error e => IO.eprintln e; return 1
  | .ok (count, fs) =>
    IO.FS.writeFile s!"{outDir}/{pfx}Bytes.lean" (bytesModule ns bytes fs count)
    IO.println s!"{pfx}: {bytes.length} bytes, {count} instructions, {fs.size} fragments"
    match route with
    | .inl (locals, space) =>
      match stepsModule pfx ns locals space fs with
      | .error e => IO.eprintln e; return 1
      | .ok steps => IO.FS.writeFile s!"{outDir}/{pfx}Steps.lean" steps; return 0
    | .inr reportFile =>
      let src ← IO.FS.readFile reportFile
      match (do
          let r ← parseReport src
          unless r.textBytes == bytes.length do
            throw s!"the report describes {r.textBytes} text bytes, the image has {bytes.length}"
          pure (r, ← sourceModule pfx ns r)) with
      | .error e => IO.eprintln s!"{reportFile}: {e}"; return 1
      | .ok (r, text) =>
        IO.FS.writeFile s!"{outDir}/{pfx}Source.lean" text
        IO.println s!"{pfx}Source: {r.slots.size} slots"
        return 0
