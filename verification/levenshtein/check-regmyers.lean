import NobleRegMyersComplete

-- Executable boundary probes, not additional proof roots.
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev NobleByteLev.Native
  NobleByteLev.Myers NobleByteLev.Myers.Reg

private def stripe (n k : Nat) : Bytes :=
  (List.range n).map fun i => ((i+k)*137).toUInt8

/-- Context at 0x2000, input at 0x9000, entry rsp 0x8008: disjoint for m ≤ 300. -/
private def exampleCall (x y : Bytes) : Call :=
  let regs : RegFile := fun r => match r with
    | .rdi => 0x2000 | .rsi => 0x9000 | .rsp => 0x8008
    | .rdx => BitVec.ofNat 64 x.length | .rcx => BitVec.ofNat 64 y.length
    | _ => BitVec.ofNat 64 (0xa50 + r.enc.toNat)
  ⟨regs, fun _ => 165, (255 :: (x ++ [0] ++ y)).toArray, 1, x.length+2, x.length, y.length⟩

/-- Probe fuel: the fragment bound the region-by-region proof established for
this image before translation validation replaced it. `valid_run` states only
that some fuel suffices. -/
private def fuel (a : Call) : Nat :=
  (3 * a.n + 8) + 4 + (4 * (a.m + a.n) + 320 * words a + 16) + (4 * a.m + 6 * a.n + 16) +
    (4 * a.m + 5 * words a + 16) + (14 * a.n + 8) + ((10 * words a + 10) * a.n + 8) + 2

/-- The returned distance, if the run returns with the frame restored. -/
private def result (L : Layout) (a : Call) : Option Nat := do
  let t ← runMachine L a (fuel a) (entry L a)
  if restored a t then some (t.r .rax).toNat else none

private def compare (a : Call) : IO Unit := do
  unless valid layout a do throw (IO.userError s!"invalid {a.m}×{a.n}")
  unless result layout a == some (scalar a.x a.y) do
    throw (IO.userError s!"distance mismatch {a.m}×{a.n}")

private def mustFail (accepted : Bool) (label : String) : IO Unit := do
  if accepted then throw (IO.userError ("accepted " ++ label))

/-- 0x696 reads the add carry of the word below from [rbp-0x20]; reading the
shift-in bit at [rbp-0x28] still decodes and reads an initialized slot. -/
private def carryMutant : IO Layout := do
  let base : Layout := layout
  let some f := base.image.find? (·.pc == 0x68c) | throw (IO.userError "no fragment 0x68c")
  unless f.bytes[13]? == some 0xe0 do throw (IO.userError "unexpected carry displacement")
  let g := {f with bytes := f.bytes.set 13 0xd8}
  pure {base with image := base.image.map fun h => if h.pc == 0x68c then g else h}

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected output path")
  let sizes := [0,1,2,3,4,7,8,9,16,17,24,25,30,31,47,48,63,64,65,127,128,129,192,193,256,257]
  for m in sizes do
    let x := stripe m 0
    compare (exampleCall x (stripe (m+1) 1))
    let a := exampleCall x (stripe m 2)
    compare {a with yo := a.xo}
  let a := exampleCall [1] [2]
  mustFail (valid layout {a with xo := a.input.size}) "input overrun"
  mustFail (valid layout {a with regs := updateReg a.regs .rdi a.io}) "overlap"
  mustFail (valid layout (exampleCall [1,2] [2])) "unordered pair"
  let s := entry layout a
  mustFail (step layout a s (.load false .rax ⟨.rdi, none, 16⟩)).ok "uninitialized scratch"
  -- m = 1: scratch is [ctx+16, ctx+16+2088).
  mustFail (step layout a s (.store false ⟨.rdi, none, 2097⟩ .rax)).ok "one-byte overrun"
  mustFail (step layout a s (.store true ⟨.rdi, none, 15⟩ .rax)).ok "offset overwrite"
  let empty := exampleCall [] [255]
  mustFail (runMachine layout empty 4 (entry layout empty)).isSome "truncated return"
  let mutant ← carryMutant
  let probes := [129, 192, 193, 256, 257].map fun m => exampleCall (stripe m 0) (stripe (m+1) 1)
  mustFail (probes.all fun p => result mutant p == some (scalar p.x p.y)) "carry mutant"
  unless (step layout a s (.store false ⟨.rdi, none, 2096⟩ .rax)).ok do
    throw (IO.userError "rejected last qword")
  unless (runMachine layout empty 5 (entry layout empty)).isSome do
    throw (IO.userError "rejected exact fuel")
  IO.FS.writeBinFile path ⟨(layout.image.flatMap Fragment.bytes).toArray⟩
  IO.println s!"RegMyers interpreter: {sizes.length*2} plain runs, 8 refusals"
