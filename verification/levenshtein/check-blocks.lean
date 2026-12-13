import NobleBlocksComplete

-- Executable boundary probes, not additional proof roots.
open X86_64ScalarSuperoptSem NobleByteLev NobleByteLev.Blocks.Native

private def stripe (n k : Nat) : Bytes :=
  (List.range n).map fun i => ((i+k)*137).toUInt8

private def compare (a : Call) : IO Unit := do
  let fuel := fragmentBound a
  let some t := check a fuel | throw (IO.userError s!"rejected {a.m}×{a.n}")
  let some u := runMachine a fuel (entry a) | throw (IO.userError s!"no return {a.m}×{a.n}")
  unless restored a u && u.r .rax == t.r .rax && (u.r .rax).toNat == scalar a.x a.y do
    throw (IO.userError s!"distance mismatch {a.m}×{a.n}")

private def mustFail (accepted : Bool) (label : String) : IO Unit := do
  if accepted then throw (IO.userError ("accepted " ++ label))

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected output path")
  let sizes := [0,1,2,3,4,7,8,9,16,17,24,25,30,31,63,64,65,127,128,129,192,193,256,257]
  for m in sizes do
    let x := stripe m 0
    compare (exampleCall x (stripe (m+1) 1))
    let a := exampleCall x (stripe m 2)
    compare {a with yo := a.xo}
  let a := exampleCall [1] [2]
  mustFail (check {a with xo := a.input.size} 16).isSome "input overrun"
  mustFail (check {a with regs := X86_64RegAllocSem.updateReg a.regs .rdi a.io} 16).isSome "overlap"
  mustFail (check (exampleCall [1,2] [2]) 16).isSome "unordered pair"
  let s := entry a
  mustFail (step a s (.load false .rax ⟨.rdi, none, 16⟩)).ok "uninitialized scratch"
  mustFail (step a s (.store false ⟨.rdi, none, 25⟩ .rax)).ok "one-byte overrun"
  mustFail (step a s (.store true ⟨.rdi, none, 15⟩ .rax)).ok "offset overwrite"
  let empty := exampleCall [] [255]
  mustFail (runMachine empty (fragmentBound empty - 1) (entry empty)).isSome "truncated return"
  unless (step a s (.store false ⟨.rdi, none, 24⟩ .rax)).ok do
    throw (IO.userError "rejected last qword")
  IO.FS.writeBinFile path ⟨(image.flatMap Fragment.bytes).toArray⟩
  IO.println s!"Blocks interpreter: {sizes.length*2} checked and plain runs, 7 refusals"
