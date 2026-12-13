import NobleLitFindBytes
import NobleSupMyersBytes

-- Writes an image the translation-validation proofs decode, for regeneration and binding.
def main (args : List String) : IO Unit := do
  let [kernel, path] := args | throw (IO.userError "expected KERNEL PATH")
  let image ← match kernel with
    | "litfind" => pure NobleSearch.LiteralFind.image
    | "supmyers" => pure NobleByteLev.Myers.Sup.image
    | _ => throw (IO.userError s!"unknown kernel {kernel}")
  IO.FS.writeBinFile path ⟨(image.flatMap X86_64ScalarSuperoptSem.Fragment.bytes).toArray⟩
