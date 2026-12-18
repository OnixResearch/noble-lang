-- Copyright 2026 OnixResearch / Noble contributors
-- SPDX-License-Identifier: Apache-2.0

/-!
# Pure Lean 4.35.0 Topological Builder & Runner (`OracleBuild`)

Compiles `tools/x86-oracle-ci/{X86,Oracle}/**/*.lean` into an EXTERNAL `--out <dir>`
directory using Noble's single pinned Lean 4.35.0 toolchain (ZERO `.sh`/`.py` scripts,
ZERO hardcoded Nix store paths, ZERO `.olean` files written inside the repo).

Usage:
  lean --run tools/x86-oracle-ci/OracleBuild.lean --out <external-olean-dir> [--lean <lean-bin>] [--jobs <N>] [--run-audit]
-/

namespace OracleBuild

private def parseFlag (args : List String) (flag : String) : Option String :=
  match args with
  | [] => none
  | k :: v :: rest => if k == flag then some v else parseFlag (v :: rest) flag
  | [_] => none

private partial def collectLeanFiles (dir : System.FilePath) : IO (List System.FilePath) := do
  if !(← dir.pathExists) then
    return []
  let entries ← dir.readDir
  let mut out : Array System.FilePath := #[]
  for ent in entries do
    let p := ent.path
    if ← p.isDir then
      let sub ← collectLeanFiles p
      for sp in sub do
        out := out.push sp
    else if p.extension == some "lean" then
      out := out.push p
  return (out.qsort (fun a b => a.toString < b.toString)).toList

private def pathToModule (root file : System.FilePath) : Except String String :=
  let rootStr :=
    let s := root.toString
    if s.endsWith "/" then s else s ++ "/"
  let fileStr := file.toString
  if !fileStr.startsWith rootStr || !fileStr.endsWith ".lean" then
    .error s!"file `{fileStr}` is not under `{rootStr}`"
  else
    let rel := (fileStr.drop rootStr.length).dropEnd 5 |>.toString
    .ok (String.intercalate "." (rel.splitOn "/"))

private def moduleToOlean (outRoot : System.FilePath) (mod : String) : System.FilePath :=
  let rel := String.intercalate "/" (mod.splitOn ".") ++ ".olean"
  outRoot / rel

private def extractLocalImports (src : String) : List String :=
  let lines := src.splitOn "\n"
  lines.filterMap fun raw =>
    let t := raw.trimAscii.toString
    let rest? :=
      if t.startsWith "public import " then some ((t.drop 14).trimAscii.toString)
      else if t.startsWith "meta import " then some ((t.drop 12).trimAscii.toString)
      else if t.startsWith "import " then some ((t.drop 7).trimAscii.toString)
      else none
    match rest? with
    | none => none
    | some r =>
      let mod := (r.splitOn " ").headD ""
      if mod.startsWith "X86." || mod.startsWith "Oracle." then some mod else none

private structure ModInfo where
  name : String
  file : System.FilePath
  deps : List String

/-- Kahn topological layering so each wave can compile in parallel with `IO.Process.spawn`. -/
private def topoLayers (mods : List ModInfo) : Except String (List (List ModInfo)) := do
  let known := mods.map (·.name)
  let cleaned := mods.map fun m => { m with deps := m.deps.filter (known.contains ·) }
  let rec go (rem : List ModInfo) (built : List String) (acc : List (List ModInfo)) (fuel : Nat) :
      Except String (List (List ModInfo)) :=
    match fuel with
    | 0 => .error "E_CYCLE_OR_FUEL: import cycle detected in tools/x86-oracle-ci"
    | fuel' + 1 =>
      if rem.isEmpty then .ok acc.reverse
      else
        let (ready, waiting) := rem.partition (fun m => m.deps.all (built.contains ·))
        if ready.isEmpty then
          let names := String.intercalate ", " (rem.take 5 |>.map (·.name))
          .error s!"E_IMPORT_CYCLE_OR_MISSING_DEP: stuck on [{names}]"
        else
          go waiting (built ++ ready.map (·.name)) (ready :: acc) fuel'
  go cleaned [] [] (cleaned.length + 1)

private def isUpToDate (src olean : System.FilePath) : IO Bool := do
  if !(← olean.pathExists) then
    return false
  let sm ← src.metadata
  let om ← olean.metadata
  return om.modified.sec > sm.modified.sec ||
         (om.modified.sec == sm.modified.sec && om.modified.nsec ≥ sm.modified.nsec)

private def compileBatch
    (leanBin : String)
    (srcRoot outRoot : System.FilePath)
    (batch : List ModInfo) : IO (List (String × String)) := do
  let mut procs : Array (ModInfo × IO.Process.Child ⟨.null, .piped, .piped⟩) := #[]
  for m in batch do
    let olean := moduleToOlean outRoot m.name
    if let some parent := olean.parent then
      IO.FS.createDirAll parent
    let child ← IO.Process.spawn {
      cmd := leanBin
      args := #["-R", srcRoot.toString, "-o", olean.toString, "-D", "autoImplicit=false", m.file.toString]
      env := #[("LEAN_PATH", some outRoot.toString)]
      stdin := .null
      stdout := .piped
      stderr := .piped
    }
    procs := procs.push (m, child)
  let mut failures : List (String × String) := []
  for (m, child) in procs do
    let out ← child.stdout.readToEnd
    let err ← child.stderr.readToEnd
    let code ← child.wait
    if code != 0 then
      failures := failures ++ [(m.name, out ++ err)]
  return failures

private def chunksOf {α : Type} (n : Nat) (xs : List α) : List (List α) :=
  let step := if n == 0 then 1 else n
  let rec go (rem : List α) (acc : List (List α)) (fuel : Nat) : List (List α) :=
    match fuel with
    | 0 => acc.reverse
    | fuel' + 1 =>
      match rem with
      | [] => acc.reverse
      | _ => go (rem.drop step) (rem.take step :: acc) fuel'
  go xs [] (xs.length + 1)

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

end OracleBuild

def main (args : List String) : IO UInt32 := do
  let some outStr := OracleBuild.parseFlag args "--out"
    | do
      IO.eprintln "Usage: lean --run tools/x86-oracle-ci/OracleBuild.lean --out <external-olean-dir> [--lean <lean-bin>] [--src-dir <dir>] [--jobs <N>] [--run-audit] [--repo-root <dir>]"
      return 2
  -- Hard safety guard: never drop .olean artifacts inside the repo proof or oracle directories!
  if OracleBuild.hasSubstr outStr "verification/gpu-lower/proofs" ||
     OracleBuild.hasSubstr outStr "tools/x86-oracle-ci" then
    IO.eprintln s!"E_FORBIDDEN_IN_REPO_OLEAN_DIR: refusing to write .olean files under `{outStr}`"
    return 2

  let leanBin := (OracleBuild.parseFlag args "--lean").getD "lean"
  let srcRoot := System.FilePath.mk ((OracleBuild.parseFlag args "--src-dir").getD "tools/x86-oracle-ci")
  let repoRoot := (OracleBuild.parseFlag args "--repo-root").getD "."
  let jobs := ((OracleBuild.parseFlag args "--jobs").bind String.toNat?).getD 8
  let forceRebuild := args.contains "--force"
  let runAudit := args.contains "--run-audit"

  let outRoot := System.FilePath.mk outStr
  IO.FS.createDirAll outRoot

  let x86Files ← OracleBuild.collectLeanFiles (srcRoot / "X86")
  let oracleFiles ← OracleBuild.collectLeanFiles (srcRoot / "Oracle")
  let allFiles := x86Files ++ oracleFiles
  let mut mods : List OracleBuild.ModInfo := []
  for f in allFiles do
    match OracleBuild.pathToModule srcRoot f with
    | .error e =>
      IO.eprintln s!"E_MODULE_PATH: {e}"
      return 1
    | .ok mname =>
      let src ← IO.FS.readFile f
      mods := mods ++ [{ name := mname, file := f, deps := OracleBuild.extractLocalImports src }]

  let layers ←
    match OracleBuild.topoLayers mods with
    | .ok ls => pure ls
    | .error e =>
      IO.eprintln e
      return 1

  let mut builtCount : Nat := 0
  let mut skippedCount : Nat := 0
  for layer in layers do
    let mut toCompile : List OracleBuild.ModInfo := []
    for m in layer do
      let olean := OracleBuild.moduleToOlean outRoot m.name
      let fresh ← if forceRebuild then pure false else OracleBuild.isUpToDate m.file olean
      if fresh then
        skippedCount := skippedCount + 1
      else
        toCompile := toCompile ++ [m]
    for batch in OracleBuild.chunksOf jobs toCompile do
      let fails ← OracleBuild.compileBatch leanBin srcRoot outRoot batch
      if !fails.isEmpty then
        for (mn, msg) in fails do
          IO.eprintln s!"[BUILD FAIL] {mn}:\n{msg}"
        return 1
      builtCount := builtCount + batch.length

  IO.println s!"[ORACLE BUILD PASS] total={mods.length} compiled={builtCount} cached={skippedCount} out={outRoot}"

  if runAudit then
    let auditFile := srcRoot / "OracleAudit.lean"
    let child ← IO.Process.spawn {
      cmd := leanBin
      args := #["--run", auditFile.toString, "--x86-dir", (srcRoot / "X86").toString, "--repo-root", repoRoot]
      env := #[("LEAN_PATH", some outRoot.toString)]
      stdin := .inherit
      stdout := .inherit
      stderr := .inherit
    }
    return ← child.wait
  else
    return 0
