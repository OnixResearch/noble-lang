-- Copyright 2026 OnixResearch / Noble contributors
-- SPDX-License-Identifier: Apache-2.0
import Lean
import X86.Config.Profile
import X86.Decode.Encodable
import X86.Encode.Portable

/-!
# Manual-Only Evidence Lock & Honest Role Declaration (`Oracle.ManualLock`)

Enforces the three non-negotiable architectural boundaries of `tools/x86-oracle-ci/`:
1. **Isolation (`0` TCB LOC):** Strictly isolated outside `verification/gpu-lower/proofs/`
   and all `crates/noble-pcc*` crates.
2. **`manual`-Only Lock (Compile-Time + Type-Level + Static Source Audit):**
   - `OracleEvidenceMode` is a closed single-variant enum (`manualOnly`) making `measured`
     unrepresentable in oracle configurations.
   - Compile-time Lean 4.35 elaborator assertion (`#assert_manual_only_oracle_env`) inspects
     the active Lean `Environment` and fails compilation if ANY declaration in `X86.Chip.*`,
     any `measured` evidence profile, or any `withExactTraps` / `withCurrentCode` /
     `withOrderedShootdowns` / `withOrderedStartup` narrowing combinator is present.
   - Runtime/CI config validator (`validateOracleConfig`) and Lean source scanner
     (`scanLeanSourceForbidden`) reject forbidden profiles/narrowings fail-closed.
3. **Honest Role:** Explicitly labels every oracle report as:
   `role: "offline_non_tcb_differential_oracle"`,
   `replaces_silicon_fuzzing: false`,
   `replaces_lean_proofs: false`.
-/

namespace Oracle.ManualLock

/-- Closed evidence mode enum: ONLY `manualOnly` is representable in the oracle. -/
inductive OracleEvidenceMode where
  | manualOnly
  deriving DecidableEq, Repr

/-- Explicit honest role declaration emitted on every oracle report. -/
structure OracleHonestRole where
  role : String := "offline_non_tcb_differential_oracle"
  replacesSiliconFuzzing : Bool := false
  replacesLeanProofs : Bool := false
  tcbLoc : Nat := 0
  evidenceMode : OracleEvidenceMode := .manualOnly
  deriving DecidableEq, Repr

def canonicalHonestRole : OracleHonestRole := {}

/-- Forbidden declaration suffixes / prefixes that MUST NEVER exist in the `X86` oracle shim. -/
def forbiddenX86NameFragments : List String := [
  "withExactTraps",
  "withCurrentCode",
  "withOrderedShootdowns",
  "withOrderedStartup",
  "measured"
]

def forbiddenX86Prefixes : List String := [
  "X86.Chip"
]

private def nameStartsWithPrefix (n : Lean.Name) (pfx : String) : Bool :=
  let s := n.toString
  s == pfx || s.startsWith (pfx ++ ".")

private def isForbiddenX86Decl (n : Lean.Name) : Bool :=
  let s := n.toString
  if !s.startsWith "X86." then
    false
  else
    forbiddenX86Prefixes.any (nameStartsWithPrefix n) ||
    (match n with
     | .str _ leaf => forbiddenX86NameFragments.contains leaf
     | _ => false)

/-- Compile-time Lean 4.35 environment assertion proving that NO `X86.Chip.*`,
    `X86.*.measured`, or `X86.Profile.with*` narrowing declarations exist in the
    compiled `X86` environment. Fails elaboration if violated. -/
elab "#assert_manual_only_oracle_env" : command => do
  let env ← Lean.getEnv
  let mut violations : Array String := #[]
  for (name, _) in env.constants.map₁.toList do
    if isForbiddenX86Decl name then
      violations := violations.push name.toString
  for (name, _) in env.constants.map₂.toList do
    if isForbiddenX86Decl name then
      violations := violations.push name.toString
  if !violations.isEmpty then
    throwError "E_ORACLE_MANUAL_LOCK_VIOLATION: forbidden non-manual X86 declarations present in environment: {violations.toList}"

#assert_manual_only_oracle_env

/-- Fail-closed configuration gate: accepts ONLY `"manual"` / `"manual_only"`,
    explicitly classifying forbidden `measured` and `with*` narrowing tokens. -/
def validateOracleConfig (raw : String) : Except String OracleEvidenceMode :=
  let norm := raw.trimAscii.toString
  if norm == "manual" || norm == "manual_only" then
    .ok .manualOnly
  else if norm == "measured" || norm.startsWith "measured:" || norm.startsWith "measured(" then
    .error s!"E_FORBIDDEN_MEASURED_PROFILE: chip-specific `measured` profile `{norm}` is statically forbidden; oracle is locked to manual-only"
  else if norm == "withOrderedShootdowns" || norm == "withCurrentCode" ||
          norm == "withExactTraps" || norm == "withOrderedStartup" then
    .error s!"E_FORBIDDEN_WITH_NARROWING: narrowing combinator `{norm}` is statically forbidden; oracle is locked to manual-only"
  else if norm.startsWith "X86.Chip" then
    .error s!"E_FORBIDDEN_CHIP_MODULE: `{norm}` is excluded from the manual-only oracle"
  else
    .error s!"E_UNKNOWN_ORACLE_CONFIG: unrecognized config `{norm}` (only `manual` / `manual_only` permitted)"

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Strip Lean `--` line comments and nested `/- ... -/` block comments from source text. -/
def stripLeanComments (src : String) : String :=
  let chars := src.toList
  let rec go (cs : List Char) (blockDepth : Nat) (inLine : Bool) (acc : List Char) : List Char :=
    if inLine then
      match cs with
      | [] => acc.reverse
      | '\n' :: rest => go rest blockDepth false ('\n' :: acc)
      | _ :: rest => go rest blockDepth true acc
    else if blockDepth > 0 then
      match cs with
      | [] => acc.reverse
      | '/' :: '-' :: r2 => go r2 (blockDepth + 1) false acc
      | '-' :: '/' :: r2 => go r2 (blockDepth - 1) false acc
      | '\n' :: rest => go rest blockDepth false ('\n' :: acc)
      | _ :: rest => go rest blockDepth false acc
    else
      match cs with
      | [] => acc.reverse
      | '-' :: '-' :: r2 => go r2 0 true acc
      | '/' :: '-' :: r2 => go r2 1 false acc
      | c :: rest => go rest 0 false (c :: acc)
  termination_by cs.length
  String.ofList (go chars 0 false [])

/-- Extract identifier tokens (preserving dotted module paths like `X86.Chip.Claim`)
    from comment-stripped Lean code. -/
private def extractTokens (code : String) : List String :=
  let rec go (cs : List Char) (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] =>
      let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
      acc'.reverse
    | c :: rest =>
      if isIdentChar c || c == '.' then
        go rest (c :: cur) acc
      else
        let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
        go rest [] acc'
  go code.toList [] []

/-- Scan a Lean source file (after stripping comments) for any forbidden `measured`,
    `withOrderedShootdowns`, `withCurrentCode`, `withExactTraps`, `withOrderedStartup`,
    or `X86.Chip` code token. Returns a list of violation descriptions. -/
def scanLeanSourceForbidden (relPath : String) (src : String) : List String :=
  let code := stripLeanComments src
  let toks := extractTokens code
  let checkTok (tok : String) : Option String :=
    let parts := tok.splitOn "."
    if tok == "X86.Chip" || tok.startsWith "X86.Chip." then
      some s!"E_FORBIDDEN_CHIP_IMPORT: {relPath}: forbidden module reference `{tok}`"
    else
      match forbiddenX86NameFragments.find? (fun bad => parts.contains bad) with
      | some bad =>
        some s!"E_FORBIDDEN_MANUAL_LOCK_TOKEN: {relPath}: forbidden non-manual token `{bad}` in `{tok}`"
      | none => none
  toks.filterMap checkTok

/-- Recursive directory walk returning sorted `.lean` file paths. -/
partial def collectLeanFiles (dir : System.FilePath) : IO (List System.FilePath) := do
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

/-- Audit the entire `X86/` shim directory on disk for zero forbidden non-manual tokens. -/
def auditX86TreeManualOnly (x86Dir : System.FilePath) : IO (Nat × List String) := do
  let files ← collectLeanFiles x86Dir
  let mut violations : List String := []
  for f in files do
    let src ← IO.FS.readFile f
    violations := violations ++ scanLeanSourceForbidden f.toString src
  return (files.length, violations)

end Oracle.ManualLock
