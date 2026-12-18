-- Copyright 2026 OnixResearch / Noble contributors
-- SPDX-License-Identifier: Apache-2.0
import Oracle.ManualLock
import Oracle.Engine
import Oracle.NobleCorpus
import Oracle.NegativeControls
import Oracle.StepChecks

/-!
# Noble Offline Non-TCB x86-64 Differential Oracle CLI (`OracleAudit`)

Runs under Noble's single pinned Lean 4.35.0 toolchain (`LEAN_PATH=<out> lean --run ...`).
Strictly offline and outside the TCB (`0` TCB LOC; `replaces_silicon_fuzzing: false`;
`replaces_lean_proofs: false`).
-/

namespace OracleAudit

open X86
open Oracle.ManualLock
open Oracle.Engine
open Oracle.NobleCorpus
open Oracle.NegativeControls
open Oracle.StepChecks

private def jsonEscape (s : String) : String :=
  String.ofList <| s.toList.flatMap fun c =>
    match c with
    | '"' => ['\\', '"']
    | '\\' => ['\\', '\\']
    | '\n' => ['\\', 'n']
    | '\r' => ['\\', 'r']
    | '\t' => ['\\', 't']
    | _ => [c]

private def jsonStr (s : String) : String :=
  "\"" ++ jsonEscape s ++ "\""

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private partial def collectFilesWithExt (dir : System.FilePath) (ext : String) :
    IO (List System.FilePath) := do
  if !(← dir.pathExists) then
    return []
  let entries ← dir.readDir
  let mut out : Array System.FilePath := #[]
  for ent in entries do
    let p := ent.path
    if ← p.isDir then
      let sub ← collectFilesWithExt p ext
      for sp in sub do
        out := out.push sp
    else if p.extension == some ext then
      out := out.push p
  return (out.qsort (fun a b => a.toString < b.toString)).toList

/-- Hard Guard #1 (Isolation): Verify that ZERO files in `verification/gpu-lower/proofs/`
    or `crates/noble-pcc/` import or reference `x86-oracle-ci`, `X86.Decode`, or `Oracle.`. -/
private def auditTcbIsolation (repoRoot : System.FilePath) : IO (Nat × List String) := do
  let proofsDir := repoRoot / "verification" / "gpu-lower" / "proofs"
  let pccDir := repoRoot / "crates" / "noble-pcc" / "src"
  let leanFiles ← collectFilesWithExt proofsDir "lean"
  let rsFiles ← collectFilesWithExt pccDir "rs"
  let mut violations : List String := []
  for f in leanFiles do
    let src ← IO.FS.readFile f
    for line in src.splitOn "\n" do
      let t := line.trimAscii.toString
      if t.startsWith "import " &&
         (hasSubstr t "X86." || hasSubstr t "Oracle." || hasSubstr t "x86-oracle-ci") then
        violations := violations ++ [s!"E_TCB_ISOLATION: {f}: forbidden import `{t}`"]
  for f in rsFiles do
    let src ← IO.FS.readFile f
    if hasSubstr src "x86-oracle-ci" || hasSubstr src "OracleAudit" then
      violations := violations ++ [s!"E_TCB_ISOLATION: {f}: forbidden reference to x86-oracle-ci"]
  return (leanFiles.length + rsFiles.length, violations)

private def featuresOfProfile (p : String) : Except String (List Feature) :=
  match p with
  | "scalar" => .ok featuresScalar64
  | "avx2" => .ok featuresAvx2Bmi1
  | "avx512" => .ok featuresAvx512VL
  | _ => .error s!"E_UNKNOWN_PROFILE: unknown ISA profile `{p}` (expected scalar|avx2|avx512)"

private def parseFlag (args : List String) (flag : String) : Option String :=
  match args with
  | [] => none
  | k :: v :: rest => if k == flag then some v else parseFlag (v :: rest) flag
  | [_] => none

private def formatFamilies (fams : List (String × Nat)) : String :=
  String.intercalate ", " (fams.map fun (k, v) => s!"{k}:{v}")

private def runFullAudit (x86Dir : System.FilePath) (repoRoot : System.FilePath)
    (configStr : String) : IO UInt32 := do
  let role := canonicalHonestRole
  -- 0. Config gate (must be manual / manual_only)
  let mode ←
    match validateOracleConfig configStr with
    | .ok m => pure m
    | .error err =>
      IO.eprintln s!"[ORACLE FAIL] {err}"
      return 2

  -- 1. Hard Guard #1: TCB Isolation check
  let (tcbScanned, isoViolations) ← auditTcbIsolation repoRoot
  let isoOk := isoViolations.isEmpty

  -- 2. Hard Guard #2: Manual-Only static source scan on X86/ shim tree
  let (x86Files, lockViolations) ← auditX86TreeManualOnly x86Dir
  let lockOk := x86Files > 0 && lockViolations.isEmpty

  -- 3. Live Differential Audit of all Noble kernels
  let kernelReports := allNobleKernels.map fun k =>
    (k.isaProfile, auditByteStream mode k.name k.features (u8ListToBytes k.bytes))
  let allKernelsOk := kernelReports.all (fun (_, r) => r.ok)
  let totalBytes := kernelReports.foldl (fun acc (_, r) => acc + r.totalBytes) 0
  let totalInsns := kernelReports.foldl (fun acc (_, r) => acc + r.decodedInsns) 0
  let totalPortable := kernelReports.foldl (fun acc (_, r) => acc + r.portableInsns) 0

  -- 4. Single-Instruction Semantic Step Differential Checks
  let stepResults := runAllStepChecks
  let allStepsOk := stepResults.all (·.passed)

  -- 5. Fail-Closed Negative Controls
  let negResults := runAllNegativeControls
  let allNegsOk := negResults.all (·.rejectedFailClosed)

  -- Print explicit Honest Role banner + JSON receipt
  IO.println "=== NOBLE ISOLATED NON-TCB X86-64 DIFFERENTIAL ORACLE (LEAN 4.35.0) ==="
  IO.println (
    "{" ++
    s!"\"role\":{jsonStr role.role}," ++
    s!"\"replaces_silicon_fuzzing\":{role.replacesSiliconFuzzing}," ++
    s!"\"replaces_lean_proofs\":{role.replacesLeanProofs}," ++
    s!"\"tcb_loc\":{role.tcbLoc}," ++
    s!"\"evidence_mode\":\"manual_only\"," ++
    s!"\"compile_time_manual_lock\":\"PASS\"," ++
    s!"\"static_x86_tree_files\":{x86Files}," ++
    s!"\"static_manual_lock_violations\":{lockViolations.length}," ++
    s!"\"tcb_isolation_files_scanned\":{tcbScanned}," ++
    s!"\"tcb_isolation_violations\":{isoViolations.length}," ++
    s!"\"kernels_audited\":{kernelReports.length}," ++
    s!"\"total_bytes_audited\":{totalBytes}," ++
    s!"\"total_insns_decoded\":{totalInsns}," ++
    s!"\"total_insns_portable\":{totalPortable}," ++
    s!"\"step_checks_passed\":{(stepResults.filter (·.passed)).length}," ++
    s!"\"step_checks_total\":{stepResults.length}," ++
    s!"\"negative_controls_rejected\":{(negResults.filter (·.rejectedFailClosed)).length}," ++
    s!"\"negative_controls_total\":{negResults.length}" ++
    "}"
  )

  IO.println s!"[GUARD-1 ISOLATION] {(if isoOk then "PASS" else "FAIL")} (scanned {tcbScanned} TCB files, {isoViolations.length} violations, 0 TCB LOC)"
  for v in isoViolations do
    IO.eprintln s!"  {v}"

  IO.println s!"[GUARD-2 MANUAL-ONLY LOCK] {(if lockOk then "PASS" else "FAIL")} (compile-time Lean env lock PASS + scanned {x86Files} X86/*.lean files, {lockViolations.length} violations)"
  for v in lockViolations do
    IO.eprintln s!"  {v}"

  IO.println "[GUARD-3 HONEST ROLE] role=offline_non_tcb_differential_oracle replaces_silicon_fuzzing=false replaces_lean_proofs=false"

  IO.println "--- KERNEL DIFFERENTIAL AUDIT (Intel+AMD decodeBytes & portableEncodings) ---"
  for (isa, r) in kernelReports do
    if r.ok then
      IO.println s!"[KERNEL PASS] {r.name} [{isa}]: {r.totalBytes} B -> {r.decodedInsns}/{r.decodedInsns} decoded (Intel==AMD), {r.portableInsns}/{r.decodedInsns} portableEncodings PASS ({formatFamilies r.familyCounts})"
    else
      IO.eprintln s!"[KERNEL FAIL] {r.name} [{isa}]: failed at byte offset {r.failureOffset.getD 0} (hex={r.failureBytesHex}): {r.failureReason}"

  IO.println "--- SINGLE-INSTRUCTION SEMANTIC STEP CHECKS (X86.Insn.*.run) ---"
  for s in stepResults do
    let tag := if s.passed then "[STEP PASS]" else "[STEP FAIL]"
    IO.println s!"{tag} {s.id} ({s.bytesHex}): {s.detail}"

  IO.println "--- FAIL-CLOSED NEGATIVE CONTROLS ---"
  for n in negResults do
    let tag := if n.rejectedFailClosed then "[NEG-CTRL REJECTED]" else "[NEG-CTRL UNEXPECTED-ACCEPT]"
    IO.println s!"{tag} {n.id}: {n.description} | intel={n.intelDetail} | amd={n.amdDetail} | oracle={n.oracleReason}"

  let allPass := isoOk && lockOk && allKernelsOk && allStepsOk && allNegsOk
  if allPass then
    IO.println s!"ORACLE_AUDIT_ALL_PASS (kernels={kernelReports.length}, bytes={totalBytes}, insns={totalInsns}/{totalPortable} portable, steps={stepResults.length}/{stepResults.length}, neg_controls={negResults.length}/{negResults.length} rejected fail-closed)"
    return 0
  else
    IO.eprintln "ORACLE_AUDIT_FAILED"
    return 1

private def runHexAudit (hexStr profileStr configStr : String) : IO UInt32 := do
  let mode ←
    match validateOracleConfig configStr with
    | .ok m => pure m
    | .error err =>
      IO.eprintln s!"[ORACLE REJECT] {err}"
      return 2
  let features ←
    match featuresOfProfile profileStr with
    | .ok fs => pure fs
    | .error err =>
      IO.eprintln s!"[ORACLE REJECT] {err}"
      return 2
  let bs ←
    match parseHexBytes hexStr with
    | .ok b => pure b
    | .error err =>
      IO.eprintln s!"[ORACLE REJECT] {err}"
      return 2
  let r := auditByteStream mode "cli-hex" features bs
  if r.ok then
    IO.println s!"[HEX PASS] role=offline_non_tcb_differential_oracle replaces_silicon_fuzzing=false replaces_lean_proofs=false bytes={r.totalBytes} insns={r.decodedInsns} portable={r.portableInsns}"
    return 0
  else
    IO.eprintln s!"[HEX REJECT] offset={r.failureOffset.getD 0} hex={r.failureBytesHex} reason={r.failureReason}"
    return 1

end OracleAudit

def main (args : List String) : IO UInt32 := do
  let cfg := (OracleAudit.parseFlag args "--config").getD "manual_only"
  match OracleAudit.parseFlag args "--hex" with
  | some hexStr =>
    let prof := (OracleAudit.parseFlag args "--profile").getD "avx512"
    OracleAudit.runHexAudit hexStr prof cfg
  | none =>
    let x86Dir := System.FilePath.mk ((OracleAudit.parseFlag args "--x86-dir").getD "tools/x86-oracle-ci/X86")
    let repoRoot := System.FilePath.mk ((OracleAudit.parseFlag args "--repo-root").getD ".")
    OracleAudit.runFullAudit x86Dir repoRoot cfg
