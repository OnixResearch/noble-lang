use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

static CERTIFY_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn create_private_temp_dir(parent: &Path, prefix: &str) -> Result<PathBuf, String> {
    let pid = std::process::id();
    for _ in 0..64 {
        let seq = CERTIFY_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let mut h = blake3::Hasher::new();
        h.update(&pid.to_le_bytes());
        h.update(&seq.to_le_bytes());
        h.update(&nanos.to_le_bytes());
        let nonce = &h.finalize().to_hex()[..16];
        let candidate = parent.join(format!("{prefix}-{pid}-{seq}-{nonce}"));
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        match builder.create(&candidate) {
            Ok(()) => return Ok(candidate),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(format!(
                    "failed creating private temp dir `{}`: {e}",
                    candidate.display()
                ));
            }
        }
    }
    Err(format!(
        "exhausted retries creating private temp dir under `{}`",
        parent.display()
    ))
}

fn run_cmd_capture_with_env(
    bin: &str,
    args: &[&str],
    stdin_bytes: Option<&[u8]>,
    extra_path: Option<&str>,
    extra_env: &[(&str, &str)],
) -> Result<(i32, String, String), String> {
    let mut cmd = Command::new(bin);
    cmd.args(args);
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    if stdin_bytes.is_some() {
        cmd.stdin(Stdio::piped());
    }
    if let Some(p) = extra_path {
        let cur = std::env::var("PATH").unwrap_or_default();
        if cur.is_empty() {
            cmd.env("PATH", p);
        } else {
            cmd.env("PATH", format!("{p}:{cur}"));
        }
    }
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("failed spawning `{bin}`: {e}"))?;
    if let Some(bytes) = stdin_bytes {
        use std::io::Write as _;
        if let Some(mut stdin) = child.stdin.take() {
            stdin
                .write_all(bytes)
                .map_err(|e| format!("failed writing stdin to `{bin}`: {e}"))?;
        }
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting on `{bin}`: {e}"))?;
    Ok((
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).to_string(),
        String::from_utf8_lossy(&out.stderr).to_string(),
    ))
}

use crate::equiv::{
    build_tier0_egg_p1_request, canonicalize_f32_input_bounds, f32_domain_blake3,
    F32ErrorCertificate, F32InputBound, InputRelation,
};
use noble_ssa::ir::{EggExpr, NGraph, X86_64_DATALAYOUT, X86_64_TRIPLE};

#[derive(Clone, Debug)]
pub struct CertifyArgs {
    pub ngraph_path: PathBuf,
    pub db_path: PathBuf,
    pub backend: String,
    pub workspace: PathBuf,
    pub export_dir: Option<PathBuf>,
    pub f32_min: f64,
    pub f32_max: f64,
}

pub fn env_or(key: &str, default: &str) -> String {
    std::env::var(key)
        .ok()
        .filter(|s| !s.trim().is_empty())
        .unwrap_or_else(|| default.to_string())
}

pub fn run_cmd_capture(
    bin: &str,
    args: &[&str],
    stdin_bytes: Option<&[u8]>,
    extra_path: Option<&str>,
) -> Result<(i32, String, String), String> {
    let mut cmd = Command::new(bin);
    cmd.args(args);
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    if stdin_bytes.is_some() {
        cmd.stdin(Stdio::piped());
    }
    if let Some(p) = extra_path {
        let cur = std::env::var("PATH").unwrap_or_default();
        cmd.env("PATH", format!("{p}:{cur}"));
    }
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("failed spawning `{bin}`: {e}"))?;
    if let Some(bytes) = stdin_bytes {
        use std::io::Write as _;
        if let Some(mut stdin) = child.stdin.take() {
            stdin
                .write_all(bytes)
                .map_err(|e| format!("failed writing stdin to `{bin}`: {e}"))?;
        }
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting on `{bin}`: {e}"))?;
    Ok((
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).to_string(),
        String::from_utf8_lossy(&out.stderr).to_string(),
    ))
}

pub fn mlir_to_llvm_ir(
    mlir_bin_dir: &str,
    tmp_dir: &Path,
    tag: &str,
    mlir_src: &str,
) -> Result<PathBuf, String> {
    let mlir_path = tmp_dir.join(format!("{tag}.mlir"));
    let llvm_mlir_path = tmp_dir.join(format!("{tag}.llvm.mlir"));
    let ll_path = tmp_dir.join(format!("{tag}.ll"));
    std::fs::write(&mlir_path, mlir_src).map_err(|e| e.to_string())?;

    let mlir_opt = format!("{mlir_bin_dir}/mlir-opt");
    let mlir_translate = format!("{mlir_bin_dir}/mlir-translate");
    let (rc, _out, err) = run_cmd_capture(
        &mlir_opt,
        &[
            mlir_path.to_str().unwrap_or_default(),
            "--convert-scf-to-cf",
            "--convert-arith-to-llvm",
            "--convert-func-to-llvm",
            "--finalize-memref-to-llvm",
            "--convert-cf-to-llvm",
            "--reconcile-unrealized-casts",
            "-o",
            llvm_mlir_path.to_str().unwrap_or_default(),
        ],
        None,
        None,
    )?;
    if rc != 0 {
        return Err(format!("mlir-opt failed for {tag}: {err}"));
    }
    let (rc2, _out2, err2) = run_cmd_capture(
        &mlir_translate,
        &[
            "--mlir-to-llvmir",
            llvm_mlir_path.to_str().unwrap_or_default(),
            "-o",
            ll_path.to_str().unwrap_or_default(),
        ],
        None,
        None,
    )?;
    if rc2 != 0 {
        return Err(format!("mlir-translate failed for {tag}: {err2}"));
    }
    let raw_ll = std::fs::read_to_string(&ll_path).map_err(|e| e.to_string())?;
    let clean: Vec<&str> = raw_ll
        .lines()
        .filter(|l| {
            !l.starts_with("source_filename =")
                && !l.starts_with("; ModuleID =")
                && !l.starts_with("target datalayout =")
                && !l.starts_with("target triple =")
                && !l.starts_with("!llvm.module.flags")
                && !l.starts_with("!0 = ")
        })
        .collect();
    let wrapped = format!(
        "target datalayout = \"{X86_64_DATALAYOUT}\"\ntarget triple = \"{X86_64_TRIPLE}\"\n\n{}\n",
        clean.join("\n")
    );
    std::fs::write(&ll_path, wrapped).map_err(|e| e.to_string())?;
    Ok(ll_path)
}

const LEAN_CONSUMER_CHECK_NAME: &str = "__noble_consumer_target_check";
const LEAN_CONSUMER_SPEC_NAMESPACE: &str = "__NobleConsumerSpec";
const LEAN_CONSUMER_EXPECTED_PROP_NAME: &str = "__NobleConsumerSpec.expected_prop";

/// Renders an `EggExpr` using fully-qualified `_root_.BitVec` symbols so a hostile worker cannot
/// shadow operators, `BitVec`, or `Eq` in the consumer-owned verification footer.
pub fn egg_expr_to_lean_root(expr: &EggExpr) -> Result<String, String> {
    match expr {
        EggExpr::Var { name } => {
            if name.is_empty()
                || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                || name.starts_with(|c: char| c.is_ascii_digit())
            {
                return Err(format!("E_LEAN_INVALID_VAR: invalid Lean var `{name}`"));
            }
            Ok(name.clone())
        }
        EggExpr::Lit { value } => Ok(format!("(_root_.BitVec.ofInt 64 ({value}))")),
        EggExpr::Add { left, right } => Ok(format!(
            "(_root_.BitVec.add {} {})",
            egg_expr_to_lean_root(left)?,
            egg_expr_to_lean_root(right)?
        )),
        EggExpr::Sub { left, right } => Ok(format!(
            "(_root_.BitVec.sub {} {})",
            egg_expr_to_lean_root(left)?,
            egg_expr_to_lean_root(right)?
        )),
        EggExpr::Mul { left, right } => Ok(format!(
            "(_root_.BitVec.mul {} {})",
            egg_expr_to_lean_root(left)?,
            egg_expr_to_lean_root(right)?
        )),
    }
}

/// Constructs the exact consumer-expected Lean 4 type for `egg_p1_bridge`:
/// `∀ (in_0 : _root_.BitVec 64) ..., _root_.Eq <src_expr> <dst_expr>`.
pub fn build_expected_lean_bridge_type(
    num_inputs: usize,
    src_expr: &EggExpr,
    dst_expr: &EggExpr,
) -> Result<String, String> {
    let lhs = egg_expr_to_lean_root(src_expr)?;
    let rhs = egg_expr_to_lean_root(dst_expr)?;
    if num_inputs == 0 {
        Ok(format!("_root_.Eq {lhs} {rhs}"))
    } else {
        let binders = (0..num_inputs)
            .map(|i| format!("(in_{i} : _root_.BitVec 64)"))
            .collect::<Vec<_>>()
            .join(" ");
        Ok(format!("∀ {binders}, _root_.Eq {lhs} {rhs}"))
    }
}

/// Strictly validates `#print axioms <decl_name>` output against the allowlist:
/// ONLY `'decl_name' does not depend on any axioms` OR `'decl_name' depends on axioms: [propext]`.
pub fn validate_lean_axioms_output(decl_name: &str, stdout: &str) -> Result<String, String> {
    let prefix = format!("'{decl_name}' ");
    let matching: Vec<&str> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| l.starts_with(&prefix))
        .collect();
    if matching.len() != 1 {
        return Err(format!(
            "E_LEAN_FORBIDDEN_AXIOM: expected exactly 1 `#print axioms {decl_name}` line, found {} in:\n{stdout}",
            matching.len()
        ));
    }
    let line = matching[0];
    let allowed_none = format!("'{decl_name}' does not depend on any axioms");
    let allowed_propext = format!("'{decl_name}' depends on axioms: [propext]");
    let axioms_clean = line == allowed_none || line == allowed_propext;
    if noble_verified_cores::research_core::check_certify_and_equiv_gate(
        !decl_name.is_empty(),
        axioms_clean,
        0,
    )
    .is_ok()
    {
        Ok(line.to_string())
    } else {
        Err(format!(
            "E_LEAN_FORBIDDEN_AXIOM: disallowed axiom dependency for `{decl_name}`: {line}"
        ))
    }
}

fn check_worker_lean_directives(theorem: &str) -> Result<(), String> {
    for reserved in [
        LEAN_CONSUMER_CHECK_NAME,
        LEAN_CONSUMER_SPEC_NAMESPACE,
        "__noble_consumer_expected_prop",
    ] {
        if theorem.contains(reserved) {
            return Err(format!(
                "E_LEAN_FORBIDDEN_DIRECTIVE: worker output mentions reserved symbol `{reserved}`"
            ));
        }
    }
    for forbidden_hash in [
        "#exit", "#eval", "#print", "#check", "#reduce", "#guard", "#synth", "#where", "#align",
    ] {
        if theorem.contains(forbidden_hash) {
            return Err(format!(
                "E_LEAN_FORBIDDEN_DIRECTIVE: worker output contains forbidden Lean command `{forbidden_hash}`"
            ));
        }
    }
    for forbidden_sub in ["@[", "Lean.", "_root_."] {
        if theorem.contains(forbidden_sub) {
            return Err(format!(
                "E_LEAN_FORBIDDEN_DIRECTIVE: worker output contains forbidden Lean token `{forbidden_sub}`"
            ));
        }
    }
    let forbidden_axiom_keywords = ["axiom", "constant", "sorry", "admit"];
    let forbidden_directive_keywords = [
        "macro",
        "macro_rules",
        "syntax",
        "syntax_cat",
        "declare_syntax_cat",
        "elab",
        "elab_rules",
        "notation",
        "prefix",
        "infix",
        "infixl",
        "infixr",
        "postfix",
        "initialize",
        "builtin_initialize",
        "unsafe",
        "opaque",
        "partial",
        "include",
        "variable",
        "section",
        "namespace",
        "set_option",
        "import",
        "open",
        "attribute",
        "local",
        "scoped",
        "run_cmd",
        "run_meta",
        "register_simp_attr",
    ];
    for tok in theorem.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        if forbidden_axiom_keywords.contains(&tok) {
            return Err(format!(
                "E_LEAN_FORBIDDEN_AXIOM: worker output contains forbidden trust-escape keyword `{tok}`"
            ));
        }
        if forbidden_directive_keywords.contains(&tok) {
            return Err(format!(
                "E_LEAN_FORBIDDEN_DIRECTIVE: worker output contains forbidden Lean keyword `{tok}`"
            ));
        }
    }
    Ok(())
}

fn sanitize_lean_tag(tag: &str) -> String {
    let mut out: String = tag
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                c
            } else {
                '_'
            }
        })
        .take(48)
        .collect();
    if out.is_empty() {
        out.push_str("proof");
    }
    out
}

/// Structural isolation kernel verifier:
/// 1. Compiles the consumer-owned `expected_prop` into `ConsumerSpec.olean` with ZERO worker code.
/// 2. Compiles the worker proof into a separate `WorkerProof.olean` with empty `LEAN_PATH`.
/// 3. Runs a consumer-owned kernel checker (`ConsumerCheck.lean`) that NEVER imports `WorkerProof`
///    at syntax/elaboration time; instead it loads both `.olean` files with `loadExts := false`,
///    invokes `Environment.addDeclCore` (the Lean 4 kernel) to verify
///    `egg_p1_bridge : __NobleConsumerSpec.expected_prop`, and collects kernel axioms directly.
///
/// Because `ConsumerSpec` is compiled completely without `WorkerProof` and `ConsumerCheck` loads
/// `.olean`s with `loadExts := false`, NO `prefix`/`infix`/`notation`/`macro`/`elab`/`syntax`
/// directive in worker code can ever shadow `_root_.Eq` or influence the checked proposition.
fn verify_lean_theorem_isolated_kernel(
    lean_bin: &str,
    tmp_dir: &Path,
    tag: &str,
    theorem: &str,
    expected_prop: &str,
) -> Result<(PathBuf, String), String> {
    let safe_tag = sanitize_lean_tag(tag);
    let iso_dir = create_private_temp_dir(tmp_dir, &format!("lean-iso-{safe_tag}"))?;
    let iso_dir_str = iso_dir
        .to_str()
        .ok_or_else(|| "E_LEAN_PATH: non-UTF8 isolated temp dir".to_string())?;
    let lean_bin_dir = Path::new(lean_bin)
        .parent()
        .and_then(|p| p.to_str())
        .filter(|s| !s.is_empty());

    // 1. Compile consumer-owned expected proposition into ConsumerSpec.olean with ZERO worker code.
    let spec_lean = iso_dir.join("ConsumerSpec.lean");
    let spec_olean = iso_dir.join("ConsumerSpec.olean");
    let spec_src = format!(
        "namespace {LEAN_CONSUMER_SPEC_NAMESPACE}\ndef expected_prop : Prop :=\n  {expected_prop}\nend {LEAN_CONSUMER_SPEC_NAMESPACE}\n"
    );
    std::fs::write(&spec_lean, &spec_src).map_err(|e| e.to_string())?;
    let (src_rc, src_out, src_err) = run_cmd_capture_with_env(
        lean_bin,
        &[
            "-R",
            iso_dir_str,
            "-o",
            spec_olean.to_str().unwrap_or_default(),
            spec_lean.to_str().unwrap_or_default(),
        ],
        None,
        lean_bin_dir,
        &[("LEAN_PATH", "")],
    )?;
    if src_rc != 0 {
        let combined = format!("{src_out}\n{src_err}").trim().to_string();
        return Err(format!(
            "E_LEAN_SPEC_COMPILE_FAILED: consumer expected proposition failed to compile for {tag}:\n{combined}"
        ));
    }

    // 2. Compile untrusted worker proof into its own isolated WorkerProof.olean (empty LEAN_PATH).
    let worker_lean = iso_dir.join("WorkerProof.lean");
    let worker_olean = iso_dir.join("WorkerProof.olean");
    let theorem_trimmed = theorem.trim_end();
    std::fs::write(&worker_lean, format!("{theorem_trimmed}\n")).map_err(|e| e.to_string())?;
    let (wrc, wout, werr) = run_cmd_capture_with_env(
        lean_bin,
        &[
            "-R",
            iso_dir_str,
            "-o",
            worker_olean.to_str().unwrap_or_default(),
            worker_lean.to_str().unwrap_or_default(),
        ],
        None,
        lean_bin_dir,
        &[("LEAN_PATH", "")],
    )?;
    let worker_combined = format!("{wout}\n{werr}").trim().to_string();
    if wrc != 0 {
        return Err(format!(
            "E_LEAN_PROOF_FAILED: Lean 4.35 worker module failed to compile for {tag}:\n{worker_combined}"
        ));
    }
    if worker_combined.contains("sorry") {
        return Err(format!(
            "E_LEAN_FORBIDDEN_AXIOM: Lean 4.35 worker proof for {tag} referenced sorry:\n{worker_combined}"
        ));
    }
    if !worker_combined.is_empty() {
        return Err(format!(
            "E_LEAN_UNEXPECTED_OUTPUT: Lean 4.35 emitted unexpected output compiling worker proof for {tag}:\n{worker_combined}"
        ));
    }

    // 3. Verify in a separate consumer kernel checker that loads .oleans with `loadExts := false`
    //    (NEVER `import WorkerProof` into syntax/elaboration!).
    let check_lean = iso_dir.join("ConsumerCheck.lean");
    let check_src = format!(
        r#"import Lean
open Lean

def printAxioms (env : Environment) (name : Name) : IO Unit := do
  let (axs, _) ← ((Lean.collectAxioms name : CoreM (Array Name)).toIO
    {{ fileName := "<noble-check>", fileMap := default }}
    {{ env := env }})
  if axs.isEmpty then
    IO.println s!"'{{name}}' does not depend on any axioms"
  else
    let axStr := ", ".intercalate (axs.toList.map toString)
    IO.println s!"'{{name}}' depends on axioms: [{{axStr}}]"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{{ module := `ConsumerSpec }}, {{ module := `WorkerProof }}] {{}} (loadExts := false)
  match env.find? `egg_p1_bridge with
  | none =>
    IO.eprintln "Unknown constant 'egg_p1_bridge'"
    IO.Process.exit 1
  | some cinfo =>
    match cinfo with
    | .thmInfo info =>
      if !info.levelParams.isEmpty then
        IO.eprintln "Type mismatch: 'egg_p1_bridge' must not be universe-polymorphic"
        IO.Process.exit 1
    | .defnInfo info =>
      if !info.levelParams.isEmpty then
        IO.eprintln "Type mismatch: 'egg_p1_bridge' must not be universe-polymorphic"
        IO.Process.exit 1
    | _ =>
      IO.eprintln "E_LEAN_FORBIDDEN_AXIOM: 'egg_p1_bridge' must be a concrete theorem or definition"
      IO.Process.exit 1
  let checkName := `{LEAN_CONSUMER_CHECK_NAME}
  let decl := Declaration.thmDecl {{
    name := checkName
    levelParams := []
    type := mkConst `{LEAN_CONSUMER_EXPECTED_PROP_NAME}
    value := mkConst `egg_p1_bridge
  }}
  match env.addDeclCore 0 0 decl none with
  | .error e =>
    let msg ← (e.toMessageData {{}}).toString
    IO.eprintln s!"Type mismatch: {{msg}}"
    IO.Process.exit 1
  | .ok env2 =>
    printAxioms env2 `egg_p1_bridge
    printAxioms env2 checkName
"#
    );
    std::fs::write(&check_lean, &check_src).map_err(|e| e.to_string())?;

    let (lrc, lout, lerr) = run_cmd_capture_with_env(
        lean_bin,
        &["--run", check_lean.to_str().unwrap_or_default()],
        None,
        lean_bin_dir,
        &[("LEAN_PATH", iso_dir_str)],
    )?;
    let combined = format!("{lout}\n{lerr}").trim().to_string();
    if lrc != 0 {
        if combined.contains("E_LEAN_FORBIDDEN_AXIOM") {
            return Err(format!(
                "E_LEAN_FORBIDDEN_AXIOM: Lean 4.35 kernel rejected `egg_p1_bridge` for {tag}:\n{combined}"
            ));
        }
        let is_prop_mismatch = combined.contains("Type mismatch")
            || combined.contains("type mismatch")
            || combined.contains("Unknown identifier `egg_p1_bridge`")
            || combined.contains("unknown identifier 'egg_p1_bridge'")
            || combined.contains("Unknown constant `egg_p1_bridge`")
            || combined.contains("unknown constant 'egg_p1_bridge'");
        if is_prop_mismatch {
            return Err(format!(
                "E_LEAN_WRONG_PROPOSITION: Lean 4.35 kernel rejected `egg_p1_bridge` against expected proposition `{expected_prop}` for {tag}:\n{combined}"
            ));
        }
        return Err(format!(
            "E_LEAN_PROOF_FAILED: Lean 4.35 isolated kernel check failed for {tag}:\n{combined}"
        ));
    }

    let bridge_ax = validate_lean_axioms_output("egg_p1_bridge", &lout)?;
    let check_ax = validate_lean_axioms_output(LEAN_CONSUMER_CHECK_NAME, &lout)?;

    // Ensure no warnings (e.g., `sorry`), stderr noise, or unexpected stdout lines slipped through.
    let non_empty_out: Vec<&str> = lout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    if non_empty_out.len() != 2
        || non_empty_out[0] != bridge_ax
        || non_empty_out[1] != check_ax
        || !lerr.trim().is_empty()
    {
        if combined.contains("sorry") {
            return Err(format!(
                "E_LEAN_FORBIDDEN_AXIOM: Lean 4.35 proof for {tag} referenced sorry:\n{combined}"
            ));
        }
        return Err(format!(
            "E_LEAN_UNEXPECTED_OUTPUT: Lean 4.35 emitted unexpected output for {tag}:\n{combined}"
        ));
    }

    Ok((worker_lean, bridge_ax))
}

/// Runs Lean 4.35 on a worker-supplied `lean_theorem` using BOTH:
/// 1. Strict worker directive/keyword rejection (`check_worker_lean_directives`), AND
/// 2. Structural module isolation (`ConsumerSpec.olean` compiled without worker code +
///    `WorkerProof.olean` verified via `importModules ... (loadExts := false)` and kernel
///    `Environment.addDeclCore` + `collectAxioms`).
pub fn verify_lean_theorem_with_lean(
    lean_bin: &str,
    tmp_dir: &Path,
    tag: &str,
    theorem: &str,
    expected_prop: &str,
) -> Result<(PathBuf, String), String> {
    check_worker_lean_directives(theorem)?;
    verify_lean_theorem_isolated_kernel(lean_bin, tmp_dir, tag, theorem, expected_prop)
}

pub fn run_lean_proof_check(
    worker_bin: &str,
    lean_bin: &str,
    tmp_dir: &Path,
    tag: &str,
    num_inputs: usize,
    src_expr: &EggExpr,
    dst_expr: &EggExpr,
) -> Result<(PathBuf, String), String> {
    let expected_prop = build_expected_lean_bridge_type(num_inputs, src_expr, dst_expr)?;
    let egg_req = build_tier0_egg_p1_request(num_inputs, src_expr.clone(), dst_expr.clone());
    let payload = serde_json::to_vec(&egg_req).map_err(|e| e.to_string())?;
    let (rc, out, err) = run_cmd_capture(worker_bin, &[], Some(&payload), None)?;
    if rc != 0 {
        return Err(format!(
            "noble-egglog-worker failed for {tag}: {out}\n{err}"
        ));
    }
    let resp: serde_json::Value =
        serde_json::from_str(out.trim()).map_err(|e| format!("bad worker JSON: {e}"))?;
    if resp.get("status").and_then(|v| v.as_str()) != Some("ok") {
        return Err(format!("egglog worker rejected {tag}: {resp}"));
    }
    let theorem = resp
        .get("lean_theorem")
        .and_then(|v| v.as_str())
        .ok_or_else(|| format!("missing lean_theorem for {tag}"))?;
    verify_lean_theorem_with_lean(lean_bin, tmp_dir, tag, theorem, &expected_prop)
}

pub fn build_f32_cache_domain(
    graph: &NGraph,
    f32_min: f64,
    f32_max: f64,
) -> Result<(InputRelation, Vec<F32InputBound>, String), String> {
    let raw_bounds: Vec<F32InputBound> = (0..graph.num_inputs)
        .map(|slot| F32InputBound {
            slot,
            min_val: f32_min,
            max_val: f32_max,
        })
        .collect();
    let canon_bounds = canonicalize_f32_input_bounds(&raw_bounds)?;
    let rel = InputRelation::ExactDyadic;
    let domain_b3 = f32_domain_blake3(&rel, &canon_bounds)?;
    Ok((rel, canon_bounds, domain_b3))
}

pub fn validate_cached_f32_cert_file(
    cert_path: &Path,
    expected_source_blake3: &str,
    expected_rel: &InputRelation,
    expected_bounds: &[F32InputBound],
) -> Result<F32ErrorCertificate, String> {
    let raw = std::fs::read_to_string(cert_path).map_err(|e| {
        format!(
            "failed reading cached f32 cert `{}`: {e}",
            cert_path.display()
        )
    })?;
    let cert: F32ErrorCertificate =
        serde_json::from_str(&raw).map_err(|e| format!("malformed cached f32 cert JSON: {e}"))?;
    cert.verify_integrity()?;
    if cert.source_blake3 != expected_source_blake3 {
        return Err("cached f32 cert source_blake3 mismatch".to_string());
    }
    if &cert.input_relation != expected_rel {
        return Err("cached f32 cert input_relation mismatch".to_string());
    }
    if cert.input_bounds != expected_bounds {
        return Err("cached f32 cert input_bounds mismatch".to_string());
    }
    Ok(cert)
}

