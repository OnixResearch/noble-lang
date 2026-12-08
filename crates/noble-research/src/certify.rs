use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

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
    if line == allowed_none || line == allowed_propext {
        Ok(line.to_string())
    } else {
        Err(format!(
            "E_LEAN_FORBIDDEN_AXIOM: disallowed axiom dependency for `{decl_name}`: {line}"
        ))
    }
}

fn check_worker_lean_directives(theorem: &str) -> Result<(), String> {
    if theorem.contains(LEAN_CONSUMER_CHECK_NAME) {
        return Err(format!(
            "E_LEAN_FORBIDDEN_DIRECTIVE: worker output mentions reserved symbol `{LEAN_CONSUMER_CHECK_NAME}`"
        ));
    }
    for forbidden_hash in ["#exit", "#eval", "#print", "#check", "#reduce"] {
        if theorem.contains(forbidden_hash) {
            return Err(format!(
                "E_LEAN_FORBIDDEN_DIRECTIVE: worker output contains forbidden Lean command `{forbidden_hash}`"
            ));
        }
    }
    let forbidden_keywords = [
        "macro",
        "macro_rules",
        "syntax",
        "elab",
        "notation",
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
    ];
    for tok in theorem.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        if forbidden_keywords.contains(&tok) {
            return Err(format!(
                "E_LEAN_FORBIDDEN_DIRECTIVE: worker output contains forbidden Lean keyword `{tok}`"
            ));
        }
    }
    Ok(())
}

fn lean_error_mentions_line_at_or_after(output: &str, min_line: usize) -> bool {
    for line in output.lines() {
        let mut parts = line.split(':');
        let _file = parts.next();
        if let Some(line_no_str) = parts.next() {
            if let Ok(line_no) = line_no_str.trim().parse::<usize>() {
                if line_no >= min_line && line.contains("error:") {
                    return true;
                }
            }
        }
    }
    false
}

/// Runs Lean 4.35 on a worker-supplied `lean_theorem`, appending a consumer-owned verification
/// footer asserting the exact expected proposition (`expected_prop`) and enforcing the strict
/// `#print axioms` allowlist (`does not depend on any axioms` or `depends on axioms: [propext]`).
pub fn verify_lean_theorem_with_lean(
    lean_bin: &str,
    tmp_dir: &Path,
    tag: &str,
    theorem: &str,
    expected_prop: &str,
) -> Result<(PathBuf, String), String> {
    check_worker_lean_directives(theorem)?;

    let theorem_trimmed = theorem.trim_end();
    let theorem_lines = if theorem_trimmed.is_empty() {
        0
    } else {
        theorem_trimmed.lines().count()
    };
    // Line layout:
    //   1..=theorem_lines: worker theorem
    //   theorem_lines + 1: blank line
    //   theorem_lines + 2: comment line
    //   theorem_lines + 3: `theorem __noble_consumer_target_check : ... :=`
    let footer_start_line = theorem_lines + 3;

    let lean_file = tmp_dir.join(format!("{tag}.lean"));
    let lean_src = format!(
        "{theorem_trimmed}\n\n-- Consumer-owned verification footer (noble-gpu-lower)\ntheorem {LEAN_CONSUMER_CHECK_NAME} : {expected_prop} :=\n  @_root_.egg_p1_bridge\n#print axioms _root_.egg_p1_bridge\n#print axioms {LEAN_CONSUMER_CHECK_NAME}\n"
    );
    std::fs::write(&lean_file, &lean_src).map_err(|e| e.to_string())?;

    let (lrc, lout, lerr) = run_cmd_capture(
        lean_bin,
        &[lean_file.to_str().unwrap_or_default()],
        None,
        None,
    )?;
    let combined = format!("{lout}\n{lerr}").trim().to_string();
    if lrc != 0 {
        let is_prop_mismatch = lean_error_mentions_line_at_or_after(&combined, footer_start_line)
            || combined.contains(LEAN_CONSUMER_CHECK_NAME)
            || combined.contains("Type mismatch")
            || combined.contains("type mismatch")
            || combined.contains("Unknown identifier `_root_.egg_p1_bridge`")
            || combined.contains("unknown identifier '_root_.egg_p1_bridge'")
            || combined.contains("Unknown constant `egg_p1_bridge`")
            || combined.contains("unknown constant 'egg_p1_bridge'");
        if is_prop_mismatch {
            return Err(format!(
                "E_LEAN_WRONG_PROPOSITION: Lean 4.35 rejected `egg_p1_bridge` against expected proposition `{expected_prop}` for {tag}:\n{combined}"
            ));
        }
        return Err(format!(
            "E_LEAN_PROOF_FAILED: Lean 4.35 check failed for {tag}:\n{combined}"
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

    Ok((lean_file, bridge_ax))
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


#[cfg(test)]
mod tests {
    use super::*;
    use crate::equiv::certify_f32_error_bound;
    use noble_ssa::ir::parse_ngraph;

    #[test]
    fn axiom_allowlist_accepts_only_none_or_propext() {
        assert!(validate_lean_axioms_output(
            "egg_p1_bridge",
            "'egg_p1_bridge' does not depend on any axioms\n"
        )
        .is_ok());
        assert!(validate_lean_axioms_output(
            "egg_p1_bridge",
            "'egg_p1_bridge' depends on axioms: [propext]\n"
        )
        .is_ok());

        for bad in [
            "'egg_p1_bridge' depends on axioms: [sorryAx]\n",
            "'egg_p1_bridge' depends on axioms: [propext, sorryAx]\n",
            "'egg_p1_bridge' depends on axioms: [fake]\n",
            "'egg_p1_bridge' depends on axioms: [fake, propext]\n",
            "'egg_p1_bridge' depends on axioms: [propext, Classical.choice]\n",
            "'egg_p1_bridge' depends on axioms: [propext, Quot.sound]\n",
            "",
        ] {
            let err = validate_lean_axioms_output("egg_p1_bridge", bad).unwrap_err();
            assert!(
                err.contains("E_LEAN_FORBIDDEN_AXIOM"),
                "expected E_LEAN_FORBIDDEN_AXIOM for `{bad}`, got `{err}`"
            );
        }
    }

    #[test]
    fn lean_435_rejects_wrong_proposition_and_forbidden_axioms() {
        let lean_bin = env_or(
            "NOBLE_LEAN",
            "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean",
        );
        if !Path::new(&lean_bin).exists() {
            return;
        }
        let pid = std::process::id();
        let tmp_dir = std::env::temp_dir().join(format!("noble-certify-unit-lean-{pid}"));
        std::fs::create_dir_all(&tmp_dir).unwrap();

        let src_expr = EggExpr::Add {
            left: Box::new(EggExpr::Var {
                name: "in_0".into(),
            }),
            right: Box::new(EggExpr::Var {
                name: "in_1".into(),
            }),
        };
        let dst_expr = EggExpr::Add {
            left: Box::new(EggExpr::Var {
                name: "in_1".into(),
            }),
            right: Box::new(EggExpr::Var {
                name: "in_0".into(),
            }),
        };
        let expected_prop = build_expected_lean_bridge_type(2, &src_expr, &dst_expr).unwrap();

        // 1. Valid proof passes!
        let valid = "theorem egg_p1_bridge (in_0 : BitVec 64) (in_1 : BitVec 64) : (in_0 + in_1) = (in_1 + in_0) :=\n  @BitVec.add_comm 64 in_0 in_1\n";
        let (_p, ax) =
            verify_lean_theorem_with_lean(&lean_bin, &tmp_dir, "valid", valid, &expected_prop)
                .unwrap();
        assert_eq!(ax, "'egg_p1_bridge' depends on axioms: [propext]");

        // 2. Hostile attack: `True := True.intro` -> E_LEAN_WRONG_PROPOSITION
        let hostile_true = "theorem egg_p1_bridge : True := True.intro\n";
        let err_true = verify_lean_theorem_with_lean(
            &lean_bin,
            &tmp_dir,
            "hostile_true",
            hostile_true,
            &expected_prop,
        )
        .unwrap_err();
        assert!(
            err_true.contains("E_LEAN_WRONG_PROPOSITION"),
            "expected E_LEAN_WRONG_PROPOSITION, got: {err_true}"
        );

        // 3. Hostile attack: wrong equality expression (`in_0 + in_1 = in_0 + in_1`) -> E_LEAN_WRONG_PROPOSITION
        let hostile_wrong_eq = "theorem egg_p1_bridge (in_0 : BitVec 64) (in_1 : BitVec 64) : (in_0 + in_1) = (in_0 + in_1) := rfl\n";
        let err_wrong_eq = verify_lean_theorem_with_lean(
            &lean_bin,
            &tmp_dir,
            "hostile_wrong_eq",
            hostile_wrong_eq,
            &expected_prop,
        )
        .unwrap_err();
        assert!(
            err_wrong_eq.contains("E_LEAN_WRONG_PROPOSITION"),
            "expected E_LEAN_WRONG_PROPOSITION, got: {err_wrong_eq}"
        );

        // 4. Hostile attack: custom `axiom fake` -> E_LEAN_FORBIDDEN_AXIOM
        let hostile_axiom = "axiom fake : ∀ (in_0 : BitVec 64) (in_1 : BitVec 64), (in_0 + in_1) = (in_1 + in_0)\ntheorem egg_p1_bridge (in_0 : BitVec 64) (in_1 : BitVec 64) : (in_0 + in_1) = (in_1 + in_0) := fake in_0 in_1\n";
        let err_axiom = verify_lean_theorem_with_lean(
            &lean_bin,
            &tmp_dir,
            "hostile_axiom",
            hostile_axiom,
            &expected_prop,
        )
        .unwrap_err();
        assert!(
            err_axiom.contains("E_LEAN_FORBIDDEN_AXIOM"),
            "expected E_LEAN_FORBIDDEN_AXIOM, got: {err_axiom}"
        );

        // 5. Hostile attack: `sorry` -> E_LEAN_FORBIDDEN_AXIOM
        let hostile_sorry = "theorem egg_p1_bridge (in_0 : BitVec 64) (in_1 : BitVec 64) : (in_0 + in_1) = (in_1 + in_0) := sorry\n";
        let err_sorry = verify_lean_theorem_with_lean(
            &lean_bin,
            &tmp_dir,
            "hostile_sorry",
            hostile_sorry,
            &expected_prop,
        )
        .unwrap_err();
        assert!(
            err_sorry.contains("E_LEAN_FORBIDDEN_AXIOM"),
            "expected E_LEAN_FORBIDDEN_AXIOM, got: {err_sorry}"
        );

        // 6. Hostile attack: `Classical.choice` -> E_LEAN_FORBIDDEN_AXIOM
        let hostile_choice = "theorem egg_p1_bridge (in_0 : BitVec 64) (in_1 : BitVec 64) : (in_0 + in_1) = (in_1 + in_0) :=\n  let _ : Unit := Classical.choice ⟨()⟩\n  @BitVec.add_comm 64 in_0 in_1\n";
        let err_choice = verify_lean_theorem_with_lean(
            &lean_bin,
            &tmp_dir,
            "hostile_choice",
            hostile_choice,
            &expected_prop,
        )
        .unwrap_err();
        assert!(
            err_choice.contains("E_LEAN_FORBIDDEN_AXIOM"),
            "expected E_LEAN_FORBIDDEN_AXIOM, got: {err_choice}"
        );

        // 7. Hostile attack: `#exit` directive bypass -> E_LEAN_FORBIDDEN_DIRECTIVE
        let hostile_exit = "theorem egg_p1_bridge : True := True.intro\n#exit\n";
        let err_exit = verify_lean_theorem_with_lean(
            &lean_bin,
            &tmp_dir,
            "hostile_exit",
            hostile_exit,
            &expected_prop,
        )
        .unwrap_err();
        assert!(
            err_exit.contains("E_LEAN_FORBIDDEN_DIRECTIVE"),
            "expected E_LEAN_FORBIDDEN_DIRECTIVE, got: {err_exit}"
        );

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn f32_cache_domain_and_cert_validation_rejects_mismatched_bounds() {
        let g = parse_ngraph(
            "ngraph-ir/0 ngraph-f32/0\nsubject authored-name sq\nslot input f32\n%0 = input 0\n%1 = f32.mul %0 %0\nout %1\n",
        )
        .unwrap();
        let (rel1, b1, d1) = build_f32_cache_domain(&g, -1.0, 1.0).unwrap();
        let (rel2, b2, d2) = build_f32_cache_domain(&g, -1e30, 1e30).unwrap();
        assert_ne!(d1, d2);

        let cert = certify_f32_error_bound(&g, Some(rel1.clone()), &b1).unwrap();
        let tmp_dir =
            std::env::temp_dir().join(format!("noble-certify-unit-f32-{}", std::process::id()));
        std::fs::create_dir_all(&tmp_dir).unwrap();
        let cert_path = tmp_dir.join("cert.json");
        std::fs::write(&cert_path, serde_json::to_string_pretty(&cert).unwrap()).unwrap();

        validate_cached_f32_cert_file(&cert_path, &g.source_blake3, &rel1, &b1).unwrap();
        assert!(validate_cached_f32_cert_file(&cert_path, &g.source_blake3, &rel2, &b2).is_err());

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }
}
