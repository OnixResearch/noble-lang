#![forbid(unsafe_code)]
//! Reflective safety-checker diagnostic (`pcc-safety-diagnose`).
//!
//! Direct Rust port of `scripts/pcc-safety-diagnose.mjs`.
//! Compiles each `.nssa` kernel with `--canonical-linked-pcc`, asks `noble-pcc-legacy`
//! to emit its consumer Lean module, and evaluates `X86_64StoreWorldSafeDiag.explainStoreWorldSafe`
//! when rejected to pinpoint the first unjustified statement.
//!
//! Diagnostic only: Lean's evaluator runs the checker; no proof is produced or checked.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use crate::resolve_noble_binary;
use crate::route_coverage::closure_of;

fn blake3_hex_file(path: &Path) -> Result<String, String> {
    let bytes =
        fs::read(path).map_err(|e| format!("failed reading {}: {e}", path.display()))?;
    Ok(blake3::hash(&bytes).to_hex().to_string())
}

fn find_namespace_and_cut(src: &str) -> Option<(String, usize)> {
    let mut ns: Option<String> = None;
    let mut cut: Option<usize> = None;
    let mut byte_offset = 0usize;
    for line in src.split_inclusive('\n') {
        let stripped = line.trim_end_matches(['\r', '\n']);
        if ns.is_none() {
            if let Some(rest) = stripped.strip_prefix("namespace ") {
                let ident: String = rest
                    .chars()
                    .take_while(|c| !c.is_whitespace())
                    .collect();
                if !ident.is_empty() {
                    ns = Some(ident);
                }
            }
        }
        if cut.is_none()
            && (stripped.starts_with("theorem ") || stripped.starts_with("private theorem "))
        {
            cut = Some(byte_offset);
        }
        byte_offset += line.len();
    }
    match (ns, cut) {
        (Some(n), Some(c)) => Some((n, c)),
        _ => None,
    }
}

/// Build the `#eval` diagnostic Lean source from a generated consumer module.
pub fn build_diagnostic_lean_source(consumer_src: &str) -> Option<String> {
    let (ns, cut) = find_namespace_and_cut(consumer_src)?;
    let prefix = &consumer_src[..cut];
    Some(format!(
        "import X86_64StoreWorldSafeDiag\n{prefix}\n\
         #eval IO.println (X86_64StoreWorldSafeDiag.explainStoreWorldSafe raProg \
         (raCalleesClosed.map RALinkedCallee.toLinkEntry) raEntryPre raSWPreMap)\n\
         end {ns}\n"
    ))
}

/// Execute `noble-ci-gates pcc-safety-diagnose`.
pub fn run_pcc_safety_diagnose_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    let mut lean_bin: Option<PathBuf> = None;
    let mut olean_dir: Option<PathBuf> = None;
    let mut noble_lower_opt: Option<PathBuf> = None;
    let mut noble_pcc_legacy_opt: Option<PathBuf> = None;
    let mut kernels: Vec<String> = Vec::new();

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--lean-bin" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--lean-bin requires a path".to_string())?;
                lean_bin = Some(PathBuf::from(val));
                i += 2;
            }
            "--olean-dir" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--olean-dir requires a path".to_string())?;
                olean_dir = Some(PathBuf::from(val));
                i += 2;
            }
            "--noble-lower" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--noble-lower requires a path".to_string())?;
                noble_lower_opt = Some(PathBuf::from(val));
                i += 2;
            }
            "--noble-pcc-legacy" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--noble-pcc-legacy requires a path".to_string())?;
                noble_pcc_legacy_opt = Some(PathBuf::from(val));
                i += 2;
            }
            other if other.starts_with("--") => {
                return Err(format!("unknown argument `{other}`"));
            }
            pos => {
                kernels.push(pos.to_string());
                i += 1;
            }
        }
    }

    let (Some(lean_bin), Some(olean_dir)) = (lean_bin, olean_dir) else {
        return Err("usage: --lean-bin <lean> --olean-dir <dir> <kernel.nssa>...".to_string());
    };
    if kernels.is_empty() {
        return Err("usage: --lean-bin <lean> --olean-dir <dir> <kernel.nssa>...".to_string());
    }

    let noble_lower = resolve_noble_binary(noble_lower_opt, repo_root, "noble-lower")?;
    let noble_pcc_legacy =
        resolve_noble_binary(noble_pcc_legacy_opt, repo_root, "noble-pcc-legacy")?;

    if !lean_bin.is_file() {
        return Err(format!("missing binary {}", lean_bin.display()));
    }

    let proofs_dir = repo_root.join("verification").join("gpu-lower").join("proofs");
    let closure = closure_of(&proofs_dir, "X86_64RegAllocLinkedSem")?;
    let mut pin_parts = Vec::with_capacity(closure.len());
    for mod_name in &closure {
        let olean_path = olean_dir.join(format!("{mod_name}.olean"));
        if !olean_path.is_file() {
            return Err(format!(
                "{} has no {mod_name}.olean; build the base closure with `noble-ci-gates route-coverage` first",
                olean_dir.display()
            ));
        }
        let hash = blake3_hex_file(&olean_path)?;
        pin_parts.push(format!("{mod_name}={hash}"));
    }
    let pins_csv = pin_parts.join(",");

    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp = std::env::temp_dir().join(format!(
        "pcc-safety-diagnose-{}-{nonce}",
        std::process::id()
    ));
    fs::create_dir_all(&tmp)
        .map_err(|e| format!("failed creating temp dir {}: {e}", tmp.display()))?;

    let cfg = DiagnoseConfig {
        lean_bin: &lean_bin,
        olean_dir: &olean_dir,
        proofs_dir: &proofs_dir,
        noble_lower: &noble_lower,
        noble_pcc_legacy: &noble_pcc_legacy,
        pins_csv: &pins_csv,
        kernels: &kernels,
        tmp: &tmp,
    };
    let result = run_diagnose_inner(&cfg);

    let _ = fs::remove_dir_all(&tmp);
    result
}

struct DiagnoseConfig<'a> {
    lean_bin: &'a Path,
    olean_dir: &'a Path,
    proofs_dir: &'a Path,
    noble_lower: &'a Path,
    noble_pcc_legacy: &'a Path,
    pins_csv: &'a str,
    kernels: &'a [String],
    tmp: &'a Path,
}

fn run_diagnose_inner(cfg: &DiagnoseConfig<'_>) -> Result<(), String> {
    let lean_path_val = format!("{}:{}", cfg.olean_dir.display(), cfg.tmp.display());
    let diag_olean = cfg.tmp.join("X86_64StoreWorldSafeDiag.olean");
    let diag_lean = cfg.proofs_dir.join("X86_64StoreWorldSafeDiag.lean");
    let diag_build = Command::new(cfg.lean_bin)
        .arg("-R")
        .arg(cfg.proofs_dir)
        .arg("-o")
        .arg(&diag_olean)
        .arg(&diag_lean)
        .env("LEAN_PATH", &lean_path_val)
        .output()
        .map_err(|e| format!("failed spawning lean for X86_64StoreWorldSafeDiag: {e}"))?;
    if !diag_build.status.success() {
        return Err(format!(
            "could not build X86_64StoreWorldSafeDiag:\n{}\n{}",
            String::from_utf8_lossy(&diag_build.stdout),
            String::from_utf8_lossy(&diag_build.stderr)
        ));
    }

    let mut any_rejected = false;
    for kernel in cfg.kernels {
        let stem = Path::new(kernel)
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("kernel");
        let elf = cfg.tmp.join(format!("{stem}.so"));
        let map = cfg.tmp.join(format!("{stem}.alloc-map.json"));
        let consumer = cfg.tmp.join(format!("{stem}.consumer.lean"));
        println!("== {kernel}");

        let comp = Command::new(cfg.noble_lower)
            .args([
                "compile-store-world-regalloc",
                "--ssa",
                kernel,
                "--canonical-linked-pcc",
            ])
            .arg("--out-elf")
            .arg(&elf)
            .arg("--out-alloc-map")
            .arg(&map)
            .output()
            .map_err(|e| format!("failed spawning noble-lower for {kernel}: {e}"))?;
        let comp_stdout = String::from_utf8_lossy(&comp.stdout);
        let comp_json: Option<serde_json::Value> = serde_json::from_str(&comp_stdout).ok();
        let comp_ok = comp.status.success()
            && comp_json
                .as_ref()
                .and_then(|v| v.get("status"))
                .and_then(serde_json::Value::as_str)
                == Some("ok");
        if !comp_ok {
            let code = comp_json
                .as_ref()
                .and_then(|v| v.get("code").or_else(|| v.get("error_code")))
                .and_then(serde_json::Value::as_str)
                .unwrap_or("error");
            let err = comp_json
                .as_ref()
                .and_then(|v| v.get("error"))
                .and_then(serde_json::Value::as_str)
                .unwrap_or("");
            println!("   not compiled: {code} {err}");
            continue;
        }

        let ver = Command::new(cfg.noble_pcc_legacy)
            .args(["verify-store-world-regalloc-pcc", "--ssa", kernel])
            .arg("--elf")
            .arg(&elf)
            .arg("--alloc-map")
            .arg(&map)
            .arg("--out-lean")
            .arg(&consumer)
            .arg("--proof-dir")
            .arg(cfg.proofs_dir)
            .arg("--lean-bin")
            .arg(cfg.lean_bin)
            .arg("--olean-dir")
            .arg(cfg.olean_dir)
            .args([
                "--timeout-ms",
                "900000",
                "--allow-unpinned-lean",
                "--allow-unpinned-base-cache",
                "--expected-olean-blake3",
                cfg.pins_csv,
            ])
            .output()
            .map_err(|e| format!("failed spawning noble-pcc-legacy for {kernel}: {e}"))?;
        let ver_stdout = String::from_utf8_lossy(&ver.stdout);
        let ver_json: Option<serde_json::Value> = serde_json::from_str(&ver_stdout).ok();
        if ver_json
            .as_ref()
            .and_then(|v| v.get("status"))
            .and_then(serde_json::Value::as_str)
            == Some("verified")
        {
            println!("   verified: nothing to diagnose");
            continue;
        }

        any_rejected = true;
        let err_code = ver_json
            .as_ref()
            .and_then(|v| v.get("error_code"))
            .and_then(serde_json::Value::as_str)
            .unwrap_or("no receipt");
        let err_first = ver_json
            .as_ref()
            .and_then(|v| v.get("error"))
            .and_then(serde_json::Value::as_str)
            .unwrap_or("")
            .split('\n')
            .next()
            .unwrap_or("");
        println!("   verifier: {err_code} {err_first}");

        if !consumer.is_file() {
            println!("   rejected before any Lean module was generated; the message above is the whole story");
            continue;
        }

        let src = fs::read_to_string(&consumer)
            .map_err(|e| format!("failed reading consumer module {}: {e}", consumer.display()))?;
        let Some(diag_src) = build_diagnostic_lean_source(&src) else {
            println!("   generated module has an unexpected shape; cannot diagnose");
            continue;
        };

        let diag_path = cfg.tmp.join(format!("{stem}.diag.lean"));
        fs::write(&diag_path, diag_src)
            .map_err(|e| format!("failed writing {}: {e}", diag_path.display()))?;

        let run = Command::new(cfg.lean_bin)
            .arg(&diag_path)
            .env("LEAN_PATH", &lean_path_val)
            .output()
            .map_err(|e| format!("failed spawning lean diagnostic for {kernel}: {e}"))?;
        let run_stdout = String::from_utf8_lossy(&run.stdout);
        let run_stderr = String::from_utf8_lossy(&run.stderr);
        let raw_text = if !run_stdout.is_empty() {
            run_stdout.as_ref()
        } else {
            run_stderr.as_ref()
        };
        let cleaned = raw_text
            .trim()
            .replace("X86_64StoreWorldSem.SWAbsVal.", "")
            .replace("X86_64StoreWorldSem.SWAbsFact.", "");
        for line in cleaned.split('\n') {
            println!("   {line}");
        }
    }

    if any_rejected {
        Err("one or more kernels were rejected by the reflective safety checker".to_string())
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builds_diagnostic_lean_source_from_consumer_module() {
        let consumer = "import X86_64RegAllocLinkedSem\nnamespace FooBar\ndef raProg := ()\nprivate theorem main_thm : True := trivial\nend FooBar\n";
        let diag = build_diagnostic_lean_source(consumer).expect("must extract namespace and cut");
        assert!(diag.starts_with("import X86_64StoreWorldSafeDiag\n"));
        assert!(diag.contains("def raProg := ()"));
        assert!(!diag.contains("private theorem main_thm"));
        assert!(diag.contains("X86_64StoreWorldSafeDiag.explainStoreWorldSafe"));
        assert!(diag.ends_with("end FooBar\n"));
    }

    #[test]
    fn rejects_malformed_consumer_module_shape() {
        assert!(build_diagnostic_lean_source("def x := 1\n").is_none());
    }
}
