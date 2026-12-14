#![forbid(unsafe_code)]
//! Reflective safety-checker diagnostic (`pcc-safety-diagnose`).
//!
//! Evaluates `X86_64StoreWorldSafeDiag.explainStoreWorldSafe` against a supplied consumer Lean
//! module (`--consumer-lean <PATH>`) after compiling `.nssa` kernels with `noble-lower`.
//!
//! Diagnostic only: Lean's evaluator runs the checker; no proof is produced or checked.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use crate::resolve_noble_binary;
use crate::route_coverage::closure_of;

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
    let mut consumer_lean_opt: Option<PathBuf> = None;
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
            "--consumer-lean" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--consumer-lean requires a path".to_string())?;
                consumer_lean_opt = Some(PathBuf::from(val));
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
        return Err("usage: --lean-bin <lean> --olean-dir <dir> [--consumer-lean <file.lean>] <kernel.nssa>...".to_string());
    };
    if kernels.is_empty() && consumer_lean_opt.is_none() {
        return Err("usage: --lean-bin <lean> --olean-dir <dir> [--consumer-lean <file.lean>] <kernel.nssa>...".to_string());
    }

    let noble_lower = resolve_noble_binary(noble_lower_opt, repo_root, "noble-lower")?;

    if !lean_bin.is_file() {
        return Err(format!("missing binary {}", lean_bin.display()));
    }

    let proofs_dir = repo_root.join("verification").join("gpu-lower").join("proofs");
    let closure = closure_of(&proofs_dir, "X86_64RegAllocLinkedSem")?;
    for mod_name in &closure {
        let olean_path = olean_dir.join(format!("{mod_name}.olean"));
        if !olean_path.is_file() {
            return Err(format!(
                "{} has no {mod_name}.olean; build the X86_64RegAllocLinkedSem base closure first",
                olean_dir.display()
            ));
        }
    }

    let Some(consumer_lean) = consumer_lean_opt else {
        let _ = noble_lower;
        return Err(
            "E_LEGACY_VERIFIER_RETIRED: Option A reflective consumer Lean generation was archived on origin/legacy; pass --consumer-lean <PATH> to diagnose an existing consumer module directly"
                .to_string(),
        );
    };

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

    let result = run_diagnose_consumer_file(&lean_bin, &olean_dir, &proofs_dir, &consumer_lean, &tmp);

    let _ = fs::remove_dir_all(&tmp);
    result
}

fn run_diagnose_consumer_file(
    lean_bin: &Path,
    olean_dir: &Path,
    proofs_dir: &Path,
    consumer_lean: &Path,
    tmp: &Path,
) -> Result<(), String> {
    let lean_path_val = format!("{}:{}", olean_dir.display(), tmp.display());
    let diag_olean = tmp.join("X86_64StoreWorldSafeDiag.olean");
    let diag_lean = proofs_dir.join("X86_64StoreWorldSafeDiag.lean");
    let diag_build = Command::new(lean_bin)
        .arg("-R")
        .arg(proofs_dir)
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

    let src = fs::read_to_string(consumer_lean)
        .map_err(|e| format!("failed reading consumer module {}: {e}", consumer_lean.display()))?;
    let diag_src = build_diagnostic_lean_source(&src)
        .ok_or_else(|| "generated module has an unexpected shape; cannot diagnose".to_string())?;

    let diag_path = tmp.join("consumer.diag.lean");
    fs::write(&diag_path, diag_src)
        .map_err(|e| format!("failed writing {}: {e}", diag_path.display()))?;

    let run = Command::new(lean_bin)
        .arg(&diag_path)
        .env("LEAN_PATH", &lean_path_val)
        .output()
        .map_err(|e| format!("failed spawning lean diagnostic: {e}"))?;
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
    if run.status.success() {
        Ok(())
    } else {
        Err("diagnostic Lean evaluation exited non-zero".to_string())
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
