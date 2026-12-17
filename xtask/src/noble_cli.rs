#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use crate::util::{repo_root, run_status};

const SKILL_ALLOWLIST: [&str; 4] = [
    "noble-spec-authoring",
    "noble-nssa-synth",
    "noble-proof-scaling",
    "noble-boundary-audit",
];

fn usage() -> &'static str {
    "\
Usage: cargo xtask noble <command> [args...]

Thin turnkey CLI dispatcher for OnixResearch/noble-lang.
Multi-stage pipelines (build -> admit -> KVM -> cross-A/B checks) live in
typed Lattice Nickel DAGs under `workflows/*.ncl`.

Commands:
  check [cargo-test-args...]   Run `cargo test --locked --workspace` and `cargo xtask check-tcb-hygiene`
  verus [args...]              Run pinned Verus proof gate (`cargo xtask verify-verus`)
  synth-check [args...]        Invoke `target/release/noble-synth-check`
  verify [args...]             Invoke trusted `target/release/noble-pcc`
  lower [args...]              Invoke untrusted `target/release/noble-lower`
  pack [args...]               Pack/inspect/verify `.npkg` (default single-file verified container format) via `tools/noble-pack`
  verify-npkg [args...]        Verify a `.npkg` container via trusted `target/release/noble-witness-check verify-npkg`
  package [args...]            Invoke untrusted `target/release/noble-package`
  witness [args...]            Invoke `target/release/noble-witness-check`
  boundary-audit [args...]     Invoke trusted `target/release/noble-pcc boundary-audit`
  skill list                   List bundled AI agent skills (`skills/`)
  skill show <name>            Print a bundled skill's `SKILL.md` (closed allowlist)
  skill install --target <dir> [--skill <name>]
                               Install bundled skills safely into `<dir>/<skill>/SKILL.md`
  mcp [args...]                Run untrusted Noble MCP JSON-RPC 2.0 stdio server (`noble-tools mcp-server`)
  pull [args...]               Pull & verify `.npkg` candidates (default `--verify-mode npkg`) over Iroh QUIC via `tools/noble-iroh-store`
  pqc-silicon [args...]        Run CNSA 2.0 PQC Zen 5 PROT_NONE silicon parity (`cargo xtask pqc-silicon-run-all`)
  help                         Show this help message

Environment:
  CARGO_TARGET_DIR             Optional Cargo target directory (default: <repo>/target)
  NOBLE_TOOLCHAIN_DIR          Optional relocated Lean 4.35 + triple-kernel toolchain root (SHA-256 verified)
  NOBLE_BUN_BIN                Optional explicit Bun binary override (else resolved via PATH)
  NOBLE_CLANG_BIN              Optional explicit Clang binary override (else resolved via PATH)
  NOBLE_LEAN_BIN               Optional explicit Lean 4.35 binary override (else resolved via NOBLE_TOOLCHAIN_DIR/PATH)

Quick Start:
  nix develop
  cargo build --locked --release --workspace --bins
  cargo xtask noble check
  cargo xtask noble pack --help
  cargo xtask noble verify-npkg --help
  cargo xtask noble verify --help
  cargo xtask noble lower --help
"
}

fn target_dir(root: &Path) -> PathBuf {
    match env::var("CARGO_TARGET_DIR") {
        Ok(val) if !val.is_empty() => PathBuf::from(val),
        _ => root.join("target"),
    }
}

fn is_executable_file(path: &Path) -> bool {
    if !path.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::metadata(path)
            .map(|m| m.permissions().mode() & 0o111 != 0)
            .unwrap_or(false)
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn run_release_bin(
    root: &Path,
    bin_name: &str,
    prefix_args: &[&str],
    rest: &[String],
) -> Result<(), String> {
    let bin_path = target_dir(root).join("release").join(bin_name);
    if !is_executable_file(&bin_path) {
        return Err(format!(
            "release binary not found or not executable: {}\nBuild it first with: cargo build --locked --release --workspace --bins",
            bin_path.display()
        ));
    }
    let prog = bin_path.to_string_lossy().to_string();
    let mut all_args: Vec<&str> = Vec::with_capacity(prefix_args.len() + rest.len());
    all_args.extend_from_slice(prefix_args);
    for a in rest {
        all_args.push(a.as_str());
    }
    run_status(&prog, &all_args, None, &BTreeMap::new())
}

fn is_allowed_skill(candidate: &str) -> bool {
    SKILL_ALLOWLIST.contains(&candidate)
}

fn is_non_symlink_dir(path: &Path) -> bool {
    fs::symlink_metadata(path)
        .map(|m| !m.file_type().is_symlink() && m.is_dir())
        .unwrap_or(false)
}

fn is_non_symlink_file(path: &Path) -> bool {
    fs::symlink_metadata(path)
        .map(|m| !m.file_type().is_symlink() && m.is_file())
        .unwrap_or(false)
}

fn is_symlink(path: &Path) -> bool {
    fs::symlink_metadata(path)
        .map(|m| m.file_type().is_symlink())
        .unwrap_or(false)
}

fn path_exists_no_follow(path: &Path) -> bool {
    fs::symlink_metadata(path).is_ok()
}

fn skill_source_file(root: &Path, name: &str) -> Result<PathBuf, String> {
    let skills_root = root.join("skills");
    let skill_dir = skills_root.join(name);
    let skill_file = skill_dir.join("SKILL.md");
    if !is_non_symlink_dir(&skills_root)
        || !is_non_symlink_dir(&skill_dir)
        || !is_non_symlink_file(&skill_file)
    {
        return Err(format!(
            "bundled skill file missing or invalid (must be non-symlink regular file): skills/{name}/SKILL.md"
        ));
    }
    Ok(skill_file)
}

fn skill_frontmatter_description(skill_file: &Path) -> Result<String, String> {
    let content = fs::read_to_string(skill_file)
        .map_err(|e| format!("failed to read {}: {e}", skill_file.display()))?;
    let mut lines = content.lines();
    if lines.next() != Some("---") {
        return Ok(String::new());
    }
    for line in lines {
        if line == "---" {
            break;
        }
        if let Some(rest) = line.strip_prefix("description:") {
            return Ok(rest.trim_start_matches([' ', '\t']).to_string());
        }
    }
    Ok(String::new())
}

fn strip_trailing_slashes(raw: &str) -> &str {
    let mut s = raw;
    while s.len() > 1 && s.ends_with('/') {
        s = &s[..s.len() - 1];
    }
    s
}

fn check_no_symlink_ancestors(raw_target: &str, err_code: &str) -> Result<(), String> {
    let walk_path = if raw_target.starts_with('/') {
        raw_target.to_string()
    } else {
        let cwd = env::current_dir().map_err(|e| format!("failed to read cwd: {e}"))?;
        let phys_cwd = fs::canonicalize(&cwd).unwrap_or(cwd);
        format!("{}/{}", phys_cwd.display(), raw_target)
    };

    let mut cur = PathBuf::from("/");
    for comp in walk_path.split('/') {
        if comp.is_empty() || comp == "." {
            continue;
        }
        if comp == ".." {
            cur.pop();
            continue;
        }
        cur.push(comp);
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(format!(
                        "{err_code}: refusing to traverse or install into symlink ancestor '{}' (target '{raw_target}')",
                        cur.display()
                    ));
                }
                if !meta.is_dir() {
                    return Err(format!(
                        "ancestor path exists and is not a directory: '{}' (target '{raw_target}')",
                        cur.display()
                    ));
                }
            }
            Err(e) if e.kind() == ErrorKind::NotFound => {}
            Err(e) => {
                return Err(format!(
                    "failed to inspect ancestor '{}': {e}",
                    cur.display()
                ));
            }
        }
    }
    Ok(())
}

fn cmd_skill_list(root: &Path, args: &[String]) -> Result<(), String> {
    if !args.is_empty() {
        return Err("'noble skill list' takes no arguments".to_string());
    }
    for s in SKILL_ALLOWLIST {
        let skill_file = skill_source_file(root, s)?;
        let desc = skill_frontmatter_description(&skill_file)?;
        println!("{s:<24} {desc}");
    }
    Ok(())
}

fn cmd_skill_show(root: &Path, args: &[String]) -> Result<(), String> {
    if args.len() != 1 {
        return Err("usage: cargo xtask noble skill show <name>".to_string());
    }
    let name = args[0].as_str();
    if !is_allowed_skill(name) {
        return Err(format!(
            "unknown skill '{name}'. Allowed: {}",
            SKILL_ALLOWLIST.join(" ")
        ));
    }
    let skill_file = skill_source_file(root, name)?;
    let content = fs::read_to_string(&skill_file)
        .map_err(|e| format!("failed to read {}: {e}", skill_file.display()))?;
    print!("{content}");
    Ok(())
}

fn cmd_skill_install(root: &Path, args: &[String]) -> Result<(), String> {
    let mut target_dir_arg = String::new();
    let mut selected_skills: Vec<String> = Vec::new();

    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--target" {
            let val = args
                .get(i + 1)
                .ok_or_else(|| "--target requires a directory argument".to_string())?;
            target_dir_arg = val.clone();
            i += 2;
        } else if let Some(val) = arg.strip_prefix("--target=") {
            target_dir_arg = val.to_string();
            i += 1;
        } else if arg == "--skill" {
            let val = args
                .get(i + 1)
                .ok_or_else(|| "--skill requires a skill name argument".to_string())?;
            if !is_allowed_skill(val) {
                return Err(format!(
                    "unknown skill '{val}'. Allowed: {}",
                    SKILL_ALLOWLIST.join(" ")
                ));
            }
            selected_skills.push(val.clone());
            i += 2;
        } else if let Some(sname) = arg.strip_prefix("--skill=") {
            if !is_allowed_skill(sname) {
                return Err(format!(
                    "unknown skill '{sname}'. Allowed: {}",
                    SKILL_ALLOWLIST.join(" ")
                ));
            }
            selected_skills.push(sname.to_string());
            i += 1;
        } else {
            return Err(format!(
                "unknown argument for 'noble skill install': {arg}\nUsage: cargo xtask noble skill install --target <dir> [--skill <name>]"
            ));
        }
    }

    if target_dir_arg.is_empty() {
        return Err(
            "usage: cargo xtask noble skill install --target <dir> [--skill <name>]".to_string(),
        );
    }

    let target_clean_str = strip_trailing_slashes(&target_dir_arg);
    if target_clean_str.starts_with('-') {
        return Err(format!(
            "E_SKILL_INVALID_TARGET: refusing option-like target path '{target_dir_arg}' (prefix with './' for a literal relative directory)"
        ));
    }

    check_no_symlink_ancestors(target_clean_str, "E_SKILL_SYMLINK_TARGET")?;

    let target_clean = Path::new(target_clean_str);
    if is_symlink(target_clean) {
        return Err(format!(
            "E_SKILL_SYMLINK_TARGET: refusing to install into symlink target '{target_dir_arg}'"
        ));
    }
    if path_exists_no_follow(target_clean) && !is_non_symlink_dir(target_clean) {
        return Err(format!(
            "target path exists and is not a directory: '{target_dir_arg}'"
        ));
    }

    if selected_skills.is_empty() {
        selected_skills = SKILL_ALLOWLIST.iter().map(|s| (*s).to_string()).collect();
    }

    // Fail-closed preflight across ALL selected skills before mutating the target tree.
    let mut plan: Vec<(String, PathBuf, PathBuf, PathBuf)> = Vec::with_capacity(selected_skills.len());
    for s in &selected_skills {
        let src_file = skill_source_file(root, s)?;
        let dest_dir = target_clean.join(s);
        let dest_file = dest_dir.join("SKILL.md");
        if is_symlink(&dest_dir) {
            return Err(format!(
                "E_SKILL_SYMLINK_TARGET: refusing to install into symlink directory '{}'",
                dest_dir.display()
            ));
        }
        if path_exists_no_follow(&dest_dir) && !is_non_symlink_dir(&dest_dir) {
            return Err(format!(
                "destination path exists and is not a directory: '{}'",
                dest_dir.display()
            ));
        }
        if is_symlink(&dest_file) {
            return Err(format!(
                "E_SKILL_SYMLINK_TARGET: refusing to overwrite symlink file '{}'",
                dest_file.display()
            ));
        }
        if path_exists_no_follow(&dest_file) && !is_non_symlink_file(&dest_file) {
            return Err(format!(
                "destination file exists and is not a regular file: '{}'",
                dest_file.display()
            ));
        }
        plan.push((s.clone(), src_file, dest_dir, dest_file));
    }

    fs::create_dir_all(target_clean)
        .map_err(|e| format!("failed to create target dir '{}': {e}", target_clean.display()))?;
    if !is_non_symlink_dir(target_clean) {
        return Err(format!(
            "E_SKILL_SYMLINK_TARGET: target directory invalid after creation: '{target_dir_arg}'"
        ));
    }

    for (s, src_file, dest_dir, dest_file) in plan {
        fs::create_dir_all(&dest_dir)
            .map_err(|e| format!("failed to create '{}': {e}", dest_dir.display()))?;
        if !is_non_symlink_dir(&dest_dir) {
            return Err(format!(
                "E_SKILL_SYMLINK_TARGET: destination skill dir invalid: '{}'",
                dest_dir.display()
            ));
        }
        if is_symlink(&dest_file) {
            return Err(format!(
                "E_SKILL_SYMLINK_TARGET: refusing to overwrite symlink file '{}'",
                dest_file.display()
            ));
        }
        let bytes = fs::read(&src_file)
            .map_err(|e| format!("failed to read '{}': {e}", src_file.display()))?;
        fs::write(&dest_file, bytes)
            .map_err(|e| format!("failed to write '{}': {e}", dest_file.display()))?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&dest_file, fs::Permissions::from_mode(0o644))
                .map_err(|e| format!("failed to chmod '{}': {e}", dest_file.display()))?;
        }
        println!("installed {s} -> {}", dest_file.display());
    }
    Ok(())
}

fn cmd_skill(root: &Path, args: &[String]) -> Result<(), String> {
    let Some((sub, rest)) = args.split_first() else {
        return Err("usage: cargo xtask noble skill <list|show <name>|install --target <dir>>".to_string());
    };
    match sub.as_str() {
        "list" => cmd_skill_list(root, rest),
        "show" => cmd_skill_show(root, rest),
        "install" => cmd_skill_install(root, rest),
        other => Err(format!(
            "unknown 'noble skill' subcommand '{other}' (expected list, show, or install)"
        )),
    }
}

fn cmd_pack(root: &Path, args: &[String]) -> Result<(), String> {
    let tdir = target_dir(root);
    let candidates = [
        tdir.join("release/noble-pack"),
        root.join("tools/noble-pack/target/release/noble-pack"),
        tdir.join("noble-pack/release/noble-pack"),
    ];
    let str_args: Vec<&str> = args.iter().map(String::as_str).collect();
    for cand in &candidates {
        if is_executable_file(cand) {
            let prog = cand.to_string_lossy().to_string();
            return run_status(&prog, &str_args, None, &BTreeMap::new());
        }
    }
    let manifest = root.join("tools/noble-pack/Cargo.toml");
    let manifest_str = manifest.to_string_lossy().to_string();
    let mut cargo_args = vec![
        "run",
        "--offline",
        "--release",
        "--manifest-path",
        &manifest_str,
        "--",
    ];
    cargo_args.extend_from_slice(&str_args);
    run_status("cargo", &cargo_args, None, &BTreeMap::new())
}

fn cmd_pull(root: &Path, args: &[String]) -> Result<(), String> {
    let mut out_dir: Option<String> = None;
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--out-dir" {
            if let Some(val) = args.get(i + 1) {
                out_dir = Some(val.clone());
            }
            i += 2;
        } else if let Some(val) = arg.strip_prefix("--out-dir=") {
            out_dir = Some(val.to_string());
            i += 1;
        } else {
            i += 1;
        }
    }

    if let Some(raw_out) = out_dir.filter(|s| !s.is_empty()) {
        let out_clean_str = strip_trailing_slashes(&raw_out);
        if out_clean_str.starts_with('-') {
            return Err(format!(
                "E_PULL_INVALID_OUT_DIR: refusing option-like --out-dir path '{raw_out}' (prefix with './' for a literal relative directory)"
            ));
        }
        check_no_symlink_ancestors(out_clean_str, "E_PULL_SYMLINK_OUT_DIR")?;
        let out_clean = Path::new(out_clean_str);
        if is_symlink(out_clean) {
            return Err(format!(
                "E_PULL_SYMLINK_OUT_DIR: refusing to pull into symlink directory '{raw_out}'"
            ));
        }
        if path_exists_no_follow(out_clean) && !is_non_symlink_dir(out_clean) {
            return Err(format!(
                "--out-dir exists and is not a directory: '{raw_out}'"
            ));
        }
        fs::create_dir_all(out_clean)
            .map_err(|e| format!("failed to create --out-dir '{}': {e}", out_clean.display()))?;
    }

    let tdir = target_dir(root);
    let candidates = [
        tdir.join("release/noble-iroh-store"),
        root.join("tools/noble-iroh-store/target/release/noble-iroh-store"),
    ];
    let mut pull_args = vec!["pull"];
    for a in args {
        pull_args.push(a.as_str());
    }
    for cand in &candidates {
        if is_executable_file(cand) {
            let prog = cand.to_string_lossy().to_string();
            return run_status(&prog, &pull_args, None, &BTreeMap::new());
        }
    }
    let manifest = root.join("tools/noble-iroh-store/Cargo.toml");
    let manifest_str = manifest.to_string_lossy().to_string();
    let mut cargo_args = vec![
        "run",
        "--offline",
        "--manifest-path",
        &manifest_str,
        "--",
    ];
    cargo_args.extend_from_slice(&pull_args);
    run_status("cargo", &cargo_args, None, &BTreeMap::new())
}

pub fn run(args: &[String]) -> Result<(), String> {
    let Some((cmd, rest)) = args.split_first() else {
        print!("{}", usage());
        return Ok(());
    };
    let root = repo_root()?;

    match cmd.as_str() {
        "help" | "--help" | "-h" => {
            print!("{}", usage());
            Ok(())
        }
        "check" => {
            let mut test_args = vec!["test", "--locked", "--workspace"];
            for a in rest {
                test_args.push(a.as_str());
            }
            run_status("cargo", &test_args, Some(&root), &BTreeMap::new())?;
            crate::hygiene::run_check_tcb_hygiene(&[])
        }
        "verus" => crate::verify_verus::run(rest),
        "synth-check" => run_release_bin(&root, "noble-synth-check", &[], rest),
        "verify" => run_release_bin(&root, "noble-pcc", &[], rest),
        "lower" => run_release_bin(&root, "noble-lower", &[], rest),
        "pack" => cmd_pack(&root, rest),
        "verify-npkg" => run_release_bin(&root, "noble-witness-check", &["verify-npkg"], rest),
        "package" => run_release_bin(&root, "noble-package", &[], rest),
        "witness" => run_release_bin(&root, "noble-witness-check", &[], rest),
        "boundary-audit" => run_release_bin(&root, "noble-pcc", &["boundary-audit"], rest),
        "skill" => cmd_skill(&root, rest),
        "mcp" => run_release_bin(&root, "noble-tools", &["mcp-server"], rest),
        "pull" => cmd_pull(&root, rest),
        "pqc-silicon" => crate::pqc_silicon::run_all(rest),
        other => Err(format!(
            "unknown subcommand '{other}'\nRun 'cargo xtask noble help' for available commands."
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::TempDirGuard;

    #[test]
    fn skill_allowlist_has_valid_frontmatter() {
        let root = repo_root().expect("repo root");
        for name in SKILL_ALLOWLIST {
            let path = skill_source_file(&root, name).expect("bundled skill must exist");
            let desc = skill_frontmatter_description(&path).expect("read frontmatter");
            assert!(
                !desc.is_empty(),
                "expected non-empty frontmatter description for {name}"
            );
        }
    }

    #[test]
    fn skill_install_writes_skills_and_rejects_option_and_symlink_targets() {
        let root = repo_root().expect("repo root");
        let tmp = TempDirGuard::new("xtask-noble-skill-test").expect("temp dir");
        let dest = tmp.path().join("installed");
        let dest_str = dest.to_string_lossy().to_string();

        cmd_skill_install(
            &root,
            &[
                "--target".to_string(),
                dest_str,
                "--skill".to_string(),
                "noble-nssa-synth".to_string(),
            ],
        )
        .expect("skill install should succeed");
        assert!(dest.join("noble-nssa-synth/SKILL.md").is_file());

        let opt_err = cmd_skill_install(&root, &["--target".to_string(), "-bad".to_string()])
            .expect_err("option-like target must fail");
        assert!(opt_err.contains("E_SKILL_INVALID_TARGET"));

        #[cfg(unix)]
        {
            let real_dir = tmp.path().join("real");
            fs::create_dir_all(&real_dir).expect("mkdir real");
            let link_dir = tmp.path().join("link");
            std::os::unix::fs::symlink(&real_dir, &link_dir).expect("symlink");
            let sym_err = cmd_skill_install(
                &root,
                &[
                    "--target".to_string(),
                    link_dir.to_string_lossy().to_string(),
                ],
            )
            .expect_err("symlink target must fail");
            assert!(sym_err.contains("E_SKILL_SYMLINK_TARGET"));
        }
    }
}
