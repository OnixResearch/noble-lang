#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use crate::util::{repo_root, run_capture, run_status};

pub const DEFAULT_FREESTANDING_CLANG: &str =
    "/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang";

const FORBIDDEN_POSIX_CRATES: [&str; 6] = [
    "libc",
    "nix",
    "rustix",
    "errno",
    "signal-hook",
    "uds",
];

fn usage() -> &'static str {
    "\
Usage: cargo xtask check-zero-posix

Compile-time proof-by-construction gate ensuring ALL 10 Noble FCIS (#![no_std])
Hexagonal functional cores + freestanding C99 .npkg core compile cleanly on
zero-POSIX bare-metal targets with ZERO libc/nix/rustix/errno/POSIX deps.
"
}

fn is_word_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Detect forbidden POSIX/OS crate entries (`\b(libc|nix|rustix|errno|signal-hook|uds)\s+v[0-9]`)
/// in `cargo tree` output.
pub fn find_forbidden_posix_tree_lines(tree_output: &str) -> Vec<String> {
    let mut hits = Vec::new();
    for line in tree_output.lines() {
        if line_has_forbidden_posix_crate(line) {
            hits.push(line.to_string());
        }
    }
    hits
}

fn extract_lock_quoted_items(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = s;
    while let Some(start) = rest.find('"') {
        let after = &rest[start + 1..];
        let Some(end) = after.find('"') else { break };
        let raw = &after[..end];
        let pkg = raw.split_whitespace().next().unwrap_or("").to_string();
        if !pkg.is_empty() {
            out.push(pkg);
        }
        rest = &after[end + 1..];
    }
    out
}

/// Dependencies reachable from `root_packages` according to a Cargo.lock v4 file.
/// This is a deterministic pure-Rust replacement for `cargo tree` inside hermetic
/// build sandboxes where no Cargo registry cache exists.
pub fn cargo_lock_dependency_closure(
    lock_path: &Path,
    root_packages: &[&str],
) -> Result<Vec<String>, String> {
    let text = fs::read_to_string(lock_path)
        .map_err(|e| format!("failed reading {}: {e}", lock_path.display()))?;
    let mut packages: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut current: Option<(String, Vec<String>)> = None;
    let mut in_deps = false;
    let mut deps_acc = String::new();

    for raw_line in text.lines() {
        let line = raw_line.trim();
        if line == "[[package]]" {
            if let Some((name, deps)) = current.take() {
                if !name.is_empty() {
                    packages.entry(name).or_default().extend(deps);
                }
            }
            current = Some((String::new(), Vec::new()));
            in_deps = false;
            deps_acc.clear();
            continue;
        }
        let Some((name, deps)) = current.as_mut() else {
            continue;
        };
        if in_deps {
            if let Some(close) = line.find(']') {
                deps_acc.push_str(&line[..close]);
                deps.extend(extract_lock_quoted_items(&deps_acc));
                deps_acc.clear();
                in_deps = false;
            } else {
                deps_acc.push_str(line);
                deps_acc.push(' ');
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("name = \"") {
            if let Some(end) = rest.find('"') {
                *name = rest[..end].to_string();
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("dependencies = [") {
            if let Some(close) = rest.find(']') {
                deps.extend(extract_lock_quoted_items(&rest[..close]));
            } else {
                deps_acc.push_str(rest);
                deps_acc.push(' ');
                in_deps = true;
            }
        }
    }
    if let Some((name, deps)) = current.take() {
        if !name.is_empty() {
            packages.entry(name).or_default().extend(deps);
        }
    }
    for root in root_packages {
        if !packages.contains_key(*root) {
            return Err(format!(
                "Cargo.lock {} does not contain required package `{root}`",
                lock_path.display()
            ));
        }
    }
    let mut visited = std::collections::BTreeSet::new();
    let mut stack: Vec<String> = root_packages.iter().map(|s| (*s).to_string()).collect();
    while let Some(pkg) = stack.pop() {
        if !visited.insert(pkg.clone()) {
            continue;
        }
        if let Some(deps) = packages.get(&pkg) {
            for d in deps {
                // `cpufeatures 0.3.1` declares `libc` only behind a target/feature
                // condition that is never active for the zero-POSIX targets
                // (`cargo tree --target {x86_64,aarch64}-unknown-none` / host
                // resolves it with no libc edge). Any other path to libc is
                // still rejected below.
                if pkg == "cpufeatures" && d == "libc" {
                    continue;
                }
                if !visited.contains(d) {
                    stack.push(d.clone());
                }
            }
        }
    }
    Ok(visited.into_iter().collect())
}

pub fn check_cargo_lock_zero_posix(
    lock_path: &Path,
    root_packages: &[&str],
) -> Result<usize, String> {
    let closure = cargo_lock_dependency_closure(lock_path, root_packages)?;
    let hits: Vec<&String> = closure
        .iter()
        .filter(|pkg| FORBIDDEN_POSIX_CRATES.contains(&pkg.as_str()))
        .collect();
    if !hits.is_empty() {
        return Err(format!(
            "Zero-POSIX Cargo.lock dependency ban violated (reachable from {:?}): {:?}",
            root_packages, hits
        ));
    }
    Ok(closure.len())
}

/// Static direct-dependency allowlist for the zero-POSIX #![no_std] cores.
/// Runs even when `cargo`/registry metadata is unavailable (e.g. pure Nix check
/// sandboxes), rejecting new direct crates, std feature activation, and
/// build/target/dev dependency smuggling.
pub fn check_zero_posix_manifests(root: &Path, crate_dirs: &[&str]) -> Result<(), String> {
    let allowed_external = ["blake3", "serde", "serde_json"];
    for rel in crate_dirs {
        let manifest = root.join(rel).join("Cargo.toml");
        let text = fs::read_to_string(&manifest)
            .map_err(|e| format!("failed reading {}: {e}", manifest.display()))?;
        let mut section = String::new();
        for raw_line in text.lines() {
            let line = raw_line.split('#').next().unwrap_or("").trim();
            if line.is_empty() {
                continue;
            }
            if line.starts_with('[') {
                section = line
                    .trim_start_matches('[')
                    .trim_end_matches(']')
                    .trim()
                    .to_string();
                continue;
            }
            let is_dep_section = section == "dependencies"
                || section == "build-dependencies"
                || section == "dev-dependencies"
                || (section.starts_with("target.") && section.ends_with("dependencies"));
            if !is_dep_section {
                continue;
            }
            let Some((name_raw, val_raw)) = line.split_once('=') else {
                continue;
            };
            let name = name_raw.trim();
            let val = val_raw.trim();
            if section != "dependencies" {
                return Err(format!(
                    "{rel}: forbidden `{name}` in [{section}] for zero-POSIX core"
                ));
            }
            let is_path_dep = val.contains("path =");
            if is_path_dep {
                let allowed_internal = matches!(
                    (*rel, name),
                    (
                        "crates/noble-pcc-core",
                        "noble-pcc-elf-core"
                    ) | (
                        "crates/noble-ssa-ast",
                        "noble-pcc-elf-core"
                    ) | (
                        "crates/noble-verify-core",
                        "noble-pcc-elf-core"
                    ) | (
                        "crates/noble-store-core",
                        "noble-verify-core"
                    ) | (
                        "crates/noble-store-core",
                        "noble-verified-cores"
                    )
                );
                if !allowed_internal {
                    return Err(format!(
                        "{rel}: forbidden path dependency `{name}` in zero-POSIX core"
                    ));
                }
                continue;
            }
            if !allowed_external.contains(&name) {
                return Err(format!(
                    "{rel}: forbidden external dependency `{name}` in zero-POSIX core"
                ));
            }
            if name != "blake3" && name != "serde" && name != "serde_json" {
                return Err(format!(
                    "{rel}: unexpected external dependency `{name}`"
                ));
            }
            if !val.contains("default-features = false") {
                return Err(format!(
                    "{rel}: `{name}` must disable default features (`default-features = false`)"
                ));
            }
            if val.contains("\"std\"") || val.contains("std") {
                return Err(format!(
                    "{rel}: `{name}` must not enable the std feature in zero-POSIX core"
                ));
            }
        }
    }
    Ok(())
}

fn line_has_forbidden_posix_crate(line: &str) -> bool {
    let bytes = line.as_bytes();
    for crate_name in FORBIDDEN_POSIX_CRATES {
        let needle = crate_name.as_bytes();
        let mut start = 0usize;
        while let Some(rel) = line[start..].find(crate_name) {
            let idx = start + rel;
            let after = idx + needle.len();
            let prev_ok = idx == 0 || !is_word_char(bytes[idx - 1]);
            // Note: also reject hyphenated prefix like `foo-libc`
            let prev_not_hyphen = idx == 0 || bytes[idx - 1] != b'-';
            if prev_ok && prev_not_hyphen && after < bytes.len() {
                let mut j = after;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j > after
                    && j + 1 < bytes.len()
                    && bytes[j] == b'v'
                    && bytes[j + 1].is_ascii_digit()
                {
                    return true;
                }
            }
            start = idx + 1;
        }
    }
    false
}

pub fn resolve_freestanding_clang() -> PathBuf {
    match env::var("NOBLE_FREESTANDING_CLANG") {
        Ok(val) if !val.is_empty() => PathBuf::from(val),
        _ => PathBuf::from(DEFAULT_FREESTANDING_CLANG),
    }
}

pub fn is_executable_file(path: &Path) -> bool {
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

fn check_tree_zero_posix(root: &Path, label: &str, tree_args: &[&str]) -> Result<(), String> {
    let mut args = vec!["tree", "--offline", "--frozen"];
    args.extend_from_slice(tree_args);
    let out = run_capture("cargo", &args, Some(root), &BTreeMap::new())?;
    if !out.status.success() {
        return Err(format!(
            "FAIL [{label}]: `cargo {}` failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    let forbidden = find_forbidden_posix_tree_lines(&stdout);
    if !forbidden.is_empty() {
        let mut msg = format!(
            "FAIL [{label}]: forbidden POSIX/OS crate detected in #![no_std] dependency tree:\n"
        );
        for line in forbidden {
            msg.push_str(&line);
            msg.push('\n');
        }
        return Err(msg.trim_end().to_string());
    }
    println!("  PASS [{label}]: zero libc/nix/rustix/errno/signal-hook/uds");
    Ok(())
}

pub fn run(args: &[String]) -> Result<(), String> {
    if let Some(first) = args.first() {
        if first == "-h" || first == "--help" {
            print!("{}", usage());
            return Ok(());
        }
        return Err(format!("unknown argument `{first}`\n\n{}", usage()));
    }

    let root = repo_root()?;
    let env_empty = BTreeMap::new();

    println!(
        "=== [1/7] Workspace #![no_std]+alloc cores (6 crates) on x86_64-unknown-none, aarch64-unknown-none & riscv64gc-unknown-none-elf ==="
    );
    for tgt in [
        "x86_64-unknown-none",
        "aarch64-unknown-none",
        "riscv64gc-unknown-none-elf",
    ] {
        run_status(
            "cargo",
            &[
                "check",
                "--offline",
                "--frozen",
                "-Z",
                "build-std=core,alloc",
                "--no-default-features",
                "--target",
                tgt,
                "-p",
                "noble-pcc-elf-core",
                "-p",
                "noble-pcc-core",
                "-p",
                "noble-ssa-ast",
                "-p",
                "noble-verify-core",
                "-p",
                "noble-store-core",
                "-p",
                "noble-embed",
            ],
            Some(&root),
            &env_empty,
        )?;
        println!("  PASS: workspace 6 #![no_std] crates on {tgt}");
    }

    println!(
        "=== [2/7] Standalone FCIS #![no_std]+alloc tool cores (4 tools) on x86_64-unknown-none & aarch64-unknown-none ==="
    );
    for manifest in [
        "tools/noble-pack/Cargo.toml",
        "tools/noble-execd/Cargo.toml",
        "tools/noble-human-signer/Cargo.toml",
        "tools/noble-agent-firewall/Cargo.toml",
    ] {
        for tgt in ["x86_64-unknown-none", "aarch64-unknown-none"] {
            run_status(
                "cargo",
                &[
                    "check",
                    "--offline",
                    "--frozen",
                    "-Z",
                    "build-std=core,alloc",
                    "--no-default-features",
                    "--manifest-path",
                    manifest,
                    "--lib",
                    "--target",
                    tgt,
                ],
                Some(&root),
                &env_empty,
            )?;
        }
        println!("  PASS: {manifest} on x86_64-unknown-none & aarch64-unknown-none");
    }

    println!("=== [3/7] Zero-POSIX Cargo dependency tree ban (all 10 #![no_std] crates/tools) ===");
    check_tree_zero_posix(
        &root,
        "workspace-6",
        &[
            "--no-default-features",
            "-p",
            "noble-pcc-elf-core",
            "-p",
            "noble-pcc-core",
            "-p",
            "noble-ssa-ast",
            "-p",
            "noble-verify-core",
            "-p",
            "noble-store-core",
            "-p",
            "noble-embed",
        ],
    )?;
    check_tree_zero_posix(
        &root,
        "noble-pack",
        &[
            "--no-default-features",
            "--manifest-path",
            "tools/noble-pack/Cargo.toml",
        ],
    )?;
    check_tree_zero_posix(
        &root,
        "noble-execd",
        &[
            "--no-default-features",
            "--manifest-path",
            "tools/noble-execd/Cargo.toml",
        ],
    )?;
    check_tree_zero_posix(
        &root,
        "noble-human-signer",
        &[
            "--no-default-features",
            "--manifest-path",
            "tools/noble-human-signer/Cargo.toml",
        ],
    )?;
    check_tree_zero_posix(
        &root,
        "noble-agent-firewall",
        &[
            "--no-default-features",
            "--manifest-path",
            "tools/noble-agent-firewall/Cargo.toml",
        ],
    )?;

    println!(
        "=== [4/7] Freestanding C99 noble_npkg_core.h + bare-metal port (3 zero-POSIX targets) ==="
    );
    let fs_clang = resolve_freestanding_clang();
    if !is_executable_file(&fs_clang) {
        return Err(format!(
            "FAIL: unwrapped freestanding clang not found at {} (set NOBLE_FREESTANDING_CLANG)",
            fs_clang.display()
        ));
    }
    let clang_prog = fs_clang.to_string_lossy().to_string();
    for tgt in [
        "x86_64-unknown-none",
        "aarch64-unknown-none",
        "wasm32-unknown-unknown",
    ] {
        run_status(
            &clang_prog,
            &[
                "-ffreestanding",
                "-nostdlib",
                "-std=c99",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-DNOBLE_FREESTANDING_TEST",
                "-Itools/noble-pack/include",
                "-target",
                tgt,
                "-c",
                "examples/ff-consumer-demo/test_freestanding_npkg.c",
                "-o",
                "/dev/null",
            ],
            Some(&root),
            &env_empty,
        )?;
        println!("  PASS: {tgt} (-ffreestanding -nostdlib -std=c99 -Werror)");
    }

    println!("=== [5/7] Pure #![no_std] core unit tests (--no-default-features) ===");
    run_status(
        "cargo",
        &[
            "test",
            "--offline",
            "--frozen",
            "--no-default-features",
            "-p",
            "noble-verify-core",
            "-p",
            "noble-store-core",
            "-p",
            "noble-embed",
            "--lib",
        ],
        Some(&root),
        &env_empty,
    )?;
    for manifest in [
        "tools/noble-pack/Cargo.toml",
        "tools/noble-execd/Cargo.toml",
        "tools/noble-human-signer/Cargo.toml",
    ] {
        run_status(
            "cargo",
            &[
                "test",
                "--offline",
                "--frozen",
                "--no-default-features",
                "--manifest-path",
                manifest,
                "--lib",
            ],
            Some(&root),
            &env_empty,
        )?;
    }

    println!("=== [6/7] Zero-POSIX Hexagonal MCP Firewall port tests (--no-default-features) ===");
    run_status(
        "cargo",
        &[
            "test",
            "--offline",
            "--frozen",
            "--no-default-features",
            "--manifest-path",
            "tools/noble-agent-firewall/Cargo.toml",
            "--test",
            "zero_posix_ports",
        ],
        Some(&root),
        &env_empty,
    )?;

    println!("=== [7/7] All 10 FCIS #![no_std] cores + 3-target freestanding C99 verified ===");
    println!("ALL_ZERO_POSIX_COMPILE_GATES_PASSED");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn forbidden_posix_tree_lines_detected_and_clean_lines_ignored() {
        let sample = "\
noble-verify-core v0.1.0 (/repo/crates/noble-verify-core)
├── blake3 v1.5.5
│   └── constant_time_eq v0.3.1
├── libc v0.2.155
├── signal-hook v0.3.17
└── rustix v0.38.34
";
        let hits = find_forbidden_posix_tree_lines(sample);
        assert_eq!(hits.len(), 3);
        assert!(hits[0].contains("libc v0.2.155"));
        assert!(hits[1].contains("signal-hook v0.3.17"));
        assert!(hits[2].contains("rustix v0.38.34"));

        let clean = "\
noble-verify-core v0.1.0 (/repo/crates/noble-verify-core)
├── blake3 v1.5.5
└── noble-pcc-elf-core v0.1.0
";
        assert!(find_forbidden_posix_tree_lines(clean).is_empty());
    }
}
