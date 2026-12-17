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
