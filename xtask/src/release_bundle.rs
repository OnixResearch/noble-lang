#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::env;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

use serde_json::Value;

use crate::util;

#[derive(Debug, Clone, PartialEq, Eq)]
struct BuildConsumerBundleArgs {
    help: bool,
    out_dir: Option<PathBuf>,
    version: String,
    witness_bin: Option<PathBuf>,
    pack_bin: Option<PathBuf>,
    lower_bin: Option<PathBuf>,
    tools_bin: Option<PathBuf>,
    nld1_dir: Option<PathBuf>,
    base_ndjson: Option<PathBuf>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct TestCleanroomArgs {
    help: bool,
    version: String,
    witness_bin: Option<PathBuf>,
    pack_bin: Option<PathBuf>,
    lower_bin: Option<PathBuf>,
    tools_bin: Option<PathBuf>,
    nld1_dir: Option<PathBuf>,
    base_ndjson: Option<PathBuf>,
}

fn build_consumer_bundle_usage() -> &'static str {
    "\
Usage: cargo xtask build-consumer-bundle [OPTIONS]

Build a self-contained, zero-Nix / zero-Lean / zero-Rust reproducible consumer tarball:
  <out-dir>/noble-<version>-x86_64-linux-consumer.tar.gz + BLAKE3SUMS

Contents:
  - lib/libnoble_crypto.npkg       (14 symbols, 0 B uncovered RX)
  - lib/libnoble_parse.npkg        (3 symbols: UTF-8 AVX2 + HTTP/1.1 + DNS, 0 B uncovered RX)
  - lib/libnoble_crypto_fat.npkg   (4-ISA multi-ISA fat .npkg)
  - bin/noble-witness-check        (standalone zero-compiler-dep PCC verifier)
  - bin/noble-pack                 (standalone multi-ISA .npkg inspector & SQLite exporter)
  - include/{noble_npkg.h,noble_crypto.h,noble_parse.h}
  - pins/{spec-pins.json,parse-spec-pins.json,dev-ci-lms-pubkey.json}
  - examples/ff-consumer-demo/{demo.c,Makefile,README.md}
  - verify-and-run.sh              (60-second turnkey verify + compile + run + tamper test)

Options:
  --out-dir <DIR>       Output directory (default: <repo>/dist)
  --version <VER>       Release version string (default: v0.1-alpha)
  --witness-bin <PATH>  Prebuilt noble-witness-check binary
  --pack-bin <PATH>     Prebuilt noble-pack binary
  --lower-bin <PATH>    Prebuilt noble-lower binary
  --tools-bin <PATH>    Prebuilt noble-tools binary
  -h, --help            Show this help message and exit
"
}

fn test_cleanroom_usage() -> &'static str {
    "\
Usage: cargo xtask test-cleanroom [OPTIONS]

Live end-to-end clean-room verification of the Noble x86_64-linux consumer release tarball:
  1. Builds a fresh reproducible consumer tarball into an ephemeral directory (in-process).
  2. Verifies BLAKE3SUMS and audits all shipped text/header/pin/example files for zero host-local paths.
  3. Unpacks and executes verify-and-run.sh under env -i (and bwrap read-only sandbox if present).
  4. Verifies standalone Makefile build + run + clean if make is available.

Options:
  --version <VER>       Release version string (default: v0.1-alpha)
  --witness-bin <PATH>  Prebuilt noble-witness-check binary
  --pack-bin <PATH>     Prebuilt noble-pack binary
  --lower-bin <PATH>    Prebuilt noble-lower binary
  --tools-bin <PATH>    Prebuilt noble-tools binary
  -h, --help            Show this help message and exit
"
}

fn take_opt_val(args: &[String], i: &mut usize, flag: &str) -> Result<String, String> {
    let arg = &args[*i];
    if let Some(val) = arg.strip_prefix(&format!("{flag}=")) {
        *i += 1;
        return Ok(val.to_string());
    }
    let val = args
        .get(*i + 1)
        .ok_or_else(|| format!("{flag} requires a value"))?;
    *i += 2;
    Ok(val.clone())
}

fn parse_build_consumer_bundle_args(args: &[String]) -> Result<BuildConsumerBundleArgs, String> {
    let mut out_dir: Option<PathBuf> = None;
    let mut version = "v0.1-alpha".to_string();
    let mut witness_bin: Option<PathBuf> = None;
    let mut pack_bin: Option<PathBuf> = None;
    let mut lower_bin: Option<PathBuf> = None;
    let mut tools_bin: Option<PathBuf> = None;
    let mut nld1_dir: Option<PathBuf> = None;
    let mut base_ndjson: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        let arg = &args[i];
        if arg == "-h" || arg == "--help" {
            return Ok(BuildConsumerBundleArgs {
                help: true,
                out_dir,
                version,
                witness_bin,
                pack_bin,
                lower_bin,
                tools_bin,
                nld1_dir,
                base_ndjson,
            });
        } else if arg == "--out-dir" || arg.starts_with("--out-dir=") {
            out_dir = Some(PathBuf::from(take_opt_val(args, &mut i, "--out-dir")?));
        } else if arg == "--version" || arg.starts_with("--version=") {
            version = take_opt_val(args, &mut i, "--version")?;
        } else if arg == "--witness-bin" || arg.starts_with("--witness-bin=") {
            witness_bin = Some(PathBuf::from(take_opt_val(args, &mut i, "--witness-bin")?));
        } else if arg == "--pack-bin" || arg.starts_with("--pack-bin=") {
            pack_bin = Some(PathBuf::from(take_opt_val(args, &mut i, "--pack-bin")?));
        } else if arg == "--lower-bin" || arg.starts_with("--lower-bin=") {
            lower_bin = Some(PathBuf::from(take_opt_val(args, &mut i, "--lower-bin")?));
        } else if arg == "--tools-bin" || arg.starts_with("--tools-bin=") {
            tools_bin = Some(PathBuf::from(take_opt_val(args, &mut i, "--tools-bin")?));
        } else if arg == "--nld1-dir" || arg.starts_with("--nld1-dir=") {
            nld1_dir = Some(PathBuf::from(take_opt_val(args, &mut i, "--nld1-dir")?));
        } else if arg == "--base-ndjson" || arg.starts_with("--base-ndjson=") {
            base_ndjson = Some(PathBuf::from(take_opt_val(args, &mut i, "--base-ndjson")?));
        } else {
            return Err(format!("unknown argument: {arg}"));
        }
    }

    if version.is_empty() {
        return Err("--version must not be empty".to_string());
    }

    Ok(BuildConsumerBundleArgs {
        help: false,
        out_dir,
        version,
        witness_bin,
        pack_bin,
        lower_bin,
        tools_bin,
        nld1_dir,
        base_ndjson,
    })
}

fn parse_test_cleanroom_args(args: &[String]) -> Result<TestCleanroomArgs, String> {
    let mut version = "v0.1-alpha".to_string();
    let mut witness_bin: Option<PathBuf> = None;
    let mut pack_bin: Option<PathBuf> = None;
    let mut lower_bin: Option<PathBuf> = None;
    let mut tools_bin: Option<PathBuf> = None;
    let mut nld1_dir: Option<PathBuf> = None;
    let mut base_ndjson: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        let arg = &args[i];
        if arg == "-h" || arg == "--help" {
            return Ok(TestCleanroomArgs {
                help: true,
                version,
                witness_bin,
                pack_bin,
                lower_bin,
                tools_bin,
                nld1_dir,
                base_ndjson,
            });
        } else if arg == "--version" || arg.starts_with("--version=") {
            version = take_opt_val(args, &mut i, "--version")?;
        } else if arg == "--witness-bin" || arg.starts_with("--witness-bin=") {
            witness_bin = Some(PathBuf::from(take_opt_val(args, &mut i, "--witness-bin")?));
        } else if arg == "--pack-bin" || arg.starts_with("--pack-bin=") {
            pack_bin = Some(PathBuf::from(take_opt_val(args, &mut i, "--pack-bin")?));
        } else if arg == "--lower-bin" || arg.starts_with("--lower-bin=") {
            lower_bin = Some(PathBuf::from(take_opt_val(args, &mut i, "--lower-bin")?));
        } else if arg == "--tools-bin" || arg.starts_with("--tools-bin=") {
            tools_bin = Some(PathBuf::from(take_opt_val(args, &mut i, "--tools-bin")?));
        } else if arg == "--nld1-dir" || arg.starts_with("--nld1-dir=") {
            nld1_dir = Some(PathBuf::from(take_opt_val(args, &mut i, "--nld1-dir")?));
        } else if arg == "--base-ndjson" || arg.starts_with("--base-ndjson=") {
            base_ndjson = Some(PathBuf::from(take_opt_val(args, &mut i, "--base-ndjson")?));
        } else {
            return Err(format!("unknown argument: {arg}"));
        }
    }

    if version.is_empty() {
        return Err("--version must not be empty".to_string());
    }

    Ok(TestCleanroomArgs {
        help: false,
        version,
        witness_bin,
        pack_bin,
        lower_bin,
        tools_bin,
        nld1_dir,
        base_ndjson,
    })
}

fn is_executable(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn resolve_cargo_bin() -> Option<PathBuf> {
    if let Ok(v) = env::var("NOBLE_CARGO_BIN") {
        if !v.is_empty() {
            let p = PathBuf::from(v);
            if is_executable(&p) {
                return Some(p);
            }
        }
    }
    if let Some(p) = util::find_in_path("cargo") {
        return Some(p);
    }
    if let Ok(v) = env::var("CARGO") {
        let p = PathBuf::from(v);
        if is_executable(&p) {
            return Some(p);
        }
    }
    None
}

fn resolve_cargo_target_dir(cargo_bin: &Path, repo_root: &Path) -> PathBuf {
    if let Ok(v) = env::var("CARGO_TARGET_DIR") {
        if !v.is_empty() {
            return PathBuf::from(v);
        }
    }
    let manifest = repo_root.join("Cargo.toml");
    if let Ok(out) = Command::new(cargo_bin)
        .args([
            "metadata",
            "--format-version",
            "1",
            "--no-deps",
            "--offline",
            "--manifest-path",
            &manifest.to_string_lossy(),
        ])
        .output()
    {
        if out.status.success() {
            if let Ok(val) = serde_json::from_slice::<Value>(&out.stdout) {
                if let Some(td) = val.get("target_directory").and_then(Value::as_str) {
                    if !td.is_empty() {
                        return PathBuf::from(td);
                    }
                }
            }
        }
    }
    repo_root.join("target")
}

fn install_file_with_mode(src: &Path, dst: &Path, mode: u32) -> Result<(), String> {
    if let Some(parent) = dst.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create directory {}: {e}", parent.display()))?;
    }
    fs::copy(src, dst)
        .map_err(|e| format!("failed to copy {} to {}: {e}", src.display(), dst.display()))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(dst, fs::Permissions::from_mode(mode))
            .map_err(|e| format!("failed to chmod {:o} {}: {e}", mode, dst.display()))?;
    }
    #[cfg(not(unix))]
    {
        let _ = mode;
    }
    Ok(())
}

fn normalize_stage_timestamps(stage_dir: &Path) {
    let Some(touch_bin) = util::find_in_path("touch") else {
        return;
    };
    let mut paths = Vec::new();
    collect_all_paths(stage_dir, &mut paths);
    for p in paths {
        let _ = Command::new(&touch_bin)
            .args(["-h", "-d", "2026-01-01T00:00:00Z"])
            .arg(&p)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
}

fn collect_all_paths(dir: &Path, out: &mut Vec<PathBuf>) {
    out.push(dir.to_path_buf());
    let Ok(rd) = fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if let Ok(meta) = fs::symlink_metadata(&p) {
            if meta.is_dir() && !meta.file_type().is_symlink() {
                collect_all_paths(&p, out);
            } else {
                out.push(p);
            }
        }
    }
}

fn is_gnu_tar() -> bool {
    Command::new("tar")
        .arg("--version")
        .output()
        .ok()
        .is_some_and(|out| {
            let text = String::from_utf8_lossy(&out.stdout).to_ascii_lowercase();
            text.contains("gnu tar")
        })
}

fn package_tar_gz(work_dir: &Path, bundle_name: &str, tarball_path: &Path) -> Result<(), String> {
    let mut tar_cmd = Command::new("tar");
    if is_gnu_tar() {
        tar_cmd.args([
            "--sort=name",
            "--mtime=UTC 2026-01-01 00:00:00",
            "--owner=0",
            "--group=0",
            "--numeric-owner",
        ]);
    }
    tar_cmd
        .args(["-cf", "-", "-C"])
        .arg(work_dir)
        .arg(bundle_name)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit());

    let mut tar_child = tar_cmd
        .spawn()
        .map_err(|e| format!("failed to spawn tar: {e}"))?;
    let tar_stdout = tar_child
        .stdout
        .take()
        .ok_or_else(|| "failed to capture tar stdout pipe".to_string())?;

    let out_file = File::create(tarball_path)
        .map_err(|e| format!("failed to create {}: {e}", tarball_path.display()))?;

    let gzip_status = Command::new("gzip")
        .args(["-n", "-9"])
        .stdin(Stdio::from(tar_stdout))
        .stdout(Stdio::from(out_file))
        .stderr(Stdio::inherit())
        .status()
        .map_err(|e| format!("failed to spawn gzip: {e}"))?;

    let tar_status = tar_child
        .wait()
        .map_err(|e| format!("failed waiting on tar: {e}"))?;

    if !tar_status.success() {
        return Err(format!("tar exited with status {tar_status}"));
    }
    if !gzip_status.success() {
        return Err(format!("gzip exited with status {gzip_status}"));
    }
    Ok(())
}

pub fn run_build_consumer_bundle(args: &[String]) -> Result<(), String> {
    let opts = parse_build_consumer_bundle_args(args)?;
    if opts.help {
        print!("{}", build_consumer_bundle_usage());
        return Ok(());
    }

    let repo_root = util::repo_root()?;
    let out_dir = opts.out_dir.unwrap_or_else(|| repo_root.join("dist"));
    let cargo_bin = resolve_cargo_bin();

    let witness_bin = match opts.witness_bin {
        Some(p) => p,
        None => {
            let cargo = cargo_bin.as_ref().ok_or_else(|| {
                "'cargo' not found on PATH (run inside 'nix develop' or pass --witness-bin)"
                    .to_string()
            })?;
            println!("[1/5] Building release noble-witness-check...");
            util::run_status(
                &cargo.to_string_lossy(),
                &["build", "--offline", "--locked", "--release", "-p", "noble-witness-check"],
                Some(&repo_root),
                &BTreeMap::new(),
            )?;
            resolve_cargo_target_dir(cargo, &repo_root).join("release/noble-witness-check")
        }
    };
    if !is_executable(&witness_bin) {
        return Err(format!(
            "noble-witness-check binary not executable: {}",
            witness_bin.display()
        ));
    }

    let pack_bin = match opts.pack_bin {
        Some(p) => p,
        None => {
            let cargo = cargo_bin.as_ref().ok_or_else(|| {
                "'cargo' not found on PATH (run inside 'nix develop' or pass --pack-bin)"
                    .to_string()
            })?;
            println!("[2/5] Building release noble-pack...");
            let pack_target_dir = resolve_cargo_target_dir(cargo, &repo_root).join("noble-pack");
            let pack_target_str = pack_target_dir.to_string_lossy().into_owned();
            util::run_status(
                &cargo.to_string_lossy(),
                &[
                    "build",
                    "--offline",
                    "--locked",
                    "--release",
                    "--manifest-path",
                    "tools/noble-pack/Cargo.toml",
                    "--target-dir",
                    &pack_target_str,
                ],
                Some(&repo_root),
                &BTreeMap::new(),
            )?;
            pack_target_dir.join("release/noble-pack")
        }
    };
    if !is_executable(&pack_bin) {
        return Err(format!(
            "noble-pack binary not executable: {}",
            pack_bin.display()
        ));
    }

    let lower_bin = match opts.lower_bin {
        Some(p) => p,
        None => {
            let cargo = cargo_bin.as_ref().ok_or_else(|| {
                "'cargo' not found on PATH (run inside 'nix develop' or pass --lower-bin)"
                    .to_string()
            })?;
            println!("[3/5] Building release noble-lower...");
            util::run_status(
                &cargo.to_string_lossy(),
                &[
                    "build",
                    "--offline",
                    "--locked",
                    "--release",
                    "-p",
                    "noble-lower",
                    "--bin",
                    "noble-lower",
                ],
                Some(&repo_root),
                &BTreeMap::new(),
            )?;
            resolve_cargo_target_dir(cargo, &repo_root).join("release/noble-lower")
        }
    };
    if !is_executable(&lower_bin) {
        return Err(format!(
            "noble-lower binary not executable: {}",
            lower_bin.display()
        ));
    }

    let tools_bin = match opts.tools_bin {
        Some(p) => p,
        None => {
            let cargo = cargo_bin.as_ref().ok_or_else(|| {
                "'cargo' not found on PATH (run inside 'nix develop' or pass --tools-bin)"
                    .to_string()
            })?;
            println!("[3b/5] Building release noble-tools...");
            util::run_status(
                &cargo.to_string_lossy(),
                &[
                    "build",
                    "--offline",
                    "--locked",
                    "--release",
                    "-p",
                    "noble-tools",
                    "--bin",
                    "noble-tools",
                ],
                Some(&repo_root),
                &BTreeMap::new(),
            )?;
            resolve_cargo_target_dir(cargo, &repo_root).join("release/noble-tools")
        }
    };
    if !is_executable(&tools_bin) {
        return Err(format!(
            "noble-tools binary not executable: {}",
            tools_bin.display()
        ));
    }

    let work_dir = util::TempDirGuard::new("noble-consumer-bundle")?;
    let bundle_name = format!("noble-{}-x86_64-linux-consumer", opts.version);
    let stage_dir = work_dir.path().join(&bundle_name);
    for sub in ["bin", "include", "lib", "pins", "examples/ff-consumer-demo"] {
        fs::create_dir_all(stage_dir.join(sub))
            .map_err(|e| format!("failed creating stage subdir {sub}: {e}"))?;
    }

    println!(
        "[4/5] Building libnoble_crypto.npkg + libnoble_parse.npkg + 4-ISA libnoble_crypto_fat.npkg + pins..."
    );
    let mut rb_cmd = Command::new(&tools_bin);
    rb_cmd.args([
        "release-bundle",
        "--stage-dir",
        &stage_dir.to_string_lossy(),
        "--witness-bin",
        &witness_bin.to_string_lossy(),
        "--pack-bin",
        &pack_bin.to_string_lossy(),
        "--lower-bin",
        &lower_bin.to_string_lossy(),
    ]);
    if let Some(ref d) = opts.nld1_dir {
        rb_cmd.args(["--nld1-dir", &d.to_string_lossy()]);
    }
    if let Some(ref b) = opts.base_ndjson {
        rb_cmd.args(["--base-ndjson", &b.to_string_lossy()]);
    }
    let meta_out = rb_cmd
        .current_dir(&repo_root)
        .output()
        .map_err(|e| format!("failed spawning {}: {e}", tools_bin.display()))?;
    if !meta_out.status.success() {
        return Err(format!(
            "noble-tools release-bundle failed ({}): {}",
            meta_out.status,
            String::from_utf8_lossy(&meta_out.stderr)
        ));
    }
    let artifact_meta = String::from_utf8_lossy(&meta_out.stdout).trim_end().to_string();

    let staged_witness = stage_dir.join("bin/noble-witness-check");
    let staged_pack = stage_dir.join("bin/noble-pack");
    install_file_with_mode(&witness_bin, &staged_witness, 0o755)?;
    install_file_with_mode(&pack_bin, &staged_pack, 0o755)?;
    if let Some(strip_bin) = util::find_in_path("strip") {
        let _ = Command::new(&strip_bin)
            .args(["--strip-unneeded"])
            .arg(&staged_witness)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
        let _ = Command::new(&strip_bin)
            .args(["--strip-unneeded"])
            .arg(&staged_pack)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }

    let data_files = [
        ("tools/noble-pack/include/noble_npkg.h", "include/noble_npkg.h"),
        ("tools/noble-crypto-so/include/noble_crypto.h", "include/noble_crypto.h"),
        ("tools/noble-crypto-so/include/noble_parse.h", "include/noble_parse.h"),
        ("examples/ff-consumer-demo/demo.c", "examples/ff-consumer-demo/demo.c"),
        ("examples/ff-consumer-demo/Makefile", "examples/ff-consumer-demo/Makefile"),
        ("examples/ff-consumer-demo/README.md", "examples/ff-consumer-demo/README.md"),
    ];
    for (src_rel, dst_rel) in data_files {
        install_file_with_mode(&repo_root.join(src_rel), &stage_dir.join(dst_rel), 0o644)?;
    }

    // Ship verify-and-run.sh inside the zero-Rust consumer release tarball with 0o755
    install_file_with_mode(
        &repo_root.join("tools/noble-release/verify-and-run.sh"),
        &stage_dir.join("verify-and-run.sh"),
        0o755,
    )?;

    normalize_stage_timestamps(&stage_dir);

    fs::create_dir_all(&out_dir)
        .map_err(|e| format!("failed creating out_dir {}: {e}", out_dir.display()))?;
    let tarball_name = format!("{bundle_name}.tar.gz");
    let tarball_path = out_dir.join(&tarball_name);

    println!("[5/5] Packaging reproducible tarball: {}", tarball_path.display());
    package_tar_gz(work_dir.path(), &bundle_name, &tarball_path)?;

    let tarball_blake3 = util::blake3_file_hex(&tarball_path)?;
    let sums_path = out_dir.join("BLAKE3SUMS");
    fs::write(&sums_path, format!("{tarball_blake3}  {tarball_name}\n"))
        .map_err(|e| format!("failed writing {}: {e}", sums_path.display()))?;

    let tarball_bytes = fs::metadata(&tarball_path)
        .map_err(|e| format!("failed stat {}: {e}", tarball_path.display()))?
        .len();

    println!();
    println!("Consumer release bundle ready:");
    println!("  tarball: {}", tarball_path.display());
    println!("  size:    {tarball_bytes} bytes");
    println!("  blake3:  {tarball_blake3}");
    println!("  sums:    {}", sums_path.display());
    if !artifact_meta.is_empty() {
        println!("{artifact_meta}");
    }
    Ok(())
}

fn parse_blake3sums_line(content: &str) -> Result<(String, String), String> {
    let line = content
        .lines()
        .find(|l| !l.trim().is_empty())
        .ok_or_else(|| "BLAKE3SUMS is empty".to_string())?;
    let mut parts = line.split_whitespace();
    let hash = parts
        .next()
        .ok_or_else(|| "BLAKE3SUMS missing digest".to_string())?;
    let name = parts
        .next()
        .ok_or_else(|| "BLAKE3SUMS missing filename".to_string())?;
    if hash.len() != 64 || !hash.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(format!("invalid BLAKE3 digest in BLAKE3SUMS: {hash}"));
    }
    Ok((hash.to_string(), name.to_string()))
}

fn verify_blake3sums(sums_path: &Path, tarball_path: &Path, expected_name: &str) -> Result<String, String> {
    let content = fs::read_to_string(sums_path)
        .map_err(|e| format!("failed reading {}: {e}", sums_path.display()))?;
    let (expected_hash, recorded_name) = parse_blake3sums_line(&content)?;
    let actual_hash = util::blake3_file_hex(tarball_path)?;
    if actual_hash != expected_hash || recorded_name != expected_name {
        return Err(format!(
            "BLAKE3SUMS mismatch: expected {expected_hash} {expected_name}, got {actual_hash} {recorded_name}"
        ));
    }
    println!("{expected_name}: OK (pure-Rust BLAKE3 verifier)");
    Ok(actual_hash)
}

fn audit_no_host_local_paths(paths_to_scan: &[PathBuf]) -> Result<(), String> {
    let forbidden_tokens: [&str; 4] = [
        concat!("/", "home", "/"),
        concat!("/", "Users", "/"),
        concat!("/", "tmp", "/"),
        concat!("as", "pen3"),
    ];

    let mut files = Vec::new();
    for p in paths_to_scan {
        if p.is_file() {
            files.push(p.clone());
        } else if p.is_dir() {
            util::walk_files(p, &mut files)?;
        }
    }

    let mut hits = Vec::new();
    for file in files {
        let bytes = fs::read(&file)
            .map_err(|e| format!("failed reading {} during audit: {e}", file.display()))?;
        let text = String::from_utf8_lossy(&bytes);
        for (line_idx, line) in text.lines().enumerate() {
            if forbidden_tokens.iter().any(|tok| line.contains(tok)) {
                hits.push(format!("{}:{}: {}", file.display(), line_idx + 1, line));
            }
        }
    }

    if !hits.is_empty() {
        return Err(format!(
            "Found forbidden host-local path in shipped consumer bundle:\n{}",
            hits.join("\n")
        ));
    }
    Ok(())
}

fn discover_cc_bin() -> Result<PathBuf, String> {
    if let Ok(cand) = env::var("CC") {
        if !cand.is_empty() {
            if let Some(p) = util::find_in_path(&cand) {
                return Ok(fs::canonicalize(&p).unwrap_or(p));
            }
        }
    }
    for cand in ["cc", "gcc", "clang"] {
        if let Some(p) = util::find_in_path(cand) {
            return Ok(fs::canonicalize(&p).unwrap_or(p));
        }
    }
    Err("No stock C compiler found on host (tried $CC, cc, gcc, clang)".to_string())
}

fn build_clean_path(cc_bin: &Path, sh_bin: &Path) -> String {
    let mut dirs: Vec<String> = Vec::new();
    let mut push_unique = |dir: &Path| {
        if dir.is_dir() {
            let s = dir.to_string_lossy().into_owned();
            if !dirs.contains(&s) {
                dirs.push(s);
            }
        }
    };
    if let Some(d) = cc_bin.parent() {
        push_unique(d);
    }
    if let Some(d) = sh_bin.parent() {
        push_unique(d);
    }
    for extra in ["/usr/bin", "/bin", "/run/current-system/sw/bin"] {
        push_unique(Path::new(extra));
    }
    dirs.join(":")
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> Result<(), String> {
    fs::create_dir_all(dst)
        .map_err(|e| format!("failed creating {}: {e}", dst.display()))?;
    let mut entries: Vec<PathBuf> = fs::read_dir(src)
        .map_err(|e| format!("failed reading dir {}: {e}", src.display()))?
        .filter_map(|r| r.ok().map(|e| e.path()))
        .collect();
    entries.sort();
    for entry in entries {
        let name = entry
            .file_name()
            .ok_or_else(|| format!("path without filename: {}", entry.display()))?;
        let target = dst.join(name);
        let meta = fs::symlink_metadata(&entry)
            .map_err(|e| format!("symlink_metadata {} failed: {e}", entry.display()))?;
        if meta.is_dir() {
            copy_dir_recursive(&entry, &target)?;
        } else if meta.is_file() {
            fs::copy(&entry, &target).map_err(|e| {
                format!("copy {} -> {} failed: {e}", entry.display(), target.display())
            })?;
            #[cfg(unix)]
            {
                fs::set_permissions(&target, meta.permissions()).map_err(|e| {
                    format!("set_permissions {} failed: {e}", target.display())
                })?;
            }
        }
    }
    Ok(())
}

pub fn run_test_cleanroom(args: &[String]) -> Result<(), String> {
    let opts = parse_test_cleanroom_args(args)?;
    if opts.help {
        print!("{}", test_cleanroom_usage());
        return Ok(());
    }

    let repo_root = util::repo_root()?;
    let work_root = util::TempDirGuard::new("noble-cleanroom")?;
    let build_dir = work_root.path().join("dist");
    let unpack_dir = work_root.path().join("unpack");
    fs::create_dir_all(&build_dir)
        .map_err(|e| format!("failed creating {}: {e}", build_dir.display()))?;
    fs::create_dir_all(&unpack_dir)
        .map_err(|e| format!("failed creating {}: {e}", unpack_dir.display()))?;

    println!("=== [Clean-Room 1/5] Building consumer bundle into ephemeral dir ===");
    let mut build_args = vec![
        "--out-dir".to_string(),
        build_dir.to_string_lossy().into_owned(),
        "--version".to_string(),
        opts.version.clone(),
    ];
    if let Some(ref p) = opts.witness_bin {
        build_args.push("--witness-bin".to_string());
        build_args.push(p.to_string_lossy().into_owned());
    }
    if let Some(ref p) = opts.pack_bin {
        build_args.push("--pack-bin".to_string());
        build_args.push(p.to_string_lossy().into_owned());
    }
    if let Some(ref p) = opts.lower_bin {
        build_args.push("--lower-bin".to_string());
        build_args.push(p.to_string_lossy().into_owned());
    }
    if let Some(ref p) = opts.tools_bin {
        build_args.push("--tools-bin".to_string());
        build_args.push(p.to_string_lossy().into_owned());
    }
    let (resolved_nld1_dir, resolved_base_ndjson, pinned_base_closure_hex) = match opts.nld1_dir {
        Some(ref d) => (
            d.clone(),
            opts.base_ndjson.clone(),
            env::var("NOBLE_BASE_CLOSURE_BLAKE3").ok().filter(|v| !v.is_empty()),
        ),
        None if env::var_os("NOBLE_NLD1_DIR").filter(|v| !v.is_empty()).is_some() => (
            PathBuf::from(env::var_os("NOBLE_NLD1_DIR").unwrap_or_default()),
            opts.base_ndjson.clone(),
            env::var("NOBLE_BASE_CLOSURE_BLAKE3").ok().filter(|v| !v.is_empty()),
        ),
        None => {
            let synth_dir = work_root.path().join("cleanroom_nld1");
            let (base_path, closure_hex) = generate_cleanroom_nld1_fixture(&synth_dir)?;
            (synth_dir, Some(base_path), Some(closure_hex))
        }
    };
    build_args.push("--nld1-dir".to_string());
    build_args.push(resolved_nld1_dir.to_string_lossy().into_owned());
    if let Some(ref b) = resolved_base_ndjson {
        build_args.push("--base-ndjson".to_string());
        build_args.push(b.to_string_lossy().into_owned());
    }
    run_build_consumer_bundle(&build_args)?;

    let tarball_name = format!("noble-{}-x86_64-linux-consumer.tar.gz", opts.version);
    let tarball_path = build_dir.join(&tarball_name);
    let tarball_bytes = fs::metadata(&tarball_path)
        .map_err(|e| format!("failed stat {}: {e}", tarball_path.display()))?
        .len();

    println!();
    println!("=== [Clean-Room 2/5] Verifying BLAKE3SUMS & unpacking tarball ===");
    let sums_path = build_dir.join("BLAKE3SUMS");
    let tarball_blake3 = verify_blake3sums(&sums_path, &tarball_path, &tarball_name)?;

    util::run_status(
        "tar",
        &[
            "-xzf",
            &tarball_path.to_string_lossy(),
            "-C",
            &unpack_dir.to_string_lossy(),
        ],
        None,
        &BTreeMap::new(),
    )?;

    let bundle_root = unpack_dir.join(format!("noble-{}-x86_64-linux-consumer", opts.version));
    if !bundle_root.is_dir() {
        return Err(format!(
            "Expected unpacked directory {}",
            bundle_root.display()
        ));
    }

    println!();
    println!("=== [Clean-Room 3/5] Auditing shipped text files & BLAKE3SUMS for zero host-local paths ===");
    audit_no_host_local_paths(&[
        sums_path,
        bundle_root.join("verify-and-run.sh"),
        bundle_root.join("pins"),
        bundle_root.join("include"),
        bundle_root.join("examples"),
    ])?;
    println!("[PASS] Zero host-local paths in shipped scripts, headers, pins, and examples");

    let cc_bin = discover_cc_bin()?;
    let sh_bin = util::find_in_path("sh")
        .ok_or_else(|| "POSIX 'sh' not found on PATH".to_string())?;
    let clean_path = build_clean_path(&cc_bin, &sh_bin);

    println!();
    println!("=== [Clean-Room 4/5] Running unpacked verify-and-run.sh in isolated clean-room ===");
    let t_start = Instant::now();

    let isolation_mode = if let Some(bwrap_bin) = util::find_in_path("bwrap") {
        let env_bin = util::find_in_path("env")
            .ok_or_else(|| "'env' not found on PATH".to_string())?;
        let bash_bin = util::find_in_path("bash")
            .ok_or_else(|| "'bash' not found on PATH".to_string())?;

        let mut bwrap_args: Vec<String> = vec![
            "--unshare-pid".into(),
            "--die-with-parent".into(),
            "--proc".into(),
            "/proc".into(),
            "--dev".into(),
            "/dev".into(),
        ];
        for sysdir in [
            "/usr",
            "/lib",
            "/lib64",
            "/bin",
            "/etc",
            "/run/current-system/sw",
            "/nix/store",
        ] {
            if Path::new(sysdir).exists() {
                bwrap_args.push("--ro-bind".into());
                bwrap_args.push(sysdir.into());
                bwrap_args.push(sysdir.into());
            }
        }
        bwrap_args.extend([
            "--tmpfs".into(),
            "/work".into(),
            "--ro-bind".into(),
            bundle_root.to_string_lossy().into_owned(),
            "/work/bundle".into(),
            "--dir".into(),
            "/work/home".into(),
            "--dir".into(),
            "/work/tmp".into(),
            "--chdir".into(),
            "/work/bundle".into(),
            env_bin.to_string_lossy().into_owned(),
            "-i".into(),
            format!("PATH={clean_path}"),
            "HOME=/work/home".into(),
            "TMPDIR=/work/tmp".into(),
            format!("CC={}", cc_bin.display()),
        ]);
        if let Some(ref pin_hex) = pinned_base_closure_hex {
            bwrap_args.push(format!("NOBLE_BASE_CLOSURE_BLAKE3={pin_hex}"));
        }
        bwrap_args.extend([
            bash_bin.to_string_lossy().into_owned(),
            "-euo".into(),
            "pipefail".into(),
            "-c".into(),
            "if [ -e \"$1\" ]; then echo '[FAIL] Clean-room violation: repository path is visible inside sandbox!' >&2; exit 1; fi; exec /work/bundle/verify-and-run.sh".into(),
            "--".into(),
            repo_root.to_string_lossy().into_owned(),
        ]);

        let status = Command::new(&bwrap_bin)
            .args(&bwrap_args)
            .stdin(Stdio::inherit())
            .stdout(Stdio::inherit())
            .stderr(Stdio::inherit())
            .status()
            .map_err(|e| format!("failed spawning bwrap: {e}"))?;
        if !status.success() {
            return Err(format!(
                "clean-room bwrap verify-and-run.sh failed with status {status}"
            ));
        }
        "bwrap+ro-bundle+env-i"
    } else {
        let clean_home = work_root.path().join("clean_home");
        let clean_tmp = work_root.path().join("clean_tmp");
        fs::create_dir_all(&clean_home)
            .map_err(|e| format!("failed creating {}: {e}", clean_home.display()))?;
        fs::create_dir_all(&clean_tmp)
            .map_err(|e| format!("failed creating {}: {e}", clean_tmp.display()))?;

        let mut cmd = Command::new("./verify-and-run.sh");
        cmd.current_dir(&bundle_root)
            .env_clear()
            .env("PATH", &clean_path)
            .env("HOME", &clean_home)
            .env("TMPDIR", &clean_tmp)
            .env("CC", &cc_bin);
        if let Some(ref pin_hex) = pinned_base_closure_hex {
            cmd.env("NOBLE_BASE_CLOSURE_BLAKE3", pin_hex);
        }
        let status = cmd
            .stdin(Stdio::inherit())
            .stdout(Stdio::inherit())
            .stderr(Stdio::inherit())
            .status()
            .map_err(|e| format!("failed running verify-and-run.sh: {e}"))?;
        if !status.success() {
            return Err(format!(
                "clean-room env -i verify-and-run.sh failed with status {status}"
            ));
        }
        "env-i"
    };

    let cleanroom_ms = t_start.elapsed().as_millis();

    println!();
    println!("=== [Clean-Room 5/5] Verifying Makefile consumer build in isolated copy ===");
    if let Some(make_bin) = util::find_in_path("make") {
        let make_dir = make_bin
            .parent()
            .map(|p| p.to_string_lossy().into_owned())
            .unwrap_or_default();
        let make_path = if make_dir.is_empty() {
            clean_path.clone()
        } else {
            format!("{make_dir}:{clean_path}")
        };
        let make_copy = work_root.path().join("make_copy");
        let make_home = work_root.path().join("make_home");
        fs::create_dir_all(&make_home)
            .map_err(|e| format!("failed creating {}: {e}", make_home.display()))?;
        copy_dir_recursive(&bundle_root, &make_copy)?;
        let demo_dir = make_copy.join("examples/ff-consumer-demo");

        for target in ["run", "clean"] {
            let status = Command::new(&make_bin)
                .arg(target)
                .current_dir(&demo_dir)
                .env_clear()
                .env("PATH", &make_path)
                .env("HOME", &make_home)
                .env("CC", &cc_bin)
                .stdin(Stdio::inherit())
                .stdout(Stdio::inherit())
                .stderr(Stdio::inherit())
                .status()
                .map_err(|e| format!("failed running make {target}: {e}"))?;
            if !status.success() {
                return Err(format!("standalone Makefile `make {target}` failed ({status})"));
            }
        }
        println!("[PASS] Makefile standalone build + run + clean verified");
    } else {
        println!("[SKIP] 'make' not installed in current shell (direct cc path already verified in step 4/5)");
    }

    println!();
    println!("=== CLEAN-ROOM VERIFICATION PASSED ===");
    println!("  tarball:        {tarball_name}");
    println!("  tarball_bytes:  {tarball_bytes}");
    println!("  tarball_blake3: {tarball_blake3}");
    println!("  isolation:      {isolation_mode}");
    println!("  elapsed_ms:     {cleanroom_ms}");
    Ok(())
}

/// Generate an ephemeral clean-room base NDJSON checkpoint + valid `NLD1` CIC delta proofs
/// for all 14 crypto + 3 parse consumer-bundle symbols so `cargo xtask test-cleanroom` can
/// exercise live `#![no_std]` `NoStdLeanKernel` replay inside `bwrap` without external setup.
fn generate_cleanroom_nld1_fixture(out_dir: &Path) -> Result<(PathBuf, String), String> {
    use std::collections::BTreeSet;
    use noble_verify_core::binary_delta_export::{
        compute_base_closure_blake3,
    };
    use noble_verify_ext::encode_delta_from_text_export;
    use noble_verify_core::option_b_dag::ExportDag;

    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed creating {}: {e}", out_dir.display()))?;

    let base_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleSpecPred\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"NobleSpecMk\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":0,\"name\":3,\"type\":0}}\n",
        "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":4,\"type\":1}}\n",
        "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":4,\"name\":3,\"type\":0}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":3,\"value\":5}}\n",
        "{\"ie\":6,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"ie\":7,\"app\":{\"arg\":1,\"fn\":6}}\n",
        "{\"ie\":8,\"forallE\":{\"binderInfo\":\"default\",\"body\":7,\"name\":3,\"type\":0}}\n",
        "{\"ie\":9,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":4,\"type\":1}}\n",
        "{\"ie\":10,\"lam\":{\"binderInfo\":\"default\",\"body\":9,\"name\":3,\"type\":0}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":2,\"safety\":\"safe\",\"type\":8,\"value\":10}}\n"
    );
    let base_path = out_dir.join("base-checkpoint.ndjson");
    fs::write(&base_path, base_ndjson)
        .map_err(|e| format!("failed writing {}: {e}", base_path.display()))?;

    let base_dag = ExportDag::parse_ndjson(base_ndjson.as_bytes(), 1024 * 1024)
        .map_err(|e| format!("cleanroom base NDJSON parse failed: {e}"))?;
    let base_names: BTreeSet<String> = BTreeSet::from([
        "NobleSpecPred".to_string(),
        "NobleSpecMk".to_string(),
    ]);
    let base_closure = compute_base_closure_blake3(&base_dag, &base_names)
        .map_err(|e| format!("cleanroom base closure hash failed: {e}"))?;

    const CLEANROOM_SYMBOLS: &[(&str, &str)] = &[
        ("noble_rfc8439_ct_verify", "aeadCtVerifyRegAllocChunks"),
        ("noble_chacha20_block", "chacha20SimdChunks"),
        ("noble_mlkem1024_ntt", "mlkem1024NttAvx2Chunks"),
        ("noble_mldsa87_ntt", "mlDsa87NttAvx2Chunks"),
        ("noble_mlkem1024_fo_select_verify", "mlkemCtSelectRegAllocChunks"),
        ("noble_mldsa87_verify_gate", "mlDsa87VerifyGateRegAllocChunks"),
        ("noble_aead_chacha20_poly1305_seal", "aeadSealComposedChunks"),
        ("noble_aead_chacha20_poly1305_open", "aeadOpenComposedChunks"),
        ("noble_mlkem1024_core_pipeline", "mlkemCorePipelineChunks"),
        ("noble_mldsa87_verify_pipeline", "mldsaVerifyPipelineChunks"),
        ("noble_poly1305_mac", "poly1305FastChunks"),
        ("noble_keccak_f1600", "keccakF1600FastChunks"),
        ("noble_sha3_sponge_absorb_pad", "sha3AbsorbPadFastChunks"),
        ("noble_blake3_compress", "blake3CompressFastChunks"),
        ("x86_64-avx2/noble_blake3_compress", "blake3CompressV1Chunks"),
        ("aarch64-neon/noble_blake3_compress", "aarch64Blake3Chunks"),
        ("wasm32/noble_blake3_compress", "Noble.Spec.noble_blake3_compress"),
        ("noble_utf8_validate_fast", "utf8ValidateFastChunks"),
        ("noble_http1_req_parse", "http1ReqParseSpec"),
        ("noble_dns_wire_parse", "dnsWireParseSpec"),
    ];

    for &(rel_sym, target_root) in CLEANROOM_SYMBOLS {
        let mut name_lines = String::new();
        let mut next_name_id = 5usize;
        let mut pre = 0usize;
        for seg in target_root.split('.') {
            name_lines.push_str(&format!(
                "{{\"in\":{next_name_id},\"str\":{{\"pre\":{pre},\"str\":\"{seg}\"}}}}\n"
            ));
            pre = next_name_id;
            next_name_id += 1;
        }
        let thm_name_id = pre;
        let full = format!(
            "{base_ndjson}{name_lines}\
{{\"ie\":11,\"forallE\":{{\"binderInfo\":\"default\",\"body\":4,\"name\":3,\"type\":0}}}}\n\
{{\"ie\":12,\"app\":{{\"arg\":11,\"fn\":6}}}}\n\
{{\"ie\":13,\"const\":{{\"name\":2,\"us\":[]}}}}\n\
{{\"ie\":14,\"app\":{{\"arg\":11,\"fn\":13}}}}\n\
{{\"thm\":{{\"levelParams\":[],\"name\":{thm_name_id},\"type\":12,\"value\":14}}}}\n"
        );
        let nld1_bytes = encode_delta_from_text_export(&full, &base_names, base_closure)
            .map_err(|e| format!("cleanroom NLD1 encode for `{rel_sym}` failed: {e}"))?;
        let out_path = out_dir.join(format!("{rel_sym}.nld1"));
        if let Some(parent) = out_path.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed creating {}: {e}", parent.display()))?;
        }
        fs::write(&out_path, &nld1_bytes)
            .map_err(|e| format!("failed writing {}: {e}", out_path.display()))?;
    }

    Ok((base_path, noble_verify_core::encode_hex(&base_closure)))
}

