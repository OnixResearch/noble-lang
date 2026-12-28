#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Resolve the repository root from `CARGO_MANIFEST_DIR` (or walking up to `Cargo.toml` + `crates/`).
pub fn repo_root() -> Result<PathBuf, String> {
    if let Ok(manifest_dir) = env::var("CARGO_MANIFEST_DIR") {
        let p = PathBuf::from(&manifest_dir);
        if p.file_name().and_then(|s| s.to_str()) == Some("xtask") {
            if let Some(parent) = p.parent() {
                if parent.join("Cargo.toml").is_file() && parent.join("crates").is_dir() {
                    return Ok(parent.to_path_buf());
                }
            }
        }
        if p.join("Cargo.toml").is_file() && p.join("crates").is_dir() {
            return Ok(p);
        }
    }
    let mut cur = env::current_dir().map_err(|e| format!("failed to read cwd: {e}"))?;
    loop {
        if cur.join("Cargo.toml").is_file() && cur.join("crates").is_dir() {
            return Ok(cur);
        }
        if !cur.pop() {
            return Err("unable to locate Noble repository root".to_string());
        }
    }
}

/// Pure safe FIPS 180-4 SHA-256 implementation (`#![forbid(unsafe_code)]`, zero external deps).
pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = Vec::with_capacity(((data.len() + 9 + 63) / 64) * 64);
    msg.extend_from_slice(data);
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0x00);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

pub fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

pub fn sha256_hex(data: &[u8]) -> String {
    hex_encode(&sha256_bytes(data))
}

pub fn sha256_file_hex(path: &Path) -> Result<String, String> {
    let bytes = fs::read(path).map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    Ok(sha256_hex(&bytes))
}

pub fn blake3_hex(data: &[u8]) -> String {
    blake3::hash(data).to_hex().to_string()
}

pub fn blake3_file_hex(path: &Path) -> Result<String, String> {
    let bytes = fs::read(path).map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    Ok(blake3_hex(&bytes))
}

/// Create a unique private `0o700` temporary directory without predictable-path races.
pub fn create_private_temp_dir(prefix: &str) -> Result<PathBuf, String> {
    let base = env::temp_dir();
    let pid = std::process::id();
    for attempt in 0u64..128 {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = base.join(format!("{prefix}-{pid}-{nanos}-{seq}-{attempt}"));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        match builder.create(&dir) {
            Ok(()) => return Ok(dir),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(format!("failed to create temp dir {}: {e}", dir.display())),
        }
    }
    Err(format!(
        "exhausted retries creating private temp dir with prefix `{prefix}`"
    ))
}

pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub fn new(prefix: &str) -> Result<Self, String> {
        Ok(Self(create_private_temp_dir(prefix)?))
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Return `true` if `path` is an existing regular file with execute permission (on Unix).
pub fn is_executable_file(path: &Path) -> bool {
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

/// Fail closed when `condition` is false, lazily formatting the error message.
pub fn ensure(condition: bool, err: impl FnOnce() -> String) -> Result<(), String> {
    if !condition {
        return Err(err());
    }
    Ok(())
}

/// Fail closed when `path` is not an executable regular file.
pub fn require_executable_file(path: &Path, label: &str) -> Result<(), String> {
    ensure(is_executable_file(path), || {
        format!("{label}: {}", path.display())
    })
}

/// Fail closed when `path` is not an existing regular file.
pub fn require_file(path: &Path, label: &str) -> Result<(), String> {
    ensure(path.is_file(), || format!("{label}: {}", path.display()))
}

/// Fail closed when `path` is not an existing directory.
pub fn require_dir(path: &Path, label: &str) -> Result<(), String> {
    ensure(path.is_dir(), || format!("{label}: {}", path.display()))
}

/// Print each violation to stderr (with optional `prefix`) and return `Err(summary)`.
pub fn fail_with_violations<T>(
    violations: &[String],
    prefix: &str,
    summary: String,
) -> Result<T, String> {
    for v in violations {
        if prefix.is_empty() {
            eprintln!("{v}");
        } else {
            eprintln!("{prefix}{v}");
        }
    }
    Err(summary)
}

/// Read the value following `args[*idx]`, advancing `*idx` by 2, or return `missing_err()`.
pub fn next_flag_value<'a>(
    args: &'a [String],
    idx: &mut usize,
    missing_err: impl FnOnce() -> String,
) -> Result<&'a String, String> {
    let val = args.get(*idx + 1).ok_or_else(missing_err)?;
    *idx += 2;
    Ok(val)
}

/// Return `true` if `needle` appears in `haystack` bounded on both sides by bytes
/// that do NOT satisfy `is_word_byte`.
pub fn contains_bounded_word(haystack: &str, needle: &str, is_word_byte: fn(u8) -> bool) -> bool {
    if needle.is_empty() {
        return false;
    }
    let bytes = haystack.as_bytes();
    let mut from = 0usize;
    while let Some(rel) = haystack[from..].find(needle) {
        let idx = from + rel;
        let end = idx + needle.len();
        let prev_ok = idx == 0 || !is_word_byte(bytes[idx - 1]);
        let next_ok = end == bytes.len() || !is_word_byte(bytes[end]);
        if prev_ok && next_ok {
            return true;
        }
        from = idx + haystack[idx..].chars().next().map_or(1, char::len_utf8);
    }
    false
}

/// Return `true` if Nix attribute identifier `attr` appears in `haystack` as a whole word.
pub fn contains_nix_attr_word(haystack: &str, attr: &str) -> bool {
    contains_bounded_word(haystack, attr, |b| {
        b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
    })
}

/// Strip `# ...` comments (both full-line and trailing inline) and Nix `/* ... */` block comments
/// outside `"..."`, Nix `''...''`, and Nickel `m%"..."%` string literals while preserving newlines.
pub fn strip_hash_line_comments(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let n = chars.len();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    while i < n {
        let c = chars[i];
        // Double-quoted string literal (Nix & Nickel).
        if c == '"' {
            out.push(c);
            i += 1;
            while i < n {
                let ch = chars[i];
                out.push(ch);
                i += 1;
                if ch == '\\' && i < n {
                    out.push(chars[i]);
                    i += 1;
                } else if ch == '"' {
                    break;
                }
            }
            continue;
        }
        // Nix indented multiline string literal `'' ... ''`.
        if c == '\'' && i + 1 < n && chars[i + 1] == '\'' {
            out.push('\'');
            out.push('\'');
            i += 2;
            while i < n {
                if chars[i] == '\'' && i + 1 < n && chars[i + 1] == '\'' {
                    out.push('\'');
                    out.push('\'');
                    i += 2;
                    // Nix escapes inside `''...''`: `'''`, `''$`, `''\`.
                    if i < n && matches!(chars[i], '\'' | '$' | '\\') {
                        out.push(chars[i]);
                        i += 1;
                        continue;
                    }
                    break;
                }
                out.push(chars[i]);
                i += 1;
            }
            continue;
        }
        // Nickel multiline string literal `m%" ... "%` (or `m%%" ... "%%`).
        if c == 'm'
            && (i == 0 || !(chars[i - 1].is_ascii_alphanumeric() || chars[i - 1] == '_'))
            && i + 2 < n
            && chars[i + 1] == '%'
        {
            let mut j = i + 1;
            let mut pcts = 0usize;
            while j < n && chars[j] == '%' {
                pcts += 1;
                j += 1;
            }
            if j < n && chars[j] == '"' {
                for ch in &chars[i..=j] {
                    out.push(*ch);
                }
                j += 1;
                while j < n {
                    let ch = chars[j];
                    out.push(ch);
                    if ch == '"' {
                        let mut matched = 0usize;
                        while matched < pcts && j + 1 + matched < n && chars[j + 1 + matched] == '%'
                        {
                            matched += 1;
                        }
                        if matched == pcts {
                            for k in 1..=matched {
                                out.push(chars[j + k]);
                            }
                            j += matched + 1;
                            break;
                        }
                    }
                    j += 1;
                }
                i = j;
                continue;
            }
        }
        // Nix block comment `/* ... */`.
        if c == '/' && i + 1 < n && chars[i + 1] == '*' {
            i += 2;
            while i < n {
                if chars[i] == '*' && i + 1 < n && chars[i + 1] == '/' {
                    i += 2;
                    break;
                }
                if chars[i] == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
            out.push(' ');
            continue;
        }
        // Hash line/inline comment `# ...`.
        if c == '#' {
            while i < n && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        out.push(c);
        i += 1;
    }
    out
}

/// Handle a no-argument xtask command's optional `-h`/`--help` flag.
/// Returns `Ok(true)` if help was printed (caller should return `Ok(())`),
/// `Ok(false)` when no args were passed, or `Err` on unknown arguments.
pub fn parse_no_args_help(args: &[String], cmd: &str, usage: &str) -> Result<bool, String> {
    if let Some(first) = args.first() {
        if first == "-h" || first == "--help" {
            println!("{usage}");
            return Ok(true);
        }
        return Err(format!("unknown argument `{first}` for {cmd}"));
    }
    Ok(false)
}

/// Extract the `{ ... }` attribute block of `<attr> = mkLeanTripleKernelCheck { ... }` from Nix source.
pub fn extract_nix_attr_brace_block<'a>(src: &'a str, attr: &str) -> Option<&'a str> {
    let mut offset = 0usize;
    for line in src.split_inclusive('\n') {
        let trimmed = line.trim_start();
        if let Some(after_attr) = trimmed.strip_prefix(attr) {
            let after_attr_trim = after_attr.trim_start();
            if let Some(after_eq) = after_attr_trim.strip_prefix('=') {
                if after_eq.trim_start().starts_with("mkLeanTripleKernelCheck") {
                    let tail = &src[offset..];
                    let open = tail.find('{')?;
                    let bytes = tail.as_bytes();
                    let mut depth = 0usize;
                    let mut in_str = false;
                    let mut escaped = false;
                    let mut i = open;
                    while i < bytes.len() {
                        let b = bytes[i];
                        if in_str {
                            if escaped {
                                escaped = false;
                            } else if b == b'\\' {
                                escaped = true;
                            } else if b == b'"' {
                                in_str = false;
                            }
                        } else if b == b'"' {
                            in_str = true;
                        } else if b == b'{' {
                            depth += 1;
                        } else if b == b'}' {
                            depth = depth.saturating_sub(1);
                            if depth == 0 {
                                return Some(&tail[open..=i]);
                            }
                        }
                        i += 1;
                    }
                    return None;
                }
            }
        }
        offset += line.len();
    }
    None
}

/// Extract the body of `checks.${system} = { ... };` from `flake.nix`.
pub fn extract_flake_checks_body(flake_src: &str) -> Option<&str> {
    let marker = "checks.${system}";
    let start = flake_src.find(marker)?;
    let after_marker = &flake_src[start + marker.len()..];
    let eq_pos = after_marker.find('=')?;
    let after_eq = &after_marker[eq_pos + 1..];
    let open_brace = after_eq.find('{')?;
    let body_start = start + marker.len() + eq_pos + 1 + open_brace + 1;
    let rest = &flake_src[body_start..];

    let mut offset = 0usize;
    for line in rest.split_inclusive('\n') {
        if line.trim() == "};" {
            return Some(&rest[..offset]);
        }
        offset += line.len();
    }
    None
}

/// Copy `src` into `buf` starting at `off`, failing closed on overflow or out-of-bounds.
pub fn write_bytes_at(buf: &mut [u8], off: usize, src: &[u8]) -> Result<(), String> {
    let end = off
        .checked_add(src.len())
        .ok_or_else(|| "slice offset overflow".to_string())?;
    let dst = buf
        .get_mut(off..end)
        .ok_or_else(|| format!("write_bytes_at out of bounds at {off}..{end}"))?;
    dst.copy_from_slice(src);
    Ok(())
}

pub fn write_u16_le(buf: &mut [u8], off: usize, val: u16) -> Result<(), String> {
    write_bytes_at(buf, off, &val.to_le_bytes())
}

pub fn write_u32_le(buf: &mut [u8], off: usize, val: u32) -> Result<(), String> {
    write_bytes_at(buf, off, &val.to_le_bytes())
}

pub fn write_u64_le(buf: &mut [u8], off: usize, val: u64) -> Result<(), String> {
    write_bytes_at(buf, off, &val.to_le_bytes())
}

pub fn write_i64_le(buf: &mut [u8], off: usize, val: i64) -> Result<(), String> {
    write_bytes_at(buf, off, &val.to_le_bytes())
}

/// Locate an executable on `PATH` (pure Rust, no shell `which`).
pub fn find_in_path(bin: &str) -> Option<PathBuf> {
    let p = Path::new(bin);
    if p.components().count() > 1 {
        return p.is_file().then(|| p.to_path_buf());
    }
    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        let cand = dir.join(bin);
        if is_executable_file(&cand) {
            return Some(cand);
        }
    }
    None
}

fn build_command(
    program: &str,
    args: &[&str],
    cwd: Option<&Path>,
    extra_env: &BTreeMap<String, String>,
) -> Command {
    let mut cmd = Command::new(program);
    cmd.args(args);
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd
}

/// Run a subprocess inheriting stdio and failing closed on non-zero exit.
pub fn run_status(
    program: &str,
    args: &[&str],
    cwd: Option<&Path>,
    extra_env: &BTreeMap<String, String>,
) -> Result<(), String> {
    let mut cmd = build_command(program, args, cwd, extra_env);
    cmd.stdin(Stdio::inherit())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit());
    let status = cmd
        .status()
        .map_err(|e| format!("failed to spawn `{program}`: {e}"))?;
    if !status.success() {
        return Err(format!(
            "command `{program} {}` exited with status {}",
            args.join(" "),
            status
                .code()
                .map_or_else(|| "signal".to_string(), |c| c.to_string())
        ));
    }
    Ok(())
}

/// Run a subprocess capturing stdout/stderr.
pub fn run_capture(
    program: &str,
    args: &[&str],
    cwd: Option<&Path>,
    extra_env: &BTreeMap<String, String>,
) -> Result<Output, String> {
    build_command(program, args, cwd, extra_env)
        .output()
        .map_err(|e| format!("failed to spawn `{program}`: {e}"))
}

/// Fail closed with captured stderr when a subprocess exits non-zero.
pub fn ensure_output_success(out: &Output, label: &str) -> Result<(), String> {
    if !out.status.success() {
        return Err(format!(
            "{label} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(())
}

/// Run a subprocess capturing stdout/stderr and fail closed on non-zero exit.
pub fn run_capture_checked(
    program: &str,
    args: &[&str],
    cwd: Option<&Path>,
    extra_env: &BTreeMap<String, String>,
    label: &str,
) -> Result<Output, String> {
    let out = run_capture(program, args, cwd, extra_env)?;
    ensure_output_success(&out, label)?;
    Ok(out)
}

/// List git-tracked files under `repo_root`, optionally filtered by pathspecs.
pub fn git_ls_files(root: &Path, pathspecs: &[&str]) -> Result<Vec<String>, String> {
    let mut args = vec!["ls-files"];
    args.extend_from_slice(pathspecs);
    let out = run_capture_checked("git", &args, Some(root), &BTreeMap::new(), "git ls-files")?;
    Ok(String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .collect())
}

/// Recursively collect regular files under `dir` (does not follow symlinks).
pub fn walk_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let meta = fs::symlink_metadata(dir).map_err(|e| {
        format!(
            "required directory {} is missing/unreadable: {e}",
            dir.display()
        )
    })?;
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return Err(format!(
            "required path {} must be a real non-symlink directory",
            dir.display()
        ));
    }
    let mut entries: Vec<PathBuf> = Vec::new();
    for entry in fs::read_dir(dir).map_err(|e| format!("read_dir {} failed: {e}", dir.display()))? {
        let entry = entry.map_err(|e| format!("read_dir {} entry failed: {e}", dir.display()))?;
        entries.push(entry.path());
    }
    entries.sort();
    for path in entries {
        let meta = fs::symlink_metadata(&path)
            .map_err(|e| format!("symlink_metadata {} failed: {e}", path.display()))?;
        if meta.file_type().is_symlink() {
            return Err(format!(
                "symlink encountered under required scan directory: {}",
                path.display()
            ));
        }
        if meta.is_dir() {
            walk_files(&path, out)?;
        } else if meta.is_file() {
            out.push(path);
        }
    }
    Ok(())
}

fn is_lean_ident_char(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '\'' | '?' | '!')
}

/// Single-pass Lean 4 comment and string/char/raw-string stripper via `noble_ci_gates::source_strip`.
///
/// Replaces `--` line comments, nested `/- ... -/` block comments, regular/raw string contents,
/// and character literals (`'"'`, `'/'`, etc.) with spaces (preserving newlines and guillemet
/// identifiers), while keeping `{...}` interpolation expressions inside `s!"...{...}..."` as live
/// Lean code.
pub fn strip_lean_comments_and_strings(src: &str) -> String {
    noble_ci_gates::source_strip::strip_comments(
        src,
        noble_ci_gates::source_strip::CommentSyntax::Lean,
        noble_ci_gates::source_strip::StringMaskMode::MaskKeepQuotes,
    )
}

/// Lexer-aware Lean 4 comment stripper.
///
/// Handles nested `/- ... -/` block comments, `-- ...` line comments, ordinary
/// and raw (`r"..."`, `r#"..."#`) string literals, interpolated strings
/// (`s!"...{expr}..."`) with recursive code scanning inside `{...}`, character
/// literals, and `«...»` guillemet identifiers. String/char/identifier contents
/// are preserved (never used to mask executable code); comments are removed
/// (or replaced by newlines when `preserve_newlines` is true).
pub fn strip_lean_comments(src: &str, preserve_newlines: bool) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let _ = scan_lean_code(&chars, 0, &mut out, preserve_newlines, false, 0);
    out
}

fn scan_lean_code(
    chars: &[char],
    mut i: usize,
    out: &mut String,
    preserve_newlines: bool,
    stop_at_rbrace: bool,
    depth: usize,
) -> usize {
    if depth > 256 {
        // Fail closed: stop stripping comments so hidden tokens remain visible.
        while i < chars.len() {
            out.push(chars[i]);
            i += 1;
        }
        return i;
    }
    let mut brace_depth = 0usize;
    while i < chars.len() {
        let c = chars[i];
        if stop_at_rbrace && c == '}' {
            if brace_depth == 0 {
                return i;
            }
            brace_depth -= 1;
            out.push(c);
            i += 1;
            continue;
        }
        if stop_at_rbrace && c == '{' {
            brace_depth += 1;
            out.push(c);
            i += 1;
            continue;
        }
        // Nested block comment.
        if c == '/' && chars.get(i + 1) == Some(&'-') {
            let mut level = 1usize;
            i += 2;
            while i < chars.len() && level > 0 {
                if chars[i] == '/' && chars.get(i + 1) == Some(&'-') {
                    level += 1;
                    i += 2;
                } else if chars[i] == '-' && chars.get(i + 1) == Some(&'/') {
                    level -= 1;
                    i += 2;
                } else {
                    if preserve_newlines && chars[i] == '\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            out.push(' ');
            continue;
        }
        // Line comment.
        if c == '-' && chars.get(i + 1) == Some(&'-') {
            i += 2;
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        // Raw string literal: r"..." or r#"..."# (not inside an identifier).
        if c == 'r' && (i == 0 || !is_lean_ident_char(chars[i - 1])) {
            let mut j = i + 1;
            let mut hashes = 0usize;
            while j < chars.len() && chars[j] == '#' {
                hashes += 1;
                j += 1;
            }
            if j < chars.len() && chars[j] == '"' {
                for ch in &chars[i..=j] {
                    out.push(*ch);
                }
                j += 1;
                while j < chars.len() {
                    let ch = chars[j];
                    out.push(ch);
                    if ch == '"' {
                        let mut matched = 0usize;
                        while matched < hashes
                            && j + 1 + matched < chars.len()
                            && chars[j + 1 + matched] == '#'
                        {
                            matched += 1;
                        }
                        if matched == hashes {
                            for k in 1..=matched {
                                out.push(chars[j + k]);
                            }
                            j += matched + 1;
                            break;
                        }
                    }
                    j += 1;
                }
                i = j;
                continue;
            }
        }
        // Guillemet identifier: preserve contents verbatim (no comment syntax inside).
        if c == '«' {
            out.push(c);
            i += 1;
            while i < chars.len() {
                out.push(chars[i]);
                if chars[i] == '»' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        // String literal (ordinary or interpolated `ident!"..."`).
        if c == '"' {
            let interpolated = i >= 2 && chars[i - 1] == '!' && is_lean_ident_char(chars[i - 2]);
            out.push('"');
            i += 1;
            while i < chars.len() {
                let ch = chars[i];
                if ch == '\\' {
                    out.push(ch);
                    i += 1;
                    if i < chars.len() {
                        out.push(chars[i]);
                        i += 1;
                    }
                    continue;
                }
                if ch == '"' {
                    out.push(ch);
                    i += 1;
                    break;
                }
                if interpolated && ch == '{' {
                    out.push(ch);
                    i += 1;
                    i = scan_lean_code(chars, i, out, preserve_newlines, true, depth + 1);
                    if i < chars.len() && chars[i] == '}' {
                        out.push('}');
                        i += 1;
                    }
                    continue;
                }
                out.push(ch);
                i += 1;
            }
            continue;
        }
        // Character literal (avoid consuming identifier trailing apostrophes).
        if c == '\'' && (i == 0 || !is_lean_ident_char(chars[i - 1])) {
            let mut j = i + 1;
            if j < chars.len() && chars[j] == '\\' {
                j += 1;
                let mut steps = 0usize;
                while j < chars.len() && chars[j] != '\n' && chars[j] != '\'' && steps < 8 {
                    j += 1;
                    steps += 1;
                }
                if j < chars.len() && chars[j] == '\'' {
                    j += 1;
                    out.extend(&chars[i..j]);
                    i = j;
                    continue;
                }
            } else if j + 1 < chars.len()
                && chars[j] != '\n'
                && chars[j] != '\''
                && chars[j + 1] == '\''
            {
                out.extend(&chars[i..=i + 2]);
                i += 3;
                continue;
            }
        }
        out.push(c);
        i += 1;
    }
    i
}
