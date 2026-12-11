#![forbid(unsafe_code)]
//! Portable Content-Addressed SHA-256 Toolchain Relocation Tests (`Wave 19 Track 1`).
//!
//! Proves that Noble's strict Lean 4.35 + triple-kernel toolchain verification works cleanly
//! when relocated outside `/nix/store/kwvw84...` via `NOBLE_TOOLCHAIN_DIR` while maintaining
//! 100% cryptographic SHA-256 pinning and directory/symlink hygiene:
//!   1. Positive: relocated `0o755` dir outside `/nix/store/` passes strict SHA-256 + `PinnedRelease` custody.
//!   2. Negative 1: 1-bit tamper on `lean`, `nanoda_bin`, or `libleanshared.so` fails closed.
//!   3. Negative 2: world-writable (`0o777`) or group-writable (`0o775`) relocated dir fails closed.
//!   4. Negative 3: symlinked binary or `.so` in relocated dir fails closed.

use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use noble_pcc::pcc_elf::{
    resolve_and_verify_independent_kernel_tools_with_env,
    resolve_and_verify_lean_toolchain_with_env, resolve_default_lean_bin, LeanTrustOptions,
    ToolchainSearchEnv, DEFAULT_LEAN_BIN, NOBLE_TOOLCHAIN_DIR_ENV, PINNED_CON_RON_435_SHA256,
    PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256,
    PINNED_LEAN_435_BINARY_SHA256, PINNED_LEAN_435_STORE_PREFIX, PINNED_LIBINIT_SHARED_435_SHA256,
    PINNED_LIBLEANSHARED_435_SHA256, PINNED_NANODA_435_SHA256,
};
use noble_pcc::release::custody::{
    CustodyMode, PinnedToolchain, LEGACY_DUAL_KERNEL_TRUST_MODEL, RELEASE_TRUST_MODEL,
};

static ENV_LOCK: Mutex<()> = Mutex::new(());

struct EnvVarGuard {
    key: &'static str,
    prev: Option<std::ffi::OsString>,
}

impl EnvVarGuard {
    fn set(key: &'static str, val: &Path) -> Self {
        let prev = std::env::var_os(key);
        std::env::set_var(key, val);
        Self { key, prev }
    }
}

impl Drop for EnvVarGuard {
    fn drop(&mut self) {
        match &self.prev {
            Some(v) => std::env::set_var(self.key, v),
            None => std::env::remove_var(self.key),
        }
    }
}

struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        #[cfg(unix)]
        {
            let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(0o755));
            let _ = fs::set_permissions(self.0.join("bin"), fs::Permissions::from_mode(0o755));
            let _ = fs::set_permissions(self.0.join("lib"), fs::Permissions::from_mode(0o755));
            let _ = fs::set_permissions(
                self.0.join("lib").join("lean"),
                fs::Permissions::from_mode(0o755),
            );
        }
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(unix)]
fn set_mode(path: &Path, mode: u32) {
    fs::set_permissions(path, fs::Permissions::from_mode(mode))
        .unwrap_or_else(|e| panic!("chmod 0o{mode:o} failed for `{}`: {e}", path.display()));
}

fn stage_file(src: &Path, dst: &Path, mode: u32) {
    if dst.symlink_metadata().is_ok() {
        let _ = fs::remove_file(dst);
    }
    if fs::hard_link(src, dst).is_err() {
        fs::copy(src, dst).unwrap_or_else(|e| {
            panic!("failed staging `{}` -> `{}`: {e}", src.display(), dst.display())
        });
    }
    #[cfg(unix)]
    set_mode(dst, mode);
    #[cfg(not(unix))]
    let _ = mode;
}

fn flip_one_bit(src: &Path, dst: &Path, mode: u32) {
    let mut bytes = fs::read(src).expect("read source binary for 1-bit tamper");
    assert!(!bytes.is_empty(), "source binary must be non-empty");
    let mid = bytes.len() / 2;
    bytes[mid] ^= 0x01;
    if dst.symlink_metadata().is_ok() {
        let _ = fs::remove_file(dst);
    }
    fs::write(dst, &bytes).expect("write 1-bit tampered binary");
    #[cfg(unix)]
    set_mode(dst, mode);
    #[cfg(not(unix))]
    let _ = mode;
}

#[test]
fn portable_toolchain_relocation_positive_and_fail_closed_negatives() {
    let _guard = ENV_LOCK.lock().expect("env lock");
    let src_root = Path::new(PINNED_LEAN_435_STORE_PREFIX);
    if !Path::new(DEFAULT_LEAN_BIN).exists() {
        eprintln!(
            "skipping portable_toolchain_relocation: pinned source `{}` absent on host",
            DEFAULT_LEAN_BIN
        );
        return;
    }

    let reloc_root = std::env::temp_dir().join(format!(
        "noble_w19_reloc_tc_{}",
        std::process::id()
    ));
    let _cleanup = TempDirGuard(reloc_root.clone());
    let _ = fs::remove_dir_all(&reloc_root);

    let bin_dir = reloc_root.join("bin");
    let lib_dir = reloc_root.join("lib");
    let lib_lean_dir = lib_dir.join("lean");
    fs::create_dir_all(&bin_dir).expect("mkdir bin");
    fs::create_dir_all(&lib_lean_dir).expect("mkdir lib/lean");
    #[cfg(unix)]
    {
        set_mode(&reloc_root, 0o755);
        set_mode(&bin_dir, 0o755);
        set_mode(&lib_dir, 0o755);
        set_mode(&lib_lean_dir, 0o755);
    }

    let bins = [
        "lean",
        "leanexport",
        "nanoda_bin",
        "con-ron",
        "leanchecker-paranoid",
    ];
    for name in bins {
        stage_file(&src_root.join("bin").join(name), &bin_dir.join(name), 0o555);
    }
    let libs = ["libleanshared.so", "libInit_shared.so"];
    for name in libs {
        stage_file(
            &src_root.join("lib").join("lean").join(name),
            &lib_lean_dir.join(name),
            0o444,
        );
    }

    let _env = EnvVarGuard::set(NOBLE_TOOLCHAIN_DIR_ENV, &reloc_root);
    let tc_env = ToolchainSearchEnv {
        toolchain_dir: std::env::var_os(NOBLE_TOOLCHAIN_DIR_ENV)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from),
        path_dirs: std::env::var_os("PATH")
            .map(|v| {
                std::env::split_paths(&v)
                    .filter(|d| !d.as_os_str().is_empty())
                    .collect()
            })
            .unwrap_or_default(),
    };
    let strict = LeanTrustOptions::default();

    // 1. POSITIVE: relocated private 0o755 dir outside /nix/store/ MUST pass strict SHA-256 + PinnedRelease custody.
    let resolved_lean = resolve_default_lean_bin(&tc_env);
    assert_eq!(resolved_lean, bin_dir.join("lean"));
    assert!(
        !resolved_lean.to_string_lossy().starts_with("/nix/store/"),
        "relocated lean must live outside /nix/store/: {}",
        resolved_lean.display()
    );

    let tc_raw = resolve_and_verify_lean_toolchain_with_env(&resolved_lean, &strict, &tc_env)
        .expect("relocated pinned Lean 4.35 toolchain MUST pass strict SHA-256 + hygiene");
    assert_eq!(tc_raw.lean_bin, bin_dir.join("lean"));
    assert_eq!(tc_raw.lean_binary_sha256, PINNED_LEAN_435_BINARY_SHA256);
    assert_eq!(tc_raw.libleanshared_sha256, PINNED_LIBLEANSHARED_435_SHA256);
    assert_eq!(tc_raw.libinit_shared_sha256, PINNED_LIBINIT_SHARED_435_SHA256);
    assert!(tc_raw.nix_store_anchored, "hygienic relocated pinned toolchain must satisfy strict anchor check");

    let ind = resolve_and_verify_independent_kernel_tools_with_env(&tc_raw.lean_bin, &strict, &tc_env)
        .expect("relocated independent kernel tools MUST pass strict SHA-256 + hygiene");
    assert_eq!(ind.leanexport_bin, bin_dir.join("leanexport"));
    assert_eq!(ind.leanexport_sha256, PINNED_LEANEXPORT_435_SHA256);
    assert_eq!(ind.nanoda_bin, bin_dir.join("nanoda_bin"));
    assert_eq!(ind.nanoda_sha256, PINNED_NANODA_435_SHA256);
    assert_eq!(ind.con_ron_bin, bin_dir.join("con-ron"));
    assert_eq!(ind.con_ron_sha256, PINNED_CON_RON_435_SHA256);
    assert_eq!(ind.leanchecker_paranoid_bin, bin_dir.join("leanchecker-paranoid"));
    assert_eq!(
        ind.leanchecker_paranoid_sha256,
        PINNED_LEANCHECKER_PARANOID_435_SHA256
    );

    let pinned = PinnedToolchain::verify_default(&strict, &tc_env)
        .expect("PinnedToolchain::verify_default MUST succeed on relocated NOBLE_TOOLCHAIN_DIR");
    assert_eq!(pinned.lean_bin(), bin_dir.join("lean"));
    assert_eq!(pinned.lean_binary_sha256(), PINNED_LEAN_435_BINARY_SHA256);
    assert_eq!(pinned.nanoda_sha256(), PINNED_NANODA_435_SHA256);
    assert_eq!(pinned.con_ron_sha256(), PINNED_CON_RON_435_SHA256);
    assert_eq!(
        pinned.leanchecker_paranoid_sha256(),
        PINNED_LEANCHECKER_PARANOID_435_SHA256
    );

    match PinnedToolchain::classify_with_env(Path::new(DEFAULT_LEAN_BIN), &strict, &tc_env)
        .expect("classify via NOBLE_TOOLCHAIN_DIR MUST succeed")
    {
        CustodyMode::PinnedRelease(mode_tc) => {
            assert_eq!(mode_tc.lean_bin(), bin_dir.join("lean"));
            assert_eq!(
                LEGACY_DUAL_KERNEL_TRUST_MODEL,
                "lean4.35+nanoda-8MB+leanchecker-paranoid"
            );
            assert_eq!(
                RELEASE_TRUST_MODEL,
                "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid"
            );
        }
        CustodyMode::DevUnpinned { reason, .. } => {
            panic!("relocated pinned toolchain unexpectedly downgraded to DevUnpinned: {reason}");
        }
    }

    // 2. NEGATIVE 1: 1-bit tampered binary in relocated dir MUST be rejected fail-closed!
    flip_one_bit(&src_root.join("bin").join("lean"), &bin_dir.join("lean"), 0o555);
    let tamper_lean = resolve_and_verify_lean_toolchain_with_env(&resolved_lean, &strict, &tc_env)
        .expect_err("1-bit tampered lean binary MUST fail closed");
    assert_eq!(tamper_lean.code, "E_PCC_LEAN_BINARY_MISMATCH");
    let tamper_custody = PinnedToolchain::verify_default(&strict, &tc_env)
        .expect_err("PinnedToolchain::verify_default MUST reject 1-bit tampered lean");
    assert_eq!(tamper_custody.code, "E_RELEASE_TOOLCHAIN_VERIFY_FAILED");
    stage_file(&src_root.join("bin").join("lean"), &bin_dir.join("lean"), 0o555);

    flip_one_bit(
        &src_root.join("bin").join("nanoda_bin"),
        &bin_dir.join("nanoda_bin"),
        0o555,
    );
    let tamper_nanoda = PinnedToolchain::verify_default(&strict, &tc_env)
        .expect_err("1-bit tampered nanoda_bin MUST fail closed");
    assert_eq!(tamper_nanoda.code, "E_RELEASE_INDEPENDENT_TOOLS_FAILED");
    assert!(
        tamper_nanoda.message.contains("E_PCC_INDEPENDENT_KERNEL_FAILED"),
        "unexpected error: {}",
        tamper_nanoda.message
    );
    stage_file(
        &src_root.join("bin").join("nanoda_bin"),
        &bin_dir.join("nanoda_bin"),
        0o555,
    );

    flip_one_bit(
        &src_root.join("lib").join("lean").join("libleanshared.so"),
        &lib_lean_dir.join("libleanshared.so"),
        0o444,
    );
    let tamper_lib = resolve_and_verify_lean_toolchain_with_env(&resolved_lean, &strict, &tc_env)
        .expect_err("1-bit tampered libleanshared.so MUST fail closed");
    assert_eq!(tamper_lib.code, "E_PCC_LIBLEANSHARED_MISMATCH");
    stage_file(
        &src_root.join("lib").join("lean").join("libleanshared.so"),
        &lib_lean_dir.join("libleanshared.so"),
        0o444,
    );

    // 3. NEGATIVE 2: world-writable (0o777) & group-writable (0o775) relocated dir MUST fail closed!
    #[cfg(unix)]
    {
        set_mode(&reloc_root, 0o777);
        let ww_err = resolve_and_verify_lean_toolchain_with_env(&resolved_lean, &strict, &tc_env)
            .expect_err("world-writable 0o777 relocated toolchain root MUST fail closed");
        assert_eq!(ww_err.code, "E_PCC_LEAN_UNANCHORED_PATH");
        let ww_custody = PinnedToolchain::verify_default(&strict, &tc_env)
            .expect_err("PinnedToolchain MUST reject 0o777 relocated dir");
        assert_eq!(ww_custody.code, "E_RELEASE_TOOLCHAIN_VERIFY_FAILED");
        set_mode(&reloc_root, 0o755);

        set_mode(&bin_dir, 0o775);
        let gw_err = resolve_and_verify_lean_toolchain_with_env(&resolved_lean, &strict, &tc_env)
            .expect_err("group-writable 0o775 bin dir MUST fail closed");
        assert_eq!(gw_err.code, "E_PCC_LEAN_UNANCHORED_PATH");
        set_mode(&bin_dir, 0o755);

        // 4. NEGATIVE 3: symlinked .so or binary inside relocated dir MUST fail closed!
        let so_path = lib_lean_dir.join("libleanshared.so");
        fs::remove_file(&so_path).expect("rm libleanshared.so");
        std::os::unix::fs::symlink(
            src_root.join("lib").join("lean").join("libleanshared.so"),
            &so_path,
        )
        .expect("symlink libleanshared.so");
        let sym_err = resolve_and_verify_lean_toolchain_with_env(&resolved_lean, &strict, &tc_env)
            .expect_err("symlinked libleanshared.so in relocated dir MUST fail closed");
        assert_eq!(sym_err.code, "E_PCC_LEAN_UNANCHORED_PATH");
    }
}
