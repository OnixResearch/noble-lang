#![forbid(unsafe_code)]
//! Option-B Release Toolchain Custody & Pinned Constants (`crates/noble-pcc/src/release/custody.rs`).
//!
//! Enforces:
//! 1. `PinnedToolchain`: exact compiled-in SHA-256 + `/nix/store/` anchoring for `lean`,
//!    `libleanshared`, `libInit_shared`, `leanexport`, `nanoda_bin` (strict 8 MiB stack),
//!    `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`, rejecting ANY
//!    `--allow-unpinned-*` flag or custom SHA override (`CustodyMode::DevUnpinned` only).
//! 2. Zero untrusted `.olean` compilation or disk base-cache custody inside `noble-pcc`
//!    (Option A `.olean` `AdmittedBaseClosure` / `ReleaseBasePin` / `SourceSnapshot` live in
//!    `noble-pcc-legacy::release::custody`).

use std::fmt;
use std::path::{Path, PathBuf};

use crate::pcc_elf::{
    resolve_and_verify_independent_kernel_tools_with_env, resolve_and_verify_lean_toolchain_with_env,
    resolve_default_lean_bin, LeanTrustOptions, PccElfError, ToolchainSearchEnv,
    VerifiedIndependentKernelTools, PINNED_CON_RON_435_SHA256,
    PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256,
    PINNED_LEAN_435_BINARY_SHA256, PINNED_LIBINIT_SHARED_435_SHA256,
    PINNED_LIBLEANSHARED_435_SHA256, PINNED_NANODA_435_SHA256,
};

/// Historical dual-kernel trust model label (pre-con-ron v1 receipts; rejected by v2 policy).
pub const LEGACY_DUAL_KERNEL_TRUST_MODEL: &str = "lean4.35+nanoda-8MB+leanchecker-paranoid";

/// Canonical triple-kernel release trust model label minted ONLY when ALL release custody +
/// `ExportDag` + `nanoda_bin` (strict 8 MiB) + `con-ron --verified --jobs=1` +
/// `leanchecker-paranoid --fresh` checks pass.
pub const RELEASE_TRUST_MODEL: &str =
    "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid";

/// Strict `nanoda_bin` stack limit (8 MiB, non-negotiable).
pub const RELEASE_NANODA_STACK_BYTES: u64 = 8_388_608;

/// Exhaustive permitted Lean kernel axioms for release certification.
pub const RELEASE_PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Domain separation tag for canonical source-closure BLAKE3 digests.
pub const SOURCE_CLOSURE_DOMAIN: &str = "noble-pcc-release-source-closure/v1";

/// Domain separation tag for canonical base-closure BLAKE3 digests.
pub const BASE_CLOSURE_DOMAIN: &str = "noble-pcc-release-base-closure/v1";

/// Compiled-in StoreWorld source closure digest (referenced by `noble-lower` & `noble-embed`).
pub const PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD: &str =
    "618f40225a03c4e66f4edb3c7ecb5a8f6ab1ca7d316aec6671965ffeeb4419e7";

/// Compiled-in StoreWorldRegalloc source closure digest (referenced by `noble-lower` & `noble-embed`).
pub const PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC: &str =
    "6d23e023f6647e2cf82358396c5676efd87cea33de3c800c9f2824e8c30d28a6";

/// Structured fail-closed denial returned by the release custody and checker pipeline.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseDenial {
    pub code: &'static str,
    pub message: String,
}

impl ReleaseDenial {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for ReleaseDenial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for ReleaseDenial {}

impl From<ReleaseDenial> for PccElfError {
    fn from(denial: ReleaseDenial) -> Self {
        PccElfError::new(denial.code, denial.message)
    }
}

/// Classification of a toolchain invocation: ONLY `PinnedRelease(PinnedToolchain)` can instantiate
/// `ReleaseChecker`. Any `--allow-unpinned-*` flag or custom SHA override produces `DevUnpinned`,
/// NEVER `PinnedToolchain`.
#[derive(Clone, Debug)]
pub enum CustodyMode {
    PinnedRelease(PinnedToolchain),
    DevUnpinned {
        reason: String,
        lean_bin: PathBuf,
        lean_binary_sha256: String,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct PinnedToolchainInner {
    lean_bin: PathBuf,
    lean_binary_sha256: String,
    libleanshared_sha256: String,
    libinit_shared_sha256: String,
    leanexport_bin: PathBuf,
    leanexport_sha256: String,
    nanoda_bin: PathBuf,
    nanoda_sha256: String,
    nanoda_stack_bytes: u64,
    con_ron_bin: PathBuf,
    con_ron_sha256: String,
    leanchecker_paranoid_bin: PathBuf,
    leanchecker_paranoid_sha256: String,
}

/// Cryptographically pinned Lean 4.35 + `libleanshared` + `libInit_shared` + `leanexport` +
/// `nanoda_bin` (8 MiB) + `con-ron` (`--verified`) + `leanchecker-paranoid --fresh` release
/// toolchain.
///
/// Private fields, NO `Deserialize`, NO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedToolchain {
    inner: Box<PinnedToolchainInner>,
}

impl PinnedToolchain {
    /// Rejects any `--allow-unpinned-*` flag or custom SHA override; returns `Some(reason)` if
    /// `trust` is NOT eligible for release custody. Exhaustively destructures `LeanTrustOptions`
    /// with ZERO `..` wildcards.
    pub fn unpinned_reason(trust: &LeanTrustOptions) -> Option<String> {
        let LeanTrustOptions {
            ref expected_lean_sha256,
            ref expected_libleanshared_sha256,
            allow_unpinned_lean,
            allow_unpinned_semantics,
            expected_source_closure: _,
            expected_olean_blake3: _,
            require_pinned_oleans: _,
            allow_unpinned_base_cache,
        } = *trust;

        if allow_unpinned_lean {
            return Some("--allow-unpinned-lean is forbidden for release custody".to_string());
        }
        if allow_unpinned_semantics {
            return Some("--allow-unpinned-semantics is forbidden for release custody".to_string());
        }
        if allow_unpinned_base_cache {
            return Some("--allow-unpinned-base-cache is forbidden for release custody".to_string());
        }
        if expected_lean_sha256.is_some() {
            return Some(
                "custom --expected-lean-sha256 override is forbidden for release custody"
                    .to_string(),
            );
        }
        if expected_libleanshared_sha256.is_some() {
            return Some(
                "custom --expected-libleanshared-sha256 override is forbidden for release custody"
                    .to_string(),
            );
        }
        None
    }

    pub fn verify_default(trust: &LeanTrustOptions, env: &ToolchainSearchEnv) -> Result<Self, ReleaseDenial> { Self::verify_with_env(&resolve_default_lean_bin(env), trust, env) }
    pub fn verify(lean_bin: &Path, trust: &LeanTrustOptions) -> Result<Self, ReleaseDenial> { Self::verify_with_env(lean_bin, trust, &ToolchainSearchEnv::default()) }
    pub fn verify_with_env(lean_bin: &Path, trust: &LeanTrustOptions, env: &ToolchainSearchEnv) -> Result<Self, ReleaseDenial> {
        if let Some(reason) = Self::unpinned_reason(trust) {
            return Err(ReleaseDenial::new("E_RELEASE_UNPINNED_TOOLCHAIN", reason));
        }

        let tc = resolve_and_verify_lean_toolchain_with_env(lean_bin, trust, env)
            .map_err(|e| ReleaseDenial::new("E_RELEASE_TOOLCHAIN_VERIFY_FAILED", e.to_string()))?;
        let ind = resolve_and_verify_independent_kernel_tools_with_env(&tc.lean_bin, trust, env)
            .map_err(|e| ReleaseDenial::new("E_RELEASE_INDEPENDENT_TOOLS_FAILED", e.to_string()))?;

        if !tc.nix_store_anchored {
            return Err(ReleaseDenial::new(
                "E_RELEASE_UNPINNED_TOOLCHAIN",
                "Lean 4.35 binary failed immutable /nix/store/ or hygienic directory anchoring",
            ));
        }
        let VerifiedIndependentKernelTools {
            leanexport_bin,
            leanexport_sha256,
            nanoda_bin,
            nanoda_sha256,
            con_ron_bin,
            con_ron_sha256,
            leanchecker_paranoid_bin,
            leanchecker_paranoid_sha256,
        } = ind;

        for (label, actual, expected) in [
            ("lean binary", tc.lean_binary_sha256.as_str(), PINNED_LEAN_435_BINARY_SHA256),
            ("libleanshared", tc.libleanshared_sha256.as_str(), PINNED_LIBLEANSHARED_435_SHA256),
            ("libInit_shared", tc.libinit_shared_sha256.as_str(), PINNED_LIBINIT_SHARED_435_SHA256),
            ("leanexport", leanexport_sha256.as_str(), PINNED_LEANEXPORT_435_SHA256),
            ("nanoda_bin", nanoda_sha256.as_str(), PINNED_NANODA_435_SHA256),
            ("con-ron", con_ron_sha256.as_str(), PINNED_CON_RON_435_SHA256),
            ("leanchecker-paranoid", leanchecker_paranoid_sha256.as_str(), PINNED_LEANCHECKER_PARANOID_435_SHA256),
        ] {
            if actual != expected {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_UNPINNED_TOOLCHAIN",
                    format!("{label} SHA-256 `{actual}` disagrees with compiled-in pin `{expected}`"),
                ));
            }
        }

        Ok(Self {
            inner: Box::new(PinnedToolchainInner {
                lean_bin: tc.lean_bin,
                lean_binary_sha256: tc.lean_binary_sha256,
                libleanshared_sha256: tc.libleanshared_sha256,
                libinit_shared_sha256: tc.libinit_shared_sha256,
                leanexport_bin,
                leanexport_sha256,
                nanoda_bin,
                nanoda_sha256,
                nanoda_stack_bytes: RELEASE_NANODA_STACK_BYTES,
                con_ron_bin,
                con_ron_sha256,
                leanchecker_paranoid_bin,
                leanchecker_paranoid_sha256,
            }),
        })
    }

    /// Classify a toolchain invocation into either `CustodyMode::PinnedRelease(PinnedToolchain)`
    /// or `CustodyMode::DevUnpinned` (for `--allow-unpinned-*` / custom SHA overrides).
    pub fn classify(lean_bin: &Path, trust: &LeanTrustOptions) -> Result<CustodyMode, ReleaseDenial> {
        Self::classify_with_env(lean_bin, trust, &ToolchainSearchEnv::default())
    }

    pub fn classify_with_env(lean_bin: &Path, trust: &LeanTrustOptions, env: &ToolchainSearchEnv) -> Result<CustodyMode, ReleaseDenial> {
        if let Some(reason) = Self::unpinned_reason(trust) {
            let tc = resolve_and_verify_lean_toolchain_with_env(lean_bin, trust, env).map_err(|e| {
                ReleaseDenial::new("E_RELEASE_TOOLCHAIN_VERIFY_FAILED", e.to_string())
            })?;
            return Ok(CustodyMode::DevUnpinned {
                reason,
                lean_bin: tc.lean_bin,
                lean_binary_sha256: tc.lean_binary_sha256,
            });
        }
        Ok(CustodyMode::PinnedRelease(Self::verify_with_env(lean_bin, trust, env)?))
    }

    #[cfg(test)]
    pub(crate) fn pinned_for_test() -> Self {
        let env = ToolchainSearchEnv {
            toolchain_dir: std::env::var_os(crate::pcc_elf::NOBLE_TOOLCHAIN_DIR_ENV)
                .filter(|v| !v.is_empty())
                .map(PathBuf::from),
            path_dirs: std::env::var_os("PATH")
                .map(|v| std::env::split_paths(&v).filter(|d| !d.as_os_str().is_empty()).collect())
                .unwrap_or_default(),
        };
        let lean_bin = resolve_default_lean_bin(&env);
        let tool = |name: &str| {
            crate::pcc_elf::resolve_portable_tool_path(name, None, Some(&lean_bin), &env)
        };
        Self {
            inner: Box::new(PinnedToolchainInner {
                leanexport_bin: tool("leanexport"),
                nanoda_bin: tool("nanoda_bin"),
                con_ron_bin: tool("con-ron"),
                leanchecker_paranoid_bin: tool("leanchecker-paranoid"),
                lean_bin,
                lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
                libleanshared_sha256: PINNED_LIBLEANSHARED_435_SHA256.to_string(),
                libinit_shared_sha256: PINNED_LIBINIT_SHARED_435_SHA256.to_string(),
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                nanoda_stack_bytes: RELEASE_NANODA_STACK_BYTES,
                con_ron_sha256: PINNED_CON_RON_435_SHA256.to_string(),
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
            }),
        }
    }

    pub fn lean_bin(&self) -> &Path { &self.inner.lean_bin }
    pub fn lean_binary_sha256(&self) -> &str { &self.inner.lean_binary_sha256 }
    pub fn libleanshared_sha256(&self) -> &str { &self.inner.libleanshared_sha256 }
    pub fn libinit_shared_sha256(&self) -> &str { &self.inner.libinit_shared_sha256 }
    pub fn leanexport_bin(&self) -> &Path { &self.inner.leanexport_bin }
    pub fn leanexport_sha256(&self) -> &str { &self.inner.leanexport_sha256 }
    pub fn nanoda_bin(&self) -> &Path { &self.inner.nanoda_bin }
    pub fn nanoda_sha256(&self) -> &str { &self.inner.nanoda_sha256 }
    pub fn nanoda_stack_bytes(&self) -> u64 { self.inner.nanoda_stack_bytes }
    pub fn con_ron_bin(&self) -> &Path { &self.inner.con_ron_bin }
    pub fn con_ron_sha256(&self) -> &str { &self.inner.con_ron_sha256 }
    pub fn leanchecker_paranoid_bin(&self) -> &Path { &self.inner.leanchecker_paranoid_bin }
    pub fn leanchecker_paranoid_sha256(&self) -> &str { &self.inner.leanchecker_paranoid_sha256 }
}
