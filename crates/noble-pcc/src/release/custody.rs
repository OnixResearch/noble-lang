use crate::pcc_elf::{
    resolve_and_verify_independent_kernel_tools_with_env,
    resolve_and_verify_lean_toolchain_with_env, resolve_default_lean_bin, LeanTrustOptions,
    PccElfError, ToolchainSearchEnv, VerifiedIndependentKernelTools, PINNED_CON_RON_435_BLAKE3,
    PINNED_CON_RON_435_SHA256, PINNED_LEANCHECKER_PARANOID_435_BLAKE3,
    PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_BLAKE3,
    PINNED_LEANEXPORT_435_SHA256, PINNED_LEAN_435_BINARY_BLAKE3, PINNED_LEAN_435_BINARY_SHA256,
    PINNED_LIBINIT_SHARED_435_BLAKE3, PINNED_LIBINIT_SHARED_435_SHA256,
    PINNED_LIBLEANSHARED_435_BLAKE3, PINNED_LIBLEANSHARED_435_SHA256, PINNED_NANODA_435_BLAKE3,
    PINNED_NANODA_435_SHA256,
};
use std::{
    fmt,
    path::{Path, PathBuf},
};
pub const RELEASE_TRUST_MODEL: &str = "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid";
pub const LEGACY_DUAL_KERNEL_TRUST_MODEL: &str = "lean4.35+nanoda-8MB+leanchecker-paranoid";
pub const PCC_LEAF_RECEIPT_SCHEMA: &str = "noble-pcc-leaf-verify/v1";
pub const PCC_LINKED_RECEIPT_SCHEMA: &str = "noble-pcc-linked-verify/v1";
pub const PCC_STORE_WORLD_RECEIPT_SCHEMA: &str = "noble-pcc-store-world-verify/v1";
pub const PCC_REGALLOC_RECEIPT_SCHEMA: &str = "noble-pcc-store-world-regalloc-verify/v1";
pub const PCC_SW_STORE_PORTABLE_SPEC_DOMAIN: &str = "noble-sw-store-portable-spec/v1";
pub const PCC_SW_STORE_CANONICAL_CONTRACT_NAME: &str = "noble-sw-store-canonical-contract/v1";
pub const RELEASE_NANODA_STACK_BYTES: u64 = 8_388_608;
pub const RELEASE_PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
pub const SOURCE_CLOSURE_DOMAIN: &str = "noble-pcc-release-source-closure/v1";
pub const DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS: u64 = 600_000;
pub const PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD: &str =
    "62b8a2c29c59cee4ee9dcbdc59c2411d553e2e78dc58b461eb36ffa466197852";
pub const PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC: &str =
    "6d23e023f6647e2cf82358396c5676efd87cea33de3c800c9f2824e8c30d28a6";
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
    fn from(d: ReleaseDenial) -> Self {
        PccElfError::new(d.code, d.message)
    }
}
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
    lean_binary_blake3: String,
    lean_binary_sha256: String,
    libleanshared_blake3: String,
    libleanshared_sha256: String,
    libinit_shared_blake3: String,
    libinit_shared_sha256: String,
    leanexport_bin: PathBuf,
    leanexport_blake3: String,
    leanexport_sha256: String,
    nanoda_bin: PathBuf,
    nanoda_blake3: String,
    nanoda_sha256: String,
    nanoda_stack_bytes: u64,
    con_ron_bin: PathBuf,
    con_ron_blake3: String,
    con_ron_sha256: String,
    leanchecker_paranoid_bin: PathBuf,
    leanchecker_paranoid_blake3: String,
    leanchecker_paranoid_sha256: String,
}
macro_rules! tc_getters {
    ($($k:ident $n:ident);* $(;)?) => {
        $( tc_getters!(@1 $k $n); )*
    };
    (@1 path $n:ident) => {
        pub fn $n(&self) -> &Path {
            &self.inner.$n
        }
    };
    (@1 str $n:ident) => {
        pub fn $n(&self) -> &str {
            &self.inner.$n
        }
    };
    (@1 u64 $n:ident) => {
        pub fn $n(&self) -> u64 {
            self.inner.$n
        }
    };
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedToolchain {
    inner: Box<PinnedToolchainInner>,
}
impl PinnedToolchain {
    pub fn unpinned_reason(trust: &LeanTrustOptions) -> Option<String> {
        let LeanTrustOptions {
            ref expected_lean_blake3,
            ref expected_libleanshared_blake3,
            ref expected_lean_sha256,
            ref expected_libleanshared_sha256,
            allow_unpinned_lean,
            allow_unpinned_semantics,
            expected_source_closure: _,
            expected_olean_blake3: _,
            require_pinned_oleans: _,
            allow_unpinned_base_cache,
        } = *trust;
        [
            (allow_unpinned_lean, "--allow-unpinned-lean"),
            (allow_unpinned_semantics, "--allow-unpinned-semantics"),
            (allow_unpinned_base_cache, "--allow-unpinned-base-cache"),
            (
                expected_lean_blake3.is_some(),
                "custom --expected-lean-blake3 override",
            ),
            (
                expected_libleanshared_blake3.is_some(),
                "custom --expected-libleanshared-blake3 override",
            ),
            (
                expected_lean_sha256.is_some(),
                "custom --expected-lean-sha256 override",
            ),
            (
                expected_libleanshared_sha256.is_some(),
                "custom --expected-libleanshared-sha256 override",
            ),
        ]
        .into_iter()
        .find_map(|(bad, lbl)| bad.then(|| format!("{lbl} is forbidden for release custody")))
    }
    pub fn verify_default(
        trust: &LeanTrustOptions,
        env: &ToolchainSearchEnv,
    ) -> Result<Self, ReleaseDenial> {
        Self::verify_with_env(&resolve_default_lean_bin(env), trust, env)
    }
    pub fn verify(lean_bin: &Path, trust: &LeanTrustOptions) -> Result<Self, ReleaseDenial> {
        Self::verify_with_env(lean_bin, trust, &ToolchainSearchEnv::default())
    }
    pub fn verify_with_env(
        lean_bin: &Path,
        trust: &LeanTrustOptions,
        env: &ToolchainSearchEnv,
    ) -> Result<Self, ReleaseDenial> {
        if let Some(reason) = Self::unpinned_reason(trust) {
            return Err(ReleaseDenial::new("E_RELEASE_UNPINNED_TOOLCHAIN", reason));
        }
        let tc = resolve_and_verify_lean_toolchain_with_env(lean_bin, trust, env)
            .map_err(|e| ReleaseDenial::new("E_RELEASE_TOOLCHAIN_VERIFY_FAILED", e.to_string()))?;
        let VerifiedIndependentKernelTools {
            leanexport_bin,
            leanexport_blake3,
            leanexport_sha256,
            nanoda_bin,
            nanoda_blake3,
            nanoda_sha256,
            con_ron_bin,
            con_ron_blake3,
            con_ron_sha256,
            leanchecker_paranoid_bin,
            leanchecker_paranoid_blake3,
            leanchecker_paranoid_sha256,
        } = resolve_and_verify_independent_kernel_tools_with_env(&tc.lean_bin, trust, env)
            .map_err(|e| ReleaseDenial::new("E_RELEASE_INDEPENDENT_TOOLS_FAILED", e.to_string()))?;
        let pins = [
            (&tc.lean_binary_blake3, PINNED_LEAN_435_BINARY_BLAKE3),
            (&tc.lean_binary_sha256, PINNED_LEAN_435_BINARY_SHA256),
            (&tc.libleanshared_blake3, PINNED_LIBLEANSHARED_435_BLAKE3),
            (&tc.libleanshared_sha256, PINNED_LIBLEANSHARED_435_SHA256),
            (&tc.libinit_shared_blake3, PINNED_LIBINIT_SHARED_435_BLAKE3),
            (&tc.libinit_shared_sha256, PINNED_LIBINIT_SHARED_435_SHA256),
            (&leanexport_blake3, PINNED_LEANEXPORT_435_BLAKE3),
            (&leanexport_sha256, PINNED_LEANEXPORT_435_SHA256),
            (&nanoda_blake3, PINNED_NANODA_435_BLAKE3),
            (&nanoda_sha256, PINNED_NANODA_435_SHA256),
            (&con_ron_blake3, PINNED_CON_RON_435_BLAKE3),
            (&con_ron_sha256, PINNED_CON_RON_435_SHA256),
            (
                &leanchecker_paranoid_blake3,
                PINNED_LEANCHECKER_PARANOID_435_BLAKE3,
            ),
            (
                &leanchecker_paranoid_sha256,
                PINNED_LEANCHECKER_PARANOID_435_SHA256,
            ),
        ]
        .map(|(a, b)| {
            noble_pcc_elf_core::tcb_parsers::release_checker_core::exact_bytes_eq(
                a.as_bytes(),
                b.as_bytes(),
            )
        });
        noble_pcc_elf_core::tcb_parsers::release_checker_core::validate_pinned_toolchain_custody(
            false,
            tc.nix_store_anchored,
            &pins,
        )
        .map_err(|e| {
            ReleaseDenial::new(
                "E_RELEASE_UNPINNED_TOOLCHAIN",
                format!("compiled-in toolchain pin custody failed: {e:?}"),
            )
        })?;
        Ok(Self {
            inner: Box::new(PinnedToolchainInner {
                lean_bin: tc.lean_bin,
                lean_binary_blake3: tc.lean_binary_blake3,
                lean_binary_sha256: tc.lean_binary_sha256,
                libleanshared_blake3: tc.libleanshared_blake3,
                libleanshared_sha256: tc.libleanshared_sha256,
                libinit_shared_blake3: tc.libinit_shared_blake3,
                libinit_shared_sha256: tc.libinit_shared_sha256,
                leanexport_bin,
                leanexport_blake3,
                leanexport_sha256,
                nanoda_bin,
                nanoda_blake3,
                nanoda_sha256,
                nanoda_stack_bytes: RELEASE_NANODA_STACK_BYTES,
                con_ron_bin,
                con_ron_blake3,
                con_ron_sha256,
                leanchecker_paranoid_bin,
                leanchecker_paranoid_blake3,
                leanchecker_paranoid_sha256,
            }),
        })
    }
    pub fn classify(
        lean_bin: &Path,
        trust: &LeanTrustOptions,
    ) -> Result<CustodyMode, ReleaseDenial> {
        Self::classify_with_env(lean_bin, trust, &ToolchainSearchEnv::default())
    }
    pub fn classify_with_env(
        lean_bin: &Path,
        trust: &LeanTrustOptions,
        env: &ToolchainSearchEnv,
    ) -> Result<CustodyMode, ReleaseDenial> {
        if let Some(reason) = Self::unpinned_reason(trust) {
            let tc =
                resolve_and_verify_lean_toolchain_with_env(lean_bin, trust, env).map_err(|e| {
                    ReleaseDenial::new("E_RELEASE_TOOLCHAIN_VERIFY_FAILED", e.to_string())
                })?;
            return Ok(CustodyMode::DevUnpinned {
                reason,
                lean_bin: tc.lean_bin,
                lean_binary_sha256: tc.lean_binary_sha256,
            });
        }
        Ok(CustodyMode::PinnedRelease(Self::verify_with_env(
            lean_bin, trust, env,
        )?))
    }
    tc_getters!(
        path lean_bin;
        str lean_binary_blake3;
        str lean_binary_sha256;
        str libleanshared_blake3;
        str libleanshared_sha256;
        str libinit_shared_blake3;
        str libinit_shared_sha256;
        path leanexport_bin;
        str leanexport_blake3;
        str leanexport_sha256;
        path nanoda_bin;
        str nanoda_blake3;
        str nanoda_sha256;
        u64 nanoda_stack_bytes;
        path con_ron_bin;
        str con_ron_blake3;
        str con_ron_sha256;
        path leanchecker_paranoid_bin;
        str leanchecker_paranoid_blake3;
        str leanchecker_paranoid_sha256;
    );
}
