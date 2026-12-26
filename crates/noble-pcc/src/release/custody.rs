use super::dn;
use crate::pcc_elf::*;
use noble_pcc_elf_core::tcb_parsers::release_checker_core::{
    exact_bytes_eq, validate_pinned_toolchain_custody,
};
use std::{
    fmt,
    path::{Path, PathBuf},
};
type S = String;
type SS = &'static str;
type CRes<T> = Result<T, ReleaseDenial>;
macro_rules! pstr {
    ($($n:ident = $v:literal),+ $(,)?) => { $(pub const $n: SS = $v;)+ };
}
pub const RELEASE_TRUST_MODEL: &str = "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid";
pstr!(
    LEGACY_DUAL_KERNEL_TRUST_MODEL = "lean4.35+nanoda-8MB+leanchecker-paranoid",
    PCC_LEAF_RECEIPT_SCHEMA = "noble-pcc-leaf-verify/v1",
    PCC_LINKED_RECEIPT_SCHEMA = "noble-pcc-linked-verify/v1",
    PCC_STORE_WORLD_RECEIPT_SCHEMA = "noble-pcc-store-world-verify/v1",
    PCC_REGALLOC_RECEIPT_SCHEMA = "noble-pcc-store-world-regalloc-verify/v1",
    PCC_SW_STORE_PORTABLE_SPEC_DOMAIN = "noble-sw-store-portable-spec/v1",
    PCC_SW_STORE_CANONICAL_CONTRACT_NAME = "noble-sw-store-canonical-contract/v1",
    SOURCE_CLOSURE_DOMAIN = "noble-pcc-release-source-closure/v1",
    PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD =
        "62b8a2c29c59cee4ee9dcbdc59c2411d553e2e78dc58b461eb36ffa466197852",
    PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC =
        "6d23e023f6647e2cf82358396c5676efd87cea33de3c800c9f2824e8c30d28a6",
);
pub const RELEASE_NANODA_STACK_BYTES: u64 = 8_388_608;
pub const RELEASE_PERMITTED_AXIOMS: [SS; 3] = ["propext", "Classical.choice", "Quot.sound"];
pub const DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS: u64 = 600_000;
const E_UNP: SS = "E_RELEASE_UNPINNED_TOOLCHAIN";
const E_TCV: SS = "E_RELEASE_TOOLCHAIN_VERIFY_FAILED";
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseDenial {
    pub code: SS,
    pub message: S,
}
impl ReleaseDenial {
    pub fn new(code: SS, message: impl Into<S>) -> Self {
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
        Self::new(d.code, d.message)
    }
}
#[derive(Clone, Debug)]
pub enum CustodyMode {
    PinnedRelease(PinnedToolchain),
    DevUnpinned {
        reason: S,
        lean_bin: PathBuf,
        lean_binary_sha256: S,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
struct TcInner {
    lean: VerifiedLeanToolchain,
    tools: VerifiedIndependentKernelTools,
}
macro_rules! tc_get {
    (path $s:ident [$($n:ident),+]; $($r:tt)*) => {
        $(pub fn $n(&self) -> &Path { &self.inner.$s.$n })+
        tc_get!($($r)*);
    };
    (str $s:ident [$($n:ident),+]; $($r:tt)*) => {
        $(pub fn $n(&self) -> &str { &self.inner.$s.$n })+
        tc_get!($($r)*);
    };
    () => {};
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedToolchain {
    inner: Box<TcInner>,
}
impl PinnedToolchain {
    pub fn unpinned_reason(trust: &LeanTrustOptions) -> Option<S> {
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
            (allow_unpinned_lean, "unpinned-lean"),
            (allow_unpinned_semantics, "unpinned-semantics"),
            (allow_unpinned_base_cache, "unpinned-base-cache"),
            (expected_lean_blake3.is_some(), "lean-b3"),
            (expected_libleanshared_blake3.is_some(), "liblean-b3"),
            (expected_lean_sha256.is_some(), "lean-sha256"),
            (expected_libleanshared_sha256.is_some(), "liblean-sha256"),
        ]
        .into_iter()
        .find_map(|(bad, l)| bad.then(|| format!("{l} forbidden")))
    }
    pub fn verify_default(t: &LeanTrustOptions, e: &ToolchainSearchEnv) -> CRes<Self> {
        Self::verify_with_env(&resolve_default_lean_bin(e), t, e)
    }
    pub fn verify(b: &Path, t: &LeanTrustOptions) -> CRes<Self> {
        Self::verify_with_env(b, t, &ToolchainSearchEnv::default())
    }
    pub fn verify_with_env(b: &Path, t: &LeanTrustOptions, e: &ToolchainSearchEnv) -> CRes<Self> {
        if let Some(r) = Self::unpinned_reason(t) {
            return Err(dn(E_UNP, r));
        }
        let lean = resolve_and_verify_lean_toolchain_with_env(b, t, e)
            .map_err(|x| dn(E_TCV, x.to_string()))?;
        let tools = resolve_and_verify_independent_kernel_tools_with_env(&lean.lean_bin, t, e)
            .map_err(|x| dn("E_RELEASE_INDEPENDENT_TOOLS_FAILED", x.to_string()))?;
        let (l, k) = (&lean, &tools);
        macro_rules! pp {
            ($($o:expr => $b:ident, $s:ident => $pb:ident, $ps:ident);+) => {
                [$((&$o.$b, $pb), (&$o.$s, $ps)),+]
            };
        }
        let pins = pp!(
            l => lean_binary_blake3, lean_binary_sha256 => PINNED_LEAN_435_BINARY_BLAKE3, PINNED_LEAN_435_BINARY_SHA256;
            l => libleanshared_blake3, libleanshared_sha256 => PINNED_LIBLEANSHARED_435_BLAKE3, PINNED_LIBLEANSHARED_435_SHA256;
            l => libinit_shared_blake3, libinit_shared_sha256 => PINNED_LIBINIT_SHARED_435_BLAKE3, PINNED_LIBINIT_SHARED_435_SHA256;
            k => leanexport_blake3, leanexport_sha256 => PINNED_LEANEXPORT_435_BLAKE3, PINNED_LEANEXPORT_435_SHA256;
            k => nanoda_blake3, nanoda_sha256 => PINNED_NANODA_435_BLAKE3, PINNED_NANODA_435_SHA256;
            k => con_ron_blake3, con_ron_sha256 => PINNED_CON_RON_435_BLAKE3, PINNED_CON_RON_435_SHA256;
            k => leanchecker_paranoid_blake3, leanchecker_paranoid_sha256 => PINNED_LEANCHECKER_PARANOID_435_BLAKE3, PINNED_LEANCHECKER_PARANOID_435_SHA256
        )
        .map(|(a, p)| exact_bytes_eq(a.as_bytes(), p.as_bytes()));
        validate_pinned_toolchain_custody(false, lean.nix_store_anchored, &pins)
            .map_err(|x| dn(E_UNP, format!("{x:?}")))?;
        Ok(Self {
            inner: Box::new(TcInner { lean, tools }),
        })
    }
    pub fn classify(b: &Path, t: &LeanTrustOptions) -> CRes<CustodyMode> {
        Self::classify_with_env(b, t, &ToolchainSearchEnv::default())
    }
    pub fn classify_with_env(
        b: &Path,
        t: &LeanTrustOptions,
        e: &ToolchainSearchEnv,
    ) -> CRes<CustodyMode> {
        if let Some(reason) = Self::unpinned_reason(t) {
            let tc = resolve_and_verify_lean_toolchain_with_env(b, t, e)
                .map_err(|x| dn(E_TCV, x.to_string()))?;
            return Ok(CustodyMode::DevUnpinned {
                reason,
                lean_bin: tc.lean_bin,
                lean_binary_sha256: tc.lean_binary_sha256,
            });
        }
        Ok(CustodyMode::PinnedRelease(Self::verify_with_env(b, t, e)?))
    }
    pub fn nanoda_stack_bytes(&self) -> u64 {
        RELEASE_NANODA_STACK_BYTES
    }
    tc_get!(
        path lean [lean_bin];
        str lean [
            lean_binary_blake3, lean_binary_sha256, libleanshared_blake3,
            libleanshared_sha256, libinit_shared_blake3, libinit_shared_sha256
        ];
        path tools [leanexport_bin, nanoda_bin, con_ron_bin, leanchecker_paranoid_bin];
        str tools [
            leanexport_blake3, leanexport_sha256, nanoda_blake3, nanoda_sha256,
            con_ron_blake3, con_ron_sha256, leanchecker_paranoid_blake3, leanchecker_paranoid_sha256
        ];
    );
}
