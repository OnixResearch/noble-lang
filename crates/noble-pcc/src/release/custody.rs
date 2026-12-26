use super::{dn, er, RRes};
use crate::pcc_elf::*;
use noble_pcc_elf_core::tcb_parsers::release_checker_core::{
    exact_bytes_eq, validate_pinned_toolchain_custody,
};
use std::{
    fmt,
    path::{Path, PathBuf},
};
ta!(S = String, SS = &'static str);
pub const RELEASE_TRUST_MODEL: &str = "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid";
cs!(pub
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
        "6d23e023f6647e2cf82358396c5676efd87cea33de3c800c9f2824e8c30d28a6"
);
pub const RELEASE_NANODA_STACK_BYTES: u64 = 8_388_608;
pub const RELEASE_PERMITTED_AXIOMS: [SS; 3] = ["propext", "Classical.choice", "Quot.sound"];
pub const DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS: u64 = 600_000;
cs!(
    E_UNP = "E_RELEASE_UNPINNED_TOOLCHAIN",
    E_TCV = "E_RELEASE_TOOLCHAIN_VERIFY_FAILED"
);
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
macro_rules! tc_pins {
    (
        paths: [$($pi:tt $pn:ident),+];
        pins: [$($i:tt $f:ident = $c:ident),+ $(,)?];
    ) => {
        impl PinnedToolchain {
            fn check_pins(l: &VerifiedLeanToolchain, k: &VerifiedIndependentKernelTools) -> [bool; 14] {
                let t = (l, k);
                [$(exact_bytes_eq(t.$i.$f.as_bytes(), $c.as_bytes())),+]
            }
            $(pub fn $pn(&self) -> &Path { &(self.0).$pi.$pn })+
            $(pub fn $f(&self) -> &str { &(self.0).$i.$f })+
        }
    };
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedToolchain(Box<(VerifiedLeanToolchain, VerifiedIndependentKernelTools)>);
tc_pins!(
    paths: [0 lean_bin, 1 leanexport_bin, 1 nanoda_bin, 1 con_ron_bin, 1 leanchecker_paranoid_bin];
    pins: [
        0 lean_binary_blake3 = PINNED_LEAN_435_BINARY_BLAKE3,
        0 lean_binary_sha256 = PINNED_LEAN_435_BINARY_SHA256,
        0 libleanshared_blake3 = PINNED_LIBLEANSHARED_435_BLAKE3,
        0 libleanshared_sha256 = PINNED_LIBLEANSHARED_435_SHA256,
        0 libinit_shared_blake3 = PINNED_LIBINIT_SHARED_435_BLAKE3,
        0 libinit_shared_sha256 = PINNED_LIBINIT_SHARED_435_SHA256,
        1 leanexport_blake3 = PINNED_LEANEXPORT_435_BLAKE3,
        1 leanexport_sha256 = PINNED_LEANEXPORT_435_SHA256,
        1 nanoda_blake3 = PINNED_NANODA_435_BLAKE3,
        1 nanoda_sha256 = PINNED_NANODA_435_SHA256,
        1 con_ron_blake3 = PINNED_CON_RON_435_BLAKE3,
        1 con_ron_sha256 = PINNED_CON_RON_435_SHA256,
        1 leanchecker_paranoid_blake3 = PINNED_LEANCHECKER_PARANOID_435_BLAKE3,
        1 leanchecker_paranoid_sha256 = PINNED_LEANCHECKER_PARANOID_435_SHA256,
    ];
);
impl PinnedToolchain {
    pub fn unpinned_reason(trust: &LeanTrustOptions) -> Option<S> {
        let LeanTrustOptions {
            expected_lean_blake3: ref lb,
            expected_libleanshared_blake3: ref llb,
            expected_lean_sha256: ref ls,
            expected_libleanshared_sha256: ref lls,
            allow_unpinned_lean: ul,
            allow_unpinned_semantics: us,
            expected_source_closure: _,
            expected_olean_blake3: _,
            require_pinned_oleans: _,
            allow_unpinned_base_cache: ub,
        } = *trust;
        [
            (ul, "unpinned-lean"),
            (us, "unpinned-semantics"),
            (ub, "unpinned-base-cache"),
            (lb.is_some(), "lean-b3"),
            (llb.is_some(), "liblean-b3"),
            (ls.is_some(), "lean-sha256"),
            (lls.is_some(), "liblean-sha256"),
        ]
        .into_iter()
        .find_map(|(bad, l)| bad.then(|| format!("{l} forbidden")))
    }
    pub fn verify_default(t: &LeanTrustOptions, e: &ToolchainSearchEnv) -> RRes<Self> {
        Self::verify_with_env(&resolve_default_lean_bin(e), t, e)
    }
    pub fn verify(b: &Path, t: &LeanTrustOptions) -> RRes<Self> {
        Self::verify_with_env(b, t, &ToolchainSearchEnv::default())
    }
    pub fn verify_with_env(b: &Path, t: &LeanTrustOptions, e: &ToolchainSearchEnv) -> RRes<Self> {
        if let Some(r) = Self::unpinned_reason(t) {
            return Err(dn(E_UNP, r));
        }
        let l = er(
            resolve_and_verify_lean_toolchain_with_env(b, t, e),
            E_TCV,
            "t",
        )?;
        let k = er(
            resolve_and_verify_independent_kernel_tools_with_env(&l.lean_bin, t, e),
            "E_RELEASE_INDEPENDENT_TOOLS_FAILED",
            "t",
        )?;
        validate_pinned_toolchain_custody(false, l.nix_store_anchored, &Self::check_pins(&l, &k))
            .map_err(|x| dn(E_UNP, format!("{x:?}")))?;
        Ok(Self(Box::new((l, k))))
    }
    pub fn classify(b: &Path, t: &LeanTrustOptions) -> RRes<CustodyMode> {
        let env = ToolchainSearchEnv::default();
        Self::classify_with_env(b, t, &env)
    }
    pub fn classify_with_env(
        b: &Path,
        t: &LeanTrustOptions,
        e: &ToolchainSearchEnv,
    ) -> RRes<CustodyMode> {
        if let Some(reason) = Self::unpinned_reason(t) {
            let tc = er(
                resolve_and_verify_lean_toolchain_with_env(b, t, e),
                E_TCV,
                "t",
            )?;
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
}
