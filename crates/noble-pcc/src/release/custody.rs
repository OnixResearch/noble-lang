use super::{dn, RRes};
use crate::pcc_elf::{toolchain::pinned_14, *};
use alloc::{borrow::ToOwned, boxed::Box, string::String};
use core::fmt;
use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::cust_api::*;
pub use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::cust_pub::*;
use noble_verify_core::ports::{concat_strs, HostIoPort};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RELEASE_TRUST_MODEL: &'static str =
    "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid";
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RELEASE_NANODA_STACK_BYTES: u64 = 8_388_608;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseDenial {
    pub code: &'static str,
    pub message: String,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ReleaseDenial {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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

impl core::error::Error for ReleaseDenial {}

#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<ReleaseDenial> for PccElfError {
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(_v: ReleaseDenial) -> Self { vstd::prelude::arbitrary() }
}
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<ReleaseDenial> for PccElfError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(d: ReleaseDenial) -> Self {
        Self::new(d.code, d.message)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub enum CustodyMode {
    PinnedRelease(PinnedToolchain),
    DevUnpinned {
        reason: String,
        lean_bin: String,
        lean_binary_sha256: String,
    },
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedToolchain(Box<(VerifiedLeanToolchain, VerifiedIndependentKernelTools, u64)>);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PinnedToolchain {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn act<'a>(
        l: &'a VerifiedLeanToolchain,
        k: &'a VerifiedIndependentKernelTools,
    ) -> [&'a [u8]; 14] {
        [
            l.lean_binary_blake3.as_str().as_bytes(),
            l.lean_binary_sha256.as_str().as_bytes(),
            l.libleanshared_blake3.as_str().as_bytes(),
            l.libleanshared_sha256.as_str().as_bytes(),
            l.libinit_shared_blake3.as_str().as_bytes(),
            l.libinit_shared_sha256.as_str().as_bytes(),
            k.leanexport_blake3.as_str().as_bytes(),
            k.leanexport_sha256.as_str().as_bytes(),
            k.nanoda_blake3.as_str().as_bytes(),
            k.nanoda_sha256.as_str().as_bytes(),
            k.con_ron_blake3.as_str().as_bytes(),
            k.con_ron_sha256.as_str().as_bytes(),
            k.leanchecker_paranoid_blake3.as_str().as_bytes(),
            k.leanchecker_paranoid_sha256.as_str().as_bytes(),
        ]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lean_bin(&self) -> &str {
        self.0 .0.lean_bin.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn leanexport_bin(&self) -> &str {
        self.0 .1.leanexport_bin.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn nanoda_bin(&self) -> &str {
        self.0 .1.nanoda_bin.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn con_ron_bin(&self) -> &str {
        self.0 .1.con_ron_bin.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn leanchecker_paranoid_bin(&self) -> &str {
        self.0 .1.leanchecker_paranoid_bin.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lean_binary_blake3(&self) -> &str {
        self.0 .0.lean_binary_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lean_binary_sha256(&self) -> &str {
        self.0 .0.lean_binary_sha256.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn libleanshared_blake3(&self) -> &str {
        self.0 .0.libleanshared_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn libleanshared_sha256(&self) -> &str {
        self.0 .0.libleanshared_sha256.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn libinit_shared_blake3(&self) -> &str {
        self.0 .0.libinit_shared_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn libinit_shared_sha256(&self) -> &str {
        self.0 .0.libinit_shared_sha256.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn leanexport_blake3(&self) -> &str {
        self.0 .1.leanexport_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn leanexport_sha256(&self) -> &str {
        self.0 .1.leanexport_sha256.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn nanoda_blake3(&self) -> &str {
        self.0 .1.nanoda_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn nanoda_sha256(&self) -> &str {
        self.0 .1.nanoda_sha256.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn con_ron_blake3(&self) -> &str {
        self.0 .1.con_ron_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn con_ron_sha256(&self) -> &str {
        self.0 .1.con_ron_sha256.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn leanchecker_paranoid_blake3(&self) -> &str {
        self.0 .1.leanchecker_paranoid_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn leanchecker_paranoid_sha256(&self) -> &str {
        self.0 .1.leanchecker_paranoid_sha256.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn nanoda_stack_bytes(&self) -> u64 {
        self.0 .2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn unpinned_reason(t: &LeanTrustOptions) -> Option<String> {
        match cls_unp(unp_flags(t)) {
            Some(s) => Some(s.to_owned()),
            None => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_default<P: HostIoPort>(
        io: &P,
        t: &LeanTrustOptions,
        e: &ToolchainSearchEnv,
    ) -> RRes<Self> {
        let bin = resolve_default_lean_bin(io, e);
        Self::verify_with_env(io, bin.as_str(), t, e)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify<P: HostIoPort>(io: &P, b: &str, t: &LeanTrustOptions) -> RRes<Self> {
        let env = ToolchainSearchEnv {
            toolchain_dir: None,
            path_dirs: alloc::vec::Vec::new(),
        };
        Self::verify_with_env(io, b, t, &env)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_with_env<P: HostIoPort>(
        io: &P,
        b: &str,
        t: &LeanTrustOptions,
        e: &ToolchainSearchEnv,
    ) -> RRes<Self> {
        let fl = unp_flags(t);
        if let Some(r) = cls_unp(fl) {
            return Err(dn(E_UNP, r.to_owned()));
        }
        let l = v_lean(io, b, t, e)?;
        let k = match resolve_and_verify_independent_kernel_tools_with_env(
            io,
            l.lean_bin.as_str(),
            t,
            e,
        ) {
            Ok(v) => v,
            Err(err) => {
                return Err(dn(
                    E_ITF,
                    concat_strs(&["t: ", err.code.as_str(), ": ", err.message.as_str()]),
                ))
            }
        };
        let cw: Ccw = match v_cust_chain(fl, l.nix_store_anchored, Self::act(&l, &k), pinned_14()) {
            Ok(v) => v,
            Err(x) => return Err(dn(x.error_code(), x.short_tag().to_owned())),
        };
        Ok(Self(Box::new((l, k, cw.nanoda_stack_bytes()))))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn classify<P: HostIoPort>(io: &P, b: &str, t: &LeanTrustOptions) -> RRes<CustodyMode> {
        let env = ToolchainSearchEnv {
            toolchain_dir: None,
            path_dirs: alloc::vec::Vec::new(),
        };
        Self::classify_with_env(io, b, t, &env)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn classify_with_env<P: HostIoPort>(
        io: &P,
        b: &str,
        t: &LeanTrustOptions,
        e: &ToolchainSearchEnv,
    ) -> RRes<CustodyMode> {
        if let Some(reason) = Self::unpinned_reason(t) {
            let tc = v_lean(io, b, t, e)?;
            return Ok(CustodyMode::DevUnpinned {
                reason,
                lean_bin: tc.lean_bin,
                lean_binary_sha256: tc.lean_binary_sha256,
            });
        }
        Ok(CustodyMode::PinnedRelease(Self::verify_with_env(
            io, b, t, e,
        )?))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn unp_flags(t: &LeanTrustOptions) -> [bool; 7] {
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
    } = *t;
    [
        ul,
        us,
        ub,
        lb.is_some(),
        llb.is_some(),
        ls.is_some(),
        lls.is_some(),
    ]
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn v_lean<P: HostIoPort>(
    io: &P,
    b: &str,
    t: &LeanTrustOptions,
    e: &ToolchainSearchEnv,
) -> RRes<VerifiedLeanToolchain> {
    match resolve_and_verify_lean_toolchain_with_env(io, b, t, e) {
        Ok(v) => Ok(v),
        Err(err) => Err(dn(
            E_TCV,
            concat_strs(&["t: ", err.code.as_str(), ": ", err.message.as_str()]),
        )),
    }
}
