use super::{dn, er, RRes};
use crate::pcc_elf::{toolchain::pinned_14, *};
use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::cust_api::*;
pub use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::cust_pub::*;
use std::{
    fmt,
    path::{Path, PathBuf},
};
ta!(
    S = String, SS = &'static str, Env = ToolchainSearchEnv, Opt = LeanTrustOptions,
    Vlt = VerifiedLeanToolchain, Vik = VerifiedIndependentKernelTools, Pt = PinnedToolchain
);
pub const RELEASE_TRUST_MODEL: &str = "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid";
pub const RELEASE_NANODA_STACK_BYTES: u64 = 8_388_608;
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
    PinnedRelease(Pt),
    DevUnpinned {
        reason: S,
        lean_bin: PathBuf,
        lean_binary_sha256: S,
    },
}
macro_rules! tc_pins {
    (p: [$($pi:tt $pn:ident),+]; d: [$($i:tt $f:ident),+];) => {
        impl Pt {
            fn act<'a>(t: (&'a Vlt, &'a Vik)) -> [&'a [u8]; 14] { [$(t.$i.$f.as_bytes()),+] }
            $(pub fn $pn(&self) -> &Path { &(self.0).$pi.$pn })+
            $(pub fn $f(&self) -> &str { &(self.0).$i.$f })+
        }
    };
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedToolchain(Box<(Vlt, Vik, u64)>);
tc_pins!(
    p: [0 lean_bin, 1 leanexport_bin, 1 nanoda_bin, 1 con_ron_bin, 1 leanchecker_paranoid_bin];
    d: [
        0 lean_binary_blake3, 0 lean_binary_sha256, 0 libleanshared_blake3, 0 libleanshared_sha256,
        0 libinit_shared_blake3, 0 libinit_shared_sha256, 1 leanexport_blake3, 1 leanexport_sha256,
        1 nanoda_blake3, 1 nanoda_sha256, 1 con_ron_blake3, 1 con_ron_sha256,
        1 leanchecker_paranoid_blake3, 1 leanchecker_paranoid_sha256
    ];
);
fn unp_flags(t: &Opt) -> [bool; 7] {
    let Opt {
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
fn v_lean(b: &Path, t: &Opt, e: &Env) -> RRes<Vlt> {
    er(
        resolve_and_verify_lean_toolchain_with_env(b, t, e),
        E_TCV,
        "t",
    )
}
impl Pt {
    pub fn unpinned_reason(t: &Opt) -> Option<S> {
        cls_unp(unp_flags(t)).map(str::to_string)
    }
    pub fn verify_default(t: &Opt, e: &Env) -> RRes<Self> {
        Self::verify_with_env(&resolve_default_lean_bin(e), t, e)
    }
    pub fn verify(b: &Path, t: &Opt) -> RRes<Self> {
        Self::verify_with_env(b, t, &Env::default())
    }
    pub fn verify_with_env(b: &Path, t: &Opt, e: &Env) -> RRes<Self> {
        let fl = unp_flags(t);
        if let Some(r) = cls_unp(fl) {
            return Err(dn(E_UNP, r));
        }
        let l = v_lean(b, t, e)?;
        let k = er(
            resolve_and_verify_independent_kernel_tools_with_env(&l.lean_bin, t, e),
            E_ITF,
            "t",
        )?;
        let cw: Ccw = v_cust_chain(fl, l.nix_store_anchored, Self::act((&l, &k)), pinned_14())
            .map_err(|x| dn(x.error_code(), x.short_tag()))?;
        Ok(Self(Box::new((l, k, cw.nanoda_stack_bytes()))))
    }
    pub fn classify(b: &Path, t: &Opt) -> RRes<CustodyMode> {
        Self::classify_with_env(b, t, &Env::default())
    }
    pub fn classify_with_env(b: &Path, t: &Opt, e: &Env) -> RRes<CustodyMode> {
        if let Some(reason) = Self::unpinned_reason(t) {
            let tc = v_lean(b, t, e)?;
            return Ok(CustodyMode::DevUnpinned {
                reason,
                lean_bin: tc.lean_bin,
                lean_binary_sha256: tc.lean_binary_sha256,
            });
        }
        Ok(CustodyMode::PinnedRelease(Self::verify_with_env(b, t, e)?))
    }
    pub fn nanoda_stack_bytes(&self) -> u64 {
        (self.0).2
    }
}
