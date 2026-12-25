#![forbid(unsafe_code)]
//! `.npkg` v3 container, `NLD1` proof-table, CIC replay & dev-key firewall.
use crate::{
    binary_delta_export::{decode_binary_delta_export_with_limit, MAX_DELTA_WIRE_BYTES},
    lean_kernel_nostd::*,
    npkg_core::*,
    option_b_dag::OptionBNoStdExprAst,
    ports::*,
    pqc_lms::*,
    recipe::*,
};
use alloc::{
    borrow::{Cow, ToOwned},
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec,
    vec::Vec,
};
use core::ops::Range;
use noble_pcc_elf_core::{
    elf64_loader::*,
    nld1_nfat_core::parse_nfat_header,
    npkg_header_core::*,
    npkg_v3_seal_core::{
        verify_npkg_v3_seal_preconditions, verify_npkg_v3_symbol_in_exec_bounds,
        verify_sealed_rx_digest_parity, MIN_SEAL_PAGE_SIZE,
    },
    ouroboros_binding_core::*,
    wx_hotswap_core::*,
};
pub const NPKG_V3_HEADER_SIZE_USIZE: usize = NPKG_V3_HEADER_SIZE as usize;
pub const NPKG_V3_KNOWN_FLAGS_MASK: u32 = NPKG_KNOWN_FLAGS_MASK | NPKG_FLAG_HAS_PROOF_TABLE;
pub const NPKG_V3_EXT_HEADER_DIGEST_DOMAIN: &str = "noble-npkg-v3-ext-hdr/v1";
pub const NPKG_LMS_SIGNING_DOMAIN_V3: &str = "noble-lms-npkg/v3";
pub const NPKG_V3_TARGET_ROOT_MAX: usize = 64;
pub const DEV_CI_LMS_PUBKEY_BLAKE3: [u8; 32] = [
    0x68, 0xb0, 0x37, 0xbd, 0x70, 0xad, 0xb2, 0xf7, 0x5b, 0x65, 0x67, 0x68, 0x00, 0xf5, 0xb6, 0xb3,
    0x62, 0x38, 0x52, 0xfc, 0x83, 0x98, 0x41, 0x52, 0x76, 0x36, 0x8c, 0xce, 0x70, 0xf5, 0x4a, 0xd8,
];
pub const DEV_CI_LMS_PUBKEY_BLAKE3_HEX: &str =
    "68b037bd70adb2f75b65676800f5b6b3623852fc8398415276368cce70f54ad8";
macro_rules! v3_errors {
    ($($var:ident => $c:ident),* $(,)?) => {
        $(pub const $c: &str = stringify!($c);)*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum NpkgV3ErrorKind {
            $($var,)*
        }
        impl NpkgV3ErrorKind {
            pub const fn code(self) -> &'static str {
                match self {
                    $(Self::$var => $c,)*
                }
            }
        }
    };
}
v3_errors!(
    LegacyUnreplayedRetired => E_NPKG_LEGACY_UNREPLAYED_RETIRED,
    MissingEmbeddedNld1 => E_NPKG_V3_MISSING_EMBEDDED_NLD1,
    UnverifiedForbidden => E_NPKG_V3_UNVERIFIED_FORBIDDEN,
    ProofTampered => E_NPKG_V3_PROOF_TAMPERED,
    ArtifactBindingMismatch => E_NPKG_V3_ARTIFACT_BINDING_MISMATCH,
    SpecIdMismatch => E_NPKG_V3_SPEC_ID_MISMATCH,
    ReplayFailed => E_NPKG_V3_REPLAY_FAILED,
    UnboundStatement => E_NPKG_V3_UNBOUND_STATEMENT,
    BindingRequired => E_NPKG_V3_BINDING_REQUIRED,
    CodeBindingMismatch => E_NPKG_V3_CODE_BINDING_MISMATCH,
    CodeNotReferenced => E_NPKG_V3_CODE_NOT_REFERENCED,
    MeaningClosureMismatch => E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
    Unauthenticated => E_NPKG_V3_UNAUTHENTICATED,
    LmsSignatureInvalid => E_NPKG_V3_LMS_SIGNATURE_INVALID,
    DevKeyForbidden => E_RELEASE_DEV_KEY_FORBIDDEN,
    UnreplayedForbiddenByDefault => E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT,
    StructuralInvalid => E_NPKG_V3_STRUCTURAL_INVALID,
    ExecArchAbsent => E_NPKG_V3_EXEC_ARCH_ABSENT,
    IntegrityOnlyNotIsaRefinement => E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT,
);
define_kind_error!(NpkgV3Error, NpkgV3ErrorKind);
type V3Res<T> = Result<T, NpkgV3Error>;
type View<'a> = NpkgV3SpecVerifiedView<'a>;
type SView<'a> = NpkgV3StructuralView<'a>;
type SymMap<V> = BTreeMap<(String, String), V>;
use CoreNpkgCustodyProfile as Cc;
use NpkgCoreIsaProfile as Isa;
use NpkgElfKind as Ek;
use NpkgFatLayoutMode as Lay;
use NpkgV3ErrorKind as K;
use ReleaseKeyCustodyProfile as Rk;
use SealPermitProvenance as Prov;
macro_rules! v3err {
    ($k:expr, $m:expr) => {
        NpkgV3Error::new($k, $m)
    };
}
#[inline]
fn fail<T>(kind: K, msg: impl Into<String>) -> V3Res<T> {
    Err(v3err!(kind, msg))
}
#[inline]
fn serr(msg: impl Into<String>) -> NpkgV3Error {
    v3err!(K::StructuralInvalid, msg)
}
macro_rules! req_v3 {
    ($c:expr, $k:expr, $m:expr) => {
        if !$c {
            return fail($k, $m);
        }
    };
}
macro_rules! req_s {
    ($c:expr, $m:expr) => {
        req_v3!($c, K::StructuralInvalid, $m)
    };
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofSemanticsClass {
    IsaRefinement,
    IntegrityByteBindingOnly,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReleaseKeyCustodyProfile {
    ProductionRelease,
    DevTestOnly,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReleaseAdmissionMode {
    RequireSpecVerifiedReplay,
    AllowUnreplayedAuthOnly,
}
pub use crate::pqc_lms::{is_dev_ci_hss_pubkey_bytes, is_dev_ci_lms_pubkey_bytes};
pub fn is_dev_ci_lms_pubkey(pk: &LmsPublicKey) -> bool {
    is_dev_ci_lms_pubkey_bytes(&pk.to_bytes())
}
pub fn is_dev_ci_hss_pubkey(pk: &HssPublicKey) -> bool {
    is_dev_ci_hss_pubkey_bytes(&pk.to_bytes())
}
fn auth_custody_and_dev_key(auth: &NpkgV3Auth<'_>) -> (Cc, bool) {
    let to_c = |p| match p {
        Rk::ProductionRelease => Cc::Production,
        Rk::DevTestOnly => Cc::DevTestOnly,
    };
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: _,
            expected_exec_text_blake3: _,
            expected_artifact_blake3: _,
        } => (Cc::Production, false),
        NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey,
            signature: _,
            custody,
        }
        | NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature: _,
            custody,
        } => (to_c(*custody), is_dev_ci_lms_pubkey(pubkey)),
        NpkgV3Auth::PinnedHssSignatureV3 {
            pubkey,
            signature: _,
            custody,
        } => (to_c(*custody), is_dev_ci_hss_pubkey(pubkey)),
    }
}
fn map_custody_binding_err(err: NpkgV3CustodyBindingError) -> NpkgV3Error {
    use NpkgV3CustodyBindingError as E;
    let (k, m) = match err {
        E::LegacyContainerRetired => (K::LegacyUnreplayedRetired, "legacy .npkg v1/v2 retired"),
        E::UnsupportedFutureVersion => (K::StructuralInvalid, "bad .npkg version"),
        E::DevKeyForbiddenInProduction => (K::DevKeyForbidden, "CI dev LMS key forbidden"),
        E::EmptyExecSymbols => (K::MissingEmbeddedNld1, "need >= 1 symbol"),
        E::InsufficientStatements => (K::UnboundStatement, "statements incomplete"),
        E::InsufficientCodeBindings => (K::BindingRequired, "bindings incomplete"),
    };
    v3err!(k, m)
}
pub fn enforce_release_lms_key_custody(
    pubkey: &LmsPublicKey,
    profile: ReleaseKeyCustodyProfile,
) -> V3Res<()> {
    req_v3!(
        !(matches!(profile, ReleaseKeyCustodyProfile::ProductionRelease)
            && is_dev_ci_lms_pubkey(pubkey)),
        K::DevKeyForbidden,
        "CI dev LMS key forbidden"
    );
    Ok(())
}
pub fn enforce_release_hss_key_custody(
    pubkey: &HssPublicKey,
    profile: ReleaseKeyCustodyProfile,
) -> V3Res<()> {
    enforce_release_lms_key_custody(pubkey.top_pk(), profile)
}
pub fn enforce_single_executable_container_magic(bytes: &[u8]) -> V3Res<()> {
    validate_single_executable_container_magic(bytes)
        .map_err(|_| serr("E_SECONDARY_CONTAINER_FORBIDDEN: only .npkg v3"))
}
pub fn reject_legacy_v1_v2_container(b: &[u8]) -> V3Res<()> {
    if b.len() >= 12 {
        let (m, v) = (&b[0..8], read_u32_le(b, 8).unwrap_or(0));
        req_v3!(
            !((m == NPKG_MAGIC && v == NPKG_VERSION)
                || (m == NPKG_MAGIC_V2 && v == NPKG_VERSION_V2)),
            K::LegacyUnreplayedRetired,
            format!("legacy .npkg v{v} retired")
        );
    }
    Ok(())
}
pub fn enforce_default_spec_verified_mode(mode: ReleaseAdmissionMode) -> V3Res<()> {
    req_v3!(
        matches!(mode, ReleaseAdmissionMode::AllowUnreplayedAuthOnly),
        K::UnreplayedForbiddenByDefault,
        "unreplayed auth forbidden"
    );
    Ok(())
}
pub fn compute_v3_ext_header_blake3(ext_hdr_64: &[u8; 64]) -> [u8; 32] {
    blake3_slices(&[
        NPKG_V3_EXT_HEADER_DIGEST_DOMAIN.as_bytes(),
        &[0u8],
        ext_hdr_64,
    ])
}
def_lms_inputs!(NpkgLmsSigningInputsV3 {
    approval_blake3: [u8; 32],
    proof_table_blake3: [u8; 32],
    layout: Lay,
    elf_kind: Ek,
    version: u32,
    verification_depth: u32,
});
pub fn canonical_npkg_lms_signing_message_v3(i: &NpkgLmsSigningInputsV3) -> Vec<u8> {
    npkg_lms_msg!(
        i,
        NpkgLmsSigningInputsV3,
        NPKG_LMS_SIGNING_DOMAIN_V3,
        [approval_blake3, proof_table_blake3],
        [layout, elf_kind, version, verification_depth],
        &[
            &[layout.wire_byte(), elf_kind.wire_byte()],
            &version.to_le_bytes(),
            &verification_depth.to_le_bytes(),
        ]
    )
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgV3Auth<'a> {
    ProofReplayWithOptionalPins {
        expected_spec_id: Option<[u8; 32]>,
        expected_exec_text_blake3: Option<[u8; 32]>,
        expected_artifact_blake3: Option<[u8; 32]>,
    },
    PinnedLmsSignatureV3 {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
        custody: ReleaseKeyCustodyProfile,
    },
    PinnedEmbeddedLmsSignatureV3 {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
        custody: ReleaseKeyCustodyProfile,
    },
    PinnedHssSignatureV3 {
        pubkey: &'a HssPublicKey,
        signature: &'a HssSignature,
        custody: ReleaseKeyCustodyProfile,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3ProofEntry<'a> {
    symbol_index: usize,
    symbol_name: String,
    isa_profile: NpkgCoreIsaProfile,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    nld1_blake3: [u8; 32],
    stack_bound_bytes: u32,
    verification_depth: u32,
    target_root: String,
    nld1_slice: &'a [u8],
    rx_bytes: &'a [u8],
}
impl_getters!(NpkgV3ProofEntry<'a> {
    copy rx_bytes: &'a [u8],
    copy symbol_index: usize,
    ref symbol_name: str,
    copy isa_profile: NpkgCoreIsaProfile,
    cref spec_id: [u8; 32],
    cref contract_id: [u8; 32],
    cref abi_id: [u8; 32],
    cref artifact_blake3: [u8; 32],
    cref nld1_blake3: [u8; 32],
    copy stack_bound_bytes: u32,
    copy verification_depth: u32,
    ref target_root: str,
    copy nld1_slice: &'a [u8],
});
impl NpkgV3ProofEntry<'_> {
    fn symbol_key(&self) -> (String, String) {
        (
            self.isa_profile.as_str().to_owned(),
            self.symbol_name.clone(),
        )
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3StructuralView<'a> {
    layout: NpkgFatLayoutMode,
    elf_kind: NpkgElfKind,
    verification_depth: u32,
    proof_table_off: u64,
    proof_table_len: u64,
    proof_table_blake3: [u8; 32],
    h: RawNpkgBaseHeader,
    s: CommonNpkgSlices<'a>,
    symbols: Vec<NpkgFlatSymbolEntry>,
    fat_slices: Vec<NpkgFatSliceRecord<'a>>,
    proof_entries: Vec<NpkgV3ProofEntry<'a>>,
}
impl_getters!(NpkgV3StructuralView<'a> {
    copy layout: NpkgFatLayoutMode,
    copy elf_kind: NpkgElfKind,
    copy verification_depth: u32,
    copy proof_table_off: u64,
    copy proof_table_len: u64,
    cref proof_table_blake3: [u8; 32],
    ref symbols: [NpkgFlatSymbolEntry],
    ref fat_slices: [NpkgFatSliceRecord<'a>],
    ref proof_entries: [NpkgV3ProofEntry<'a>],
});
delegate_getters!(NpkgV3StructuralView<'a> => h {
    copy version: u32,
    copy flags: u32,
    cref spec_id: [u8; 32],
    cref contract_id: [u8; 32],
    cref abi_id: [u8; 32],
    cref artifact_blake3: [u8; 32],
    cref header_blake3: [u8; 32],
    cref exec_text_blake3: [u8; 32],
    copy exec_text_off: u64,
    copy exec_text_len: u64,
    copy payload_off: u64,
    copy payload_len: u64,
    copy total_file_len: u64,
});
delegate_getters!(NpkgV3StructuralView<'a> => s {
    copy symtab_slice => symtab: &'a [u8],
    copy metadata_slice => metadata: &'a [u8],
    copy payload_slice => payload: &'a [u8],
    copy exec_text_slice => exec_text: &'a [u8],
    copy witness_slice => witness: &'a [u8],
    copy approval_slice => approval: &'a [u8],
    copy proof_table_slice => extra: &'a [u8],
});
impl<'a> NpkgV3StructuralView<'a> {
    pub const fn is_fat_multi_isa(&self) -> bool {
        matches!(self.layout, NpkgFatLayoutMode::FatMultiIsa)
    }
    pub fn canonical_lms_signing_message_v3(&self) -> Vec<u8> {
        canonical_npkg_lms_signing_message_v3(&self.lms_signing_inputs_v3())
    }
    pub fn canonical_embedded_lms_signing_message_v3(&self) -> Vec<u8> {
        let mut i = self.lms_signing_inputs_v3();
        i.approval_blake3 = blake3_bytes(b"");
        canonical_npkg_lms_signing_message_v3(&i)
    }
    pub fn native_exec_image(&self) -> V3Res<Cow<'a, [u8]>> {
        self.exec_image_for_arch(
            NpkgExecArch::native().ok_or_else(|| v3err!(K::ExecArchAbsent, "no native arch"))?,
        )
    }
    pub fn lms_signing_inputs_v3(&self) -> NpkgLmsSigningInputsV3 {
        lms_inputs_from_hdr!(NpkgLmsSigningInputsV3, self.h, {
            approval_blake3: self.h.approval_blake3,
            proof_table_blake3: self.proof_table_blake3,
            layout: self.layout,
            elf_kind: self.elf_kind,
            version: self.h.version,
            verification_depth: self.verification_depth,
        })
    }
    pub fn exec_image_for_arch(&self, arch: NpkgExecArch) -> V3Res<Cow<'a, [u8]>> {
        let flags: Vec<bool> = self
            .symbols
            .iter()
            .map(|s| {
                Ok(NpkgExecArch::of_profile(
                    Isa::parse_relaxed(s.isa()).ok_or_else(|| serr("bad ISA"))?,
                ) == Some(arch))
            })
            .collect::<V3Res<_>>()?;
        req_v3!(
            flags.iter().any(|&m| m),
            K::ExecArchAbsent,
            format!("no `{}` sym", arch.as_str())
        );
        if flags.iter().all(|&m| m) {
            return Ok(Cow::Borrowed(self.s.exec_text));
        }
        let mut img = vec![arch.trap_fill_byte(); self.s.exec_text.len()];
        for (sym, &m) in self.symbols.iter().zip(&flags) {
            if m {
                let r = sym_rx_range(sym, self.s.exec_text.len())?;
                img[r.clone()].copy_from_slice(&self.s.exec_text[r]);
            }
        }
        Ok(Cow::Owned(img))
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NpkgExecArch {
    X86_64,
    Aarch64,
    Riscv64,
}
impl_str_enum!(NpkgExecArch, as_str {
    X86_64 => "x86_64",
    Aarch64 => "aarch64",
    Riscv64 => "riscv64",
});
impl NpkgExecArch {
    pub const fn native() -> Option<Self> {
        if cfg!(target_arch = "x86_64") {
            Some(Self::X86_64)
        } else if cfg!(target_arch = "aarch64") {
            Some(Self::Aarch64)
        } else if cfg!(target_arch = "riscv64") {
            Some(Self::Riscv64)
        } else {
            None
        }
    }
    pub const fn of_profile(p: Isa) -> Option<Self> {
        match p {
            Isa::X86_64Avx512Vl | Isa::X86_64Avx2 | Isa::X86_64Baseline => Some(Self::X86_64),
            Isa::Aarch64Neon => Some(Self::Aarch64),
            Isa::Riscv64 => Some(Self::Riscv64),
            Isa::Wasm32 => None,
        }
    }
    const fn meta(self) -> (TargetIsa, u16, u8) {
        match self {
            Self::X86_64 => (TargetIsa::X86_64, EM_X86_64, 0xCC),
            Self::Aarch64 => (TargetIsa::Aarch64, EM_AARCH64, 0x00),
            Self::Riscv64 => (TargetIsa::Riscv64, EM_RISCV, 0x00),
        }
    }
    pub const fn trap_fill_byte(self) -> u8 {
        self.meta().2
    }
}
fn sym_rx_range(sym: &NpkgFlatSymbolEntry, max_len: usize) -> V3Res<Range<usize>> {
    let (s, l) = (
        usize::try_from(sym.exec_offset()).map_err(|_| serr("sym off ovf"))?,
        usize::try_from(sym.size_bytes()).map_err(|_| serr("sym len ovf"))?,
    );
    Ok(s..verify_npkg_v3_symbol_in_exec_bounds(s, l, max_len)
        .map_err(|e| serr(format!("sym RX OOB ({e:?})")))?)
}
#[derive(Clone)]
pub struct NpkgV3ReplayPolicy<'a> {
    pub base_checkpoint: &'a BaseEnvCheckpoint,
    pub expected_symbol_spec_ids: Option<&'a SymMap<[u8; 32]>>,
    pub expected_statements: Option<&'a SymMap<OptionBNoStdExprAst>>,
    pub symbol_bindings: Option<&'a SymMap<DeltaCodeBinding>>,
    pub limits: KernelCheckLimits,
}
#[doc = "```compile_fail,E0063\nuse noble_verify_core::{npkg_v3_core::NpkgV3AdmissionPolicy, BaseEnvCheckpoint, KernelCheckLimits, OptionBNoStdExprAst}; fn f(c: &BaseEnvCheckpoint, s: &std::collections::BTreeMap<(String, String), OptionBNoStdExprAst>) { let _ = NpkgV3AdmissionPolicy { base_checkpoint: c, expected_symbol_spec_ids: None, expected_statements: s, limits: KernelCheckLimits::default_nostd() }; }\n```"]
#[doc = "```compile_fail,E0308\nuse noble_verify_core::{npkg_v3_core::NpkgV3AdmissionPolicy, BaseEnvCheckpoint, KernelCheckLimits, OptionBNoStdExprAst}; fn f(c: &BaseEnvCheckpoint, s: &std::collections::BTreeMap<(String, String), OptionBNoStdExprAst>) { let _ = NpkgV3AdmissionPolicy { base_checkpoint: c, expected_symbol_spec_ids: None, expected_statements: s, symbol_bindings: None, limits: KernelCheckLimits::default_nostd() }; }\n```"]
#[derive(Clone, Copy)]
pub struct NpkgV3AdmissionPolicy<'a> {
    pub base_checkpoint: &'a BaseEnvCheckpoint,
    pub expected_symbol_spec_ids: Option<&'a BTreeMap<(String, String), [u8; 32]>>,
    pub expected_statements: &'a BTreeMap<(String, String), OptionBNoStdExprAst>,
    pub symbol_bindings: &'a BTreeMap<(String, String), DeltaCodeBinding>,
    pub limits: KernelCheckLimits,
}
impl<'a> NpkgV3AdmissionPolicy<'a> {
    pub const fn replay_policy(&self) -> NpkgV3ReplayPolicy<'a> {
        let Self {
            base_checkpoint,
            expected_symbol_spec_ids,
            expected_statements,
            symbol_bindings,
            limits,
        } = *self;
        NpkgV3ReplayPolicy {
            base_checkpoint,
            expected_symbol_spec_ids,
            expected_statements: Some(expected_statements),
            symbol_bindings: Some(symbol_bindings),
            limits,
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3ReplayedSymbolReceipt {
    symbol_name: String,
    isa_profile: NpkgCoreIsaProfile,
    target_root: String,
    spec_id: [u8; 32],
    artifact_blake3: [u8; 32],
    nld1_blake3: [u8; 32],
    kernel_report: BinaryDeltaKernelReport,
}
impl_getters!(NpkgV3ReplayedSymbolReceipt {
    ref symbol_name: str,
    copy isa_profile: NpkgCoreIsaProfile,
    ref target_root: str,
    cref spec_id: [u8; 32],
    cref artifact_blake3: [u8; 32],
    cref nld1_blake3: [u8; 32],
    cref kernel_report: BinaryDeltaKernelReport,
});
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3SpecVerifiedView<'a> {
    structure: NpkgV3StructuralView<'a>,
    auth_verdict: NpkgAuthVerdict,
    replayed_symbols: Vec<NpkgV3ReplayedSymbolReceipt>,
    statement_bound: bool,
    code_bound: bool,
}
impl_getters!(NpkgV3SpecVerifiedView<'a> {
    cref structure: NpkgV3StructuralView<'a>,
    cref auth_verdict: NpkgAuthVerdict,
    ref replayed_symbols: [NpkgV3ReplayedSymbolReceipt],
    copy statement_bound: bool,
    copy code_bound: bool,
});
impl<'a> NpkgV3SpecVerifiedView<'a> {
    pub const fn authenticated(&self) -> bool {
        !matches!(self.auth_verdict, NpkgAuthVerdict::Unauthenticated)
    }
    pub const fn spec_verified(&self) -> bool {
        self.statement_bound && self.code_bound
    }
    pub const fn admitted(&self) -> bool {
        self.spec_verified() && self.authenticated()
    }
    pub const fn live_replayed(&self) -> bool {
        true
    }
    pub const fn independent_kernel_verified(&self) -> bool {
        false
    }
    pub fn replayed_symbol_count(&self) -> usize {
        self.replayed_symbols.len()
    }
}
macro_rules! h32 {
    ($b:expr, $o:expr) => {
        read_u32_le($b, $o).ok_or_else(|| serr("trunc v3"))
    };
}
macro_rules! h64 {
    ($b:expr, $o:expr) => {
        read_u64_le($b, $o).ok_or_else(|| serr("trunc v3"))
    };
}
fn map_v3_core_err(err: NpkgV3CoreError, ctx: &'static str) -> NpkgV3Error {
    use NpkgV3CoreError as E;
    v3err!(
        match err {
            E::UnverifiedDepthForbidden => K::UnverifiedForbidden,
            E::MissingProofTableFlag
            | E::MissingEmbeddedNld1
            | E::ProofCountMismatch
            | E::EmptyNld1Blob => K::MissingEmbeddedNld1,
            E::ProofPaddingTamper => K::ProofTampered,
            _ => K::StructuralInvalid,
        },
        format!("{ctx} ({err:?})")
    )
}
pub fn verify_npkg_v3_structural_bytes<'a>(b: &'a [u8]) -> V3Res<SView<'a>> {
    reject_legacy_v1_v2_container(b)?;
    let flen = u64::try_from(b.len()).map_err(|_| serr("len ovf"))?;
    req_s!(
        b.len() >= NPKG_V3_HEADER_SIZE_USIZE && flen <= NPKG_MAX_FILE_BYTES,
        "bad v3 len"
    );
    let h = parse_npkg_base_header(b, || serr("trunc v3 hdr"))?;
    req_s!(
        h.magic == NPKG_MAGIC_V3
            && h.version == NPKG_VERSION_V3
            && (h.flags & !NPKG_V3_KNOWN_FLAGS_MASK) == 0,
        "bad v3 hdr"
    );
    let (ext64, pt_off, pt_len, pt_cnt, pt_esz, vdepth, res, pt_b3) = (
        read_arr_with::<64, _>(b, NPKG_HEADER_SIZE, || serr("trunc v3"))?,
        h64!(b, 512)?,
        h64!(b, 520)?,
        h32!(b, 528)?,
        h32!(b, 532)?,
        h32!(b, 536)?,
        h32!(b, 540)?,
        read_arr_with::<32, _>(b, 544, || serr("trunc v3"))?,
    );
    req_s!(
        h.reserved_zero == 0 && res == 0 && h.total_file_len == flen,
        "bad reserved/len"
    );
    req_v3!(
        ct_root_eq(&compute_v3_ext_header_blake3(&ext64), &h.slot_448)
            && ct_root_eq(
                &blake3_bytes(&b[0..NPKG_HEADER_HASH_COVERED]),
                &h.header_blake3
            ),
        K::ProofTampered,
        "hdr/ext hash"
    );
    let ek = decode_elf_kind_from_flags(h.flags, || serr("need ELF_EXEC xor ELF_DYN"))?;
    h.check_section_flags_and_sizes(true)
        .map_err(|_| serr("bad section hdr"))?;
    let me = |e| map_v3_core_err(e, "v3");
    validate_npkg_v3_section_layout(
        h.version,
        h.flags,
        vdepth,
        flen,
        h.symtab_count,
        h.payload_off,
        h.payload_len,
        h.exec_text_off,
        h.exec_text_len,
        pt_off,
        pt_len,
        pt_cnt,
        pt_esz,
    )
    .map_err(me)?;
    let s = verify_common_npkg_sections(
        b,
        &h,
        NPKG_V3_HEADER_SIZE_USIZE,
        Some((pt_off, pt_len, pt_b3, "proof_table")),
        |c, m| {
            v3err!(
                if c < 2 {
                    K::StructuralInvalid
                } else {
                    K::ProofTampered
                },
                m
            )
        },
    )?;
    let layout = Lay::from_is_fat_flag(h.flags);
    let (syms, profs) =
        decode_npkg_symtab(s.symtab, &h, NPKG_V3_HEADER_SIZE, layout, true, |_, m| {
            serr(m)
        })?;
    let (sb, isas): (Vec<_>, Vec<_>) = syms
        .iter()
        .zip(&profs)
        .map(|(sym, &p)| (sym.stack_bound_bytes(), p.wire_id()))
        .unzip();
    verify_v3_exec_text_coverage_and_padding(s.exec_text, &syms, &profs)?;
    let fat_slices = match layout {
        Lay::SingleIsa => {
            req_v3!(
                verify_or_borrow_isa_code(s.payload, ek, profs[0])?.as_ref() == s.exec_text,
                K::ArtifactBindingMismatch,
                "payload != exec_text"
            );
            Vec::new()
        }
        Lay::FatMultiIsa => decode_v3_nfat_directory(s.payload, ek, s.exec_text, &syms, &profs)?,
    };
    let (n, ph) = (
        syms.len(),
        parse_npkg_v3_proof_table_header(s.extra, h.symtab_count).map_err(me)?,
    );
    let (mut geoms, mut raw, mut pes) = (
        Vec::with_capacity(n),
        Vec::with_capacity(n),
        Vec::with_capacity(n),
    );
    let (ph_b, pe_b) = (
        NPKG_PROOF_TABLE_HEADER_BYTES as usize,
        NPKG_PROOF_ENTRY_BYTES as usize,
    );
    for idx in 0..n {
        let e = &s.extra[ph_b + idx * pe_b..][..pe_b];
        req_s!(h32!(e, 188)? == 0, "pt reserved != 0");
        geoms.push(NpkgV3ProofEntryGeom {
            nld1_off: h64!(e, 160)?,
            nld1_len: h64!(e, 168)?,
            stack_bound_bytes: h32!(e, 176)?,
            isa_wire_id: h32!(e, 180)?,
            verification_depth: h32!(e, 184)?,
        });
        let mut hs = [[0u8; 32]; 5];
        for (j, slot) in hs.iter_mut().enumerate() {
            *slot = read_arr_with(e, j * 32, || serr("trunc pt"))?;
        }
        raw.push((
            hs,
            decode_nul_padded_with(&e[192..256], "target_root", serr)?,
        ));
    }
    validate_npkg_v3_proof_bijection(pt_len, ph.dir_end, &geoms, &sb, &isas).map_err(me)?;
    validate_npkg_v3_proof_table_zero_gaps(s.extra, ph.dir_end, &geoms).map_err(me)?;
    for (idx, ((g, ([es, ec, ea, eart, enld], tr)), (sym, &prof))) in geoms
        .into_iter()
        .zip(raw)
        .zip(syms.iter().zip(&profs))
        .enumerate()
    {
        let rx = &s.exec_text[sym_rx_range(sym, s.exec_text.len())?];
        req_v3!(
            ct_root_eq(&ec, &h.contract_id)
                && ct_root_eq(&ea, &h.abi_id)
                && ct_root_eq(&blake3_bytes(rx), &eart),
            K::ArtifactBindingMismatch,
            "pt binding"
        );
        let ns = checked_slice_with(s.extra, g.nld1_off, g.nld1_len, "nld1", serr)?;
        req_v3!(
            ct_root_eq(&blake3_bytes(ns), &enld),
            K::ProofTampered,
            "NLD1 hash"
        );
        let _ = decode_binary_delta_export_with_limit(ns, MAX_DELTA_WIRE_BYTES)
            .map_err(|e| v3err!(K::ProofTampered, format!("bad NLD1: {e}")))?;
        pes.push(NpkgV3ProofEntry {
            symbol_index: idx,
            symbol_name: sym.name().to_owned(),
            isa_profile: prof,
            spec_id: es,
            contract_id: ec,
            abi_id: ea,
            artifact_blake3: eart,
            nld1_blake3: enld,
            stack_bound_bytes: g.stack_bound_bytes,
            verification_depth: g.verification_depth,
            target_root: tr,
            nld1_slice: ns,
            rx_bytes: rx,
        });
    }
    Ok(NpkgV3StructuralView {
        layout,
        elf_kind: ek,
        verification_depth: vdepth,
        proof_table_off: pt_off,
        proof_table_len: pt_len,
        proof_table_blake3: pt_b3,
        h,
        s,
        symbols: syms,
        fat_slices,
        proof_entries: pes,
    })
}
fn verify_v3_gap_padding_for_isa(gap: &[u8], gap_offset: usize, isa: Isa) -> V3Res<()> {
    if gap.is_empty() || gap.iter().all(|&b| b == 0) {
        return Ok(());
    }
    let ok = match isa {
        Isa::X86_64Baseline | Isa::X86_64Avx2 | Isa::X86_64Avx512Vl => {
            gap.iter().all(|&b| matches!(b, 0x00 | 0x90 | 0xcc))
        }
        Isa::Wasm32 => false,
        Isa::Aarch64Neon | Isa::Riscv64 => {
            let nop = if matches!(isa, Isa::Aarch64Neon) {
                [0x1f, 0x20, 0x03, 0xd5]
            } else {
                [0x13, 0x00, 0x00, 0x00]
            };
            gap_offset % 4 == 0
                && gap.len() % 4 == 0
                && gap.chunks_exact(4).all(|c| c == [0, 0, 0, 0] || c == nop)
        }
    };
    req_v3!(ok, K::ProofTampered, "bad exec_text gap");
    Ok(())
}
fn verify_v3_exec_text_coverage_and_padding(
    et: &[u8],
    syms: &[NpkgFlatSymbolEntry],
    profs: &[Isa],
) -> V3Res<()> {
    req_s!(
        !syms.is_empty() && syms.len() == profs.len(),
        "missing syms"
    );
    let mut ivs: Vec<_> = syms
        .iter()
        .zip(profs)
        .map(|(s, &p)| {
            let r = sym_rx_range(s, et.len())?;
            Ok((r.start, r.end, p))
        })
        .collect::<V3Res<_>>()?;
    ivs.sort_by_key(|&(s, e, _)| (s, e));
    let (mut cur, mut prev) = (0usize, None);
    for &(start, end, p) in &ivs {
        req_s!(start >= cur, "overlapping syms");
        verify_v3_gap_padding_for_isa(
            &et[cur..start],
            cur,
            match prev {
                Some(pp) if pp != p => Isa::Wasm32,
                _ => p,
            },
        )?;
        cur = end;
        prev = Some(p);
    }
    if let Some(last) = prev {
        verify_v3_gap_padding_for_isa(&et[cur..], cur, last)?;
    }
    Ok(())
}
fn verify_v3_elf64_payload_for_isa(eb: &[u8], ek: Ek, isa: Isa) -> V3Res<Vec<u8>> {
    fn es<E: core::fmt::Debug>(e: E) -> NpkgV3Error {
        serr(format!("ELF64: {e:?}"))
    }
    let (ti, cs) = (
        NpkgExecArch::of_profile(isa)
            .ok_or_else(|| serr("wasm32 != ELF64"))?
            .meta()
            .0,
        |o, l| checked_slice_with(eb, o, l, "elf", serr),
    );
    let hdr = parse_elf64_header_for_isa(eb, ti).map_err(es)?;
    req_s!(
        hdr.e_type
            == if matches!(ek, Ek::Exec) {
                ET_EXEC
            } else {
                ET_DYN
            }
            && hdr.e_phnum != 0,
        "bad ELF64 hdr"
    );
    validate_isa_entry_point(ti, hdr.e_entry).map_err(es)?;
    if matches!(ek, Ek::Exec) {
        validate_static_pvh_phdr_and_shdr(eb, &hdr).map_err(es)?;
    }
    let (phoff, mut ls, mut dynp, mut eok) = (
        usize::try_from(hdr.e_phoff).map_err(|_| serr("e_phoff"))?,
        Vec::new(),
        None,
        false,
    );
    for idx in 0..usize::from(hdr.e_phnum) {
        let base = idx
            .checked_mul(usize::from(ELF64_PHENTSIZE))
            .and_then(|o| phoff.checked_add(o))
            .ok_or_else(|| serr("phdr ovf"))?;
        let (pt, pf) = (h32!(eb, base)?, h32!(eb, base + 4)?);
        req_s!(
            pt != PT_INTERP && pt != PT_TLS && !(pt == PT_GNU_STACK && (pf & PF_X) != 0),
            "forbidden phdr"
        );
        if pt != PT_DYNAMIC && pt != PT_LOAD {
            continue;
        }
        let mut q = [0u64; 5];
        for (j, slot) in q.iter_mut().enumerate() {
            *slot = h64!(eb, base + 8 + j * 8)?;
        }
        let [p_offset, p_vaddr, p_paddr, p_filesz, p_memsz] = q;
        if pt == PT_DYNAMIC {
            req_s!(
                !matches!(ek, Ek::Exec)
                    && dynp.is_none()
                    && p_filesz == p_memsz
                    && p_filesz != 0
                    && (p_filesz % 16) == 0,
                "bad PT_DYNAMIC"
            );
            dynp = Some((p_offset, p_vaddr, p_filesz));
        } else {
            req_s!((pf & (PF_W | PF_X)) != (PF_W | PF_X), "W^X violation");
            if hdr.e_entry != 0
                && (pf & PF_X) != 0
                && p_vaddr
                    .checked_add(p_filesz)
                    .ok_or_else(|| serr("PF_X ovf"))?
                    > hdr.e_entry
                && hdr.e_entry >= p_vaddr
            {
                eok = true;
            }
            ls.push(PtLoadEntry {
                p_flags: pf,
                p_offset,
                p_vaddr,
                p_paddr,
                p_filesz,
                p_memsz,
            });
        }
    }
    req_s!(!ls.is_empty(), "zero PT_LOAD");
    ls.sort_by_key(|s| s.p_vaddr);
    validate_pt_load_geometry(&ls, u64::try_from(eb.len()).map_err(|_| serr("ELF size"))?)
        .map_err(es)?;
    match ek {
        Ek::Exec => validate_pvh_physical_placement(&ls).map_err(es)?,
        Ek::Dyn => validate_dynamic_carrier_header_and_pt_loads(&hdr, &ls).map_err(es)?,
    }
    req_s!(hdr.e_entry == 0 || eok, "e_entry outside PF_X");
    if let Some((doff, dv, dsz)) = dynp {
        let (ds, dve) = (
            cs(doff, dsz)?,
            dv.checked_add(dsz).ok_or_else(|| serr("dyn ovf"))?,
        );
        let seg = ls
            .iter()
            .find(|s| {
                (s.p_flags & PF_X) == 0
                    && s.p_vaddr <= dv
                    && s.p_vaddr
                        .checked_add(s.p_filesz)
                        .is_some_and(|ve| dve <= ve)
            })
            .ok_or_else(|| serr("PT_DYNAMIC unmapped"))?;
        req_s!(
            cs(
                seg.p_offset
                    .checked_add(dv - seg.p_vaddr)
                    .ok_or_else(|| serr("dyn map ovf"))?,
                dsz
            )? == ds,
            "PT_DYNAMIC split-view"
        );
        let (mut saw_null, mut off) = (false, 0usize);
        while off + 16 <= ds.len() {
            let (dt, v) = (h64!(ds, off)? as i64, h64!(ds, off + 8)?);
            if dt == 0 {
                saw_null = true;
                break;
            }
            req_s!(
                matches!(dt, 4 | 5 | 6 | 10 | 14 | 0x6fff_fef5) || (dt == 11 && v == 24),
                "bad dyn tag"
            );
            off += 16;
        }
        req_s!(saw_null, "missing DT_NULL");
    }
    let exec: Vec<&PtLoadEntry> = ls.iter().filter(|s| (s.p_flags & PF_X) != 0).collect();
    req_s!(
        exec.len() == 1 && exec[0].p_filesz == exec[0].p_memsz && exec[0].p_filesz != 0,
        "need 1 PF_X PT_LOAD"
    );
    Ok(cs(exec[0].p_offset, exec[0].p_filesz)?.to_vec())
}
fn decode_v3_nfat_directory<'a>(
    payload: &'a [u8],
    ek: Ek,
    et: &[u8],
    syms: &[NpkgFlatSymbolEntry],
    profs: &[Isa],
) -> V3Res<Vec<NpkgFatSliceRecord<'a>>> {
    let hdr = parse_nfat_header(payload).map_err(|e| serr(format!("NFAT: {e:?}")))?;
    let (recs, mut cov) = (
        decode_nfat_entries_with_hdr(
            payload,
            hdr.slice_count,
            hdr.dir_end,
            |e, c| serr(format!("NFAT {c}: {e:?}")),
            |c, m| {
                v3err!(
                    if c == 2 {
                        K::ProofTampered
                    } else {
                        K::StructuralInvalid
                    },
                    m
                )
            },
        )?,
        BTreeSet::new(),
    );
    for rec in &recs {
        let isa = rec.isa_profile();
        let Some((lo, hi)) = syms.iter().zip(profs).filter(|(_, &p)| p == isa).fold(
            None::<(usize, usize)>,
            |acc, (sym, _)| {
                let (lo, hi) = (
                    sym.exec_offset() as usize,
                    (sym.exec_offset() as usize).saturating_add(sym.size_bytes() as usize),
                );
                Some(acc.map_or((lo, hi), |(a, b)| (a.min(lo), b.max(hi))))
            },
        ) else {
            return fail(K::ArtifactBindingMismatch, "orphan NFAT");
        };
        let bound = verify_or_borrow_isa_code(rec.payload_slice(), ek, isa)?;
        let end = lo
            .checked_add(bound.len())
            .ok_or_else(|| v3err!(K::ArtifactBindingMismatch, "NFAT ovf"))?;
        let cross = syms.iter().zip(profs).any(|(sym, &p)| {
            let s = sym.exec_offset() as usize;
            p != isa && s < end && s.saturating_add(sym.size_bytes() as usize) > lo
        });
        req_v3!(
            end >= hi && end <= et.len() && bound.as_ref() == &et[lo..end] && !cross,
            K::ArtifactBindingMismatch,
            "NFAT != exec_text"
        );
        cov.insert(isa);
    }
    req_v3!(
        profs.iter().all(|p| cov.contains(p)),
        K::ArtifactBindingMismatch,
        "missing NFAT"
    );
    Ok(recs)
}
fn verify_or_borrow_isa_code<'a>(
    bytes: &'a [u8],
    elf_kind: NpkgElfKind,
    isa: Isa,
) -> V3Res<Cow<'a, [u8]>> {
    if bytes.starts_with(&ELF_MAGIC) {
        Ok(Cow::Owned(verify_v3_elf64_payload_for_isa(
            bytes, elf_kind, isa,
        )?))
    } else {
        Ok(Cow::Borrowed(bytes))
    }
}
fn verify_optional_pins(
    s: &SView<'_>,
    spec: Option<[u8; 32]>,
    exec: Option<[u8; 32]>,
    art: Option<[u8; 32]>,
) -> V3Res<NpkgAuthVerdict> {
    [
        (s.spec_id(), spec, K::SpecIdMismatch),
        (s.exec_text_blake3(), exec, K::ArtifactBindingMismatch),
        (s.artifact_blake3(), art, K::ArtifactBindingMismatch),
    ]
    .into_iter()
    .try_for_each(|(act, exp, k)| {
        req_v3!(exp.is_none_or(|e| ct_root_eq(act, &e)), k, "pin mismatch");
        Ok(())
    })?;
    Ok(if exec.is_some() && art.is_some() {
        NpkgAuthVerdict::KeylessBlake3Pin
    } else {
        NpkgAuthVerdict::Unauthenticated
    })
}
pub fn verify_npkg_v3_auth(st: &SView<'_>, auth: &NpkgV3Auth<'_>) -> V3Res<NpkgAuthVerdict> {
    use NpkgV3Auth as A;
    let lms = |pk, sig, cust, msg: &[u8]| -> V3Res<NpkgAuthVerdict> {
        enforce_release_lms_key_custody(pk, cust)?;
        verify_lms_signature(pk, sig, msg)
            .map(NpkgAuthVerdict::LmsVerified)
            .map_err(|e| v3err!(K::LmsSignatureInvalid, format!("LMS v3: {e}")))
    };
    match *auth {
        A::ProofReplayWithOptionalPins {
            expected_spec_id,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        } => verify_optional_pins(
            st,
            expected_spec_id,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        ),
        A::PinnedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        } => lms(
            pubkey,
            signature,
            custody,
            &st.canonical_lms_signing_message_v3(),
        ),
        A::PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            req_v3!(
                !st.approval_slice().is_empty(),
                K::LmsSignatureInvalid,
                "need approval"
            );
            lms(
                pubkey,
                signature,
                custody,
                &st.canonical_embedded_lms_signing_message_v3(),
            )
        }
        A::PinnedHssSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            enforce_release_hss_key_custody(pubkey, custody)?;
            verify_hss_signature(pubkey, &st.canonical_lms_signing_message_v3(), signature)
                .map(NpkgAuthVerdict::HssVerified)
                .map_err(|e| v3err!(K::LmsSignatureInvalid, format!("HSS v3: {e}")))
        }
    }
}
pub fn verify_npkg_v3_and_replay_nld1<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    rp: &NpkgV3ReplayPolicy<'_>,
) -> V3Res<View<'a>> {
    let NpkgV3ReplayPolicy {
        base_checkpoint: cp,
        expected_symbol_spec_ids: specs,
        expected_statements: stmts,
        symbol_bindings: binds,
        limits,
    } = *rp;
    let (structure, kernel) = (
        verify_npkg_v3_structural_bytes(npkg_bytes)?,
        NoStdLeanKernel::new(),
    );
    let (auth_verdict, mut reps) = (
        verify_npkg_v3_auth(&structure, auth)?,
        Vec::with_capacity(structure.proof_entries().len()),
    );
    for entry in structure.proof_entries() {
        let NpkgV3ProofEntry {
            symbol_index: _,
            ref symbol_name,
            isa_profile,
            spec_id,
            contract_id: _,
            abi_id: _,
            artifact_blake3,
            nld1_blake3,
            stack_bound_bytes: _,
            verification_depth: _,
            ref target_root,
            nld1_slice,
            rx_bytes,
        } = *entry;
        let key = entry.symbol_key();
        if let Some(sp) = specs {
            req_v3!(
                sp.get(&key).is_some_and(|e| ct_root_eq(&spec_id, e)),
                K::SpecIdMismatch,
                "spec_id mismatch"
            );
        }
        req_v3!(
            !cp.base_decl_names().contains(target_root.as_str()),
            K::MissingEmbeddedNld1,
            "target_root in base"
        );
        let (estmt, bind) = (
            stmts.and_then(|m| m.get(&key).cloned()),
            binds.and_then(|m| m.get(&key)),
        );
        req_v3!(
            stmts.is_none() || estmt.is_some(),
            K::UnboundStatement,
            "missing stmt"
        );
        req_v3!(
            binds.is_none() || bind.is_some(),
            K::BindingRequired,
            "missing binding"
        );
        req_v3!(
            bind.is_none() || estmt.is_some(),
            K::UnboundStatement,
            "binding needs stmt"
        );
        let policy = DeltaVerifyPolicy {
            target_root: Some(target_root.clone()),
            expected_statement: estmt,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits,
        };
        let report = match bind {
            Some(b) => kernel
                .verify_binary_delta_export_with_code_binding(cp, nld1_slice, &policy, b, rx_bytes),
            None => kernel.verify_binary_delta_export(cp, nld1_slice, &policy),
        }
        .map_err(|e| {
            v3err!(
                match e.code {
                    E_DELTA_CODE_BINDING_MISMATCH => K::CodeBindingMismatch,
                    E_DELTA_CODE_NOT_REFERENCED => K::CodeNotReferenced,
                    E_DELTA_MEANING_CLOSURE_MISMATCH => K::MeaningClosureMismatch,
                    _ => K::ReplayFailed,
                },
                format!("CIC `{symbol_name}@{}`: {e}", isa_profile.as_str())
            )
        })?;
        req_v3!(
            bind.is_none() || report.meaning_closure_blake3().is_some(),
            K::CodeBindingMismatch,
            "missing closure"
        );
        req_v3!(
            report.delta_checked_decls() > 0 && report.delta_checked_theorems() > 0,
            K::MissingEmbeddedNld1,
            "0 delta thms"
        );
        reps.push(NpkgV3ReplayedSymbolReceipt {
            symbol_name: symbol_name.clone(),
            isa_profile,
            target_root: target_root.clone(),
            spec_id,
            artifact_blake3,
            nld1_blake3,
            kernel_report: report,
        });
    }
    req_v3!(
        reps.len() == structure.symbols().len() && !reps.is_empty(),
        K::MissingEmbeddedNld1,
        "incomplete replay"
    );
    Ok(NpkgV3SpecVerifiedView {
        structure,
        auth_verdict,
        code_bound: binds.is_some()
            && reps
                .iter()
                .all(|r| r.kernel_report().meaning_closure_blake3().is_some()),
        replayed_symbols: reps,
        statement_bound: stmts.is_some(),
    })
}
pub const fn npkg_v3_auth_is_unauthenticated(auth: &NpkgV3Auth<'_>) -> bool {
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: _,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        } => expected_exec_text_blake3.is_none() || expected_artifact_blake3.is_none(),
        _ => false,
    }
}
fn statement_is_integrity_only_nonempty(stmt: &OptionBNoStdExprAst) -> bool {
    stmt.visit_consts(
        usize::MAX,
        || (),
        |n, p| Ok(!p && n.rsplit('.').next().unwrap_or(n).ends_with("CodeNonEmpty")),
    )
    .unwrap_or(false)
}
/// ```compile_fail,E0451
/// use noble_verify_core::npkg_v3_core::{NpkgV3CodeBound, NpkgV3SpecVerifiedView}; fn forge<'a>(view: NpkgV3SpecVerifiedView<'a>) -> NpkgV3CodeBound<'a> { NpkgV3CodeBound { view, verus_genesis_witnesses: Vec::new() } }
/// ```
#[doc = "```compile_fail,E0308\nuse noble_verify_core::npkg_v3_core::{NpkgV3CodeBound, NpkgV3SpecVerifiedView}; fn needs(_: &NpkgV3CodeBound<'_>) {} fn f(view: &NpkgV3SpecVerifiedView<'_>) { needs(view); }\n```"]
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3CodeBound<'a> {
    view: NpkgV3SpecVerifiedView<'a>,
    verus_genesis_witnesses: Vec<GenesisCodeBoundWitness>,
}
impl_getters!(NpkgV3CodeBound<'a> {
    cref view: NpkgV3SpecVerifiedView<'a>,
    ref verus_genesis_witnesses: [GenesisCodeBoundWitness],
});
impl<'a> NpkgV3CodeBound<'a> {
    fn lh(&self) -> V3Res<(usize, [u8; 32])> {
        let img = self.view.structure().native_exec_image()?;
        Ok((img.len(), blake3_bytes(img.as_ref())))
    }
    pub fn verus_genesis_witness_count(&self) -> usize {
        self.verus_genesis_witnesses.len()
    }
    pub fn mint_code_bound_seal_permit(&self) -> V3Res<SealPermit> {
        let (exec_len, exec_image_blake3) = self.lh()?;
        Ok(SealPermit {
            exec_len,
            exec_image_blake3,
            provenance: Prov::CodeBoundOnly,
        })
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::npkg_v3_core::{NpkgV3Admitted, NpkgV3CodeBound}; fn forge<'a>(code_bound: NpkgV3CodeBound<'a>) -> NpkgV3Admitted<'a> { NpkgV3Admitted { code_bound } }
/// ```
#[doc = "```compile_fail,E0308\nuse noble_verify_core::npkg_v3_core::{NpkgV3Admitted, NpkgV3CodeBound}; fn needs(_: &NpkgV3Admitted<'_>) {} fn f(code_bound: &NpkgV3CodeBound<'_>) { needs(code_bound); }\n```"]
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3Admitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}
impl_getters!(NpkgV3Admitted<'a> { cref code_bound: NpkgV3CodeBound<'a> });
delegate_getters!(NpkgV3Admitted<'a> => code_bound {
    const view: &NpkgV3SpecVerifiedView<'a>,
    fn verus_genesis_witness_count: usize,
    fn verus_genesis_witnesses: &[GenesisCodeBoundWitness],
});
impl<'a> NpkgV3Admitted<'a> {
    pub fn mint_seal_permit(&self) -> V3Res<SealPermit> {
        let (exec_len, exec_image_blake3) = self.code_bound.lh()?;
        Ok(SealPermit {
            exec_len,
            exec_image_blake3,
            provenance: Prov::Admitted,
        })
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SealPermitProvenance {
    Admitted,
    CodeBoundOnly,
    IntegrityBindingOnly,
}
/// ```compile_fail,E0451
/// use noble_verify_core::npkg_v3_core::{NpkgV3CodeBound, NpkgV3IntegrityAdmitted}; fn forge<'a>(code_bound: NpkgV3CodeBound<'a>) -> NpkgV3IntegrityAdmitted<'a> { NpkgV3IntegrityAdmitted { code_bound } }
/// ```
#[doc = "```compile_fail,E0308\nuse noble_verify_core::npkg_v3_core::{NpkgV3Admitted, NpkgV3IntegrityAdmitted}; fn needs(_: &NpkgV3Admitted<'_>) {} fn f(adm: &NpkgV3IntegrityAdmitted<'_>) { needs(adm); }\n```"]
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3IntegrityAdmitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}
impl_getters!(NpkgV3IntegrityAdmitted<'a> { cref code_bound: NpkgV3CodeBound<'a> });
delegate_getters!(NpkgV3IntegrityAdmitted<'a> => code_bound {
    const view: &NpkgV3SpecVerifiedView<'a>,
    fn verus_genesis_witness_count: usize,
});
impl<'a> NpkgV3IntegrityAdmitted<'a> {
    pub const fn semantics_class(&self) -> ProofSemanticsClass {
        ProofSemanticsClass::IntegrityByteBindingOnly
    }
    pub fn mint_integrity_seal_permit(&self) -> V3Res<SealPermit> {
        let (exec_len, exec_image_blake3) = self.code_bound.lh()?;
        Ok(SealPermit {
            exec_len,
            exec_image_blake3,
            provenance: Prov::IntegrityBindingOnly,
        })
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::npkg_v3_core::{SealPermit, SealPermitProvenance}; fn forge() -> SealPermit { SealPermit { exec_len: 4, exec_image_blake3: [0u8; 32], provenance: SealPermitProvenance::Admitted } }
/// ```
/// ```compile_fail,E0599
/// use noble_verify_core::npkg_v3_core::SealPermit; fn dup(permit: SealPermit) -> SealPermit { permit.clone() }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct SealPermit {
    exec_len: usize,
    exec_image_blake3: [u8; 32],
    provenance: SealPermitProvenance,
}
impl SealPermit {
    pub const fn exec_len(&self) -> usize {
        self.exec_len
    }
    pub const fn exec_image_blake3(&self) -> &[u8; 32] {
        &self.exec_image_blake3
    }
    pub const fn provenance(&self) -> SealPermitProvenance {
        self.provenance
    }
    pub const fn is_admitted(&self) -> bool {
        matches!(self.provenance, Prov::Admitted)
    }
    pub const fn is_integrity_admitted(&self) -> bool {
        matches!(self.provenance, Prov::IntegrityBindingOnly)
    }
    pub fn matches_staged_bytes(&self, staged_code: &[u8]) -> bool {
        let Self {
            exec_len,
            exec_image_blake3,
            provenance: _,
        } = self;
        staged_code.len() == *exec_len && ct_root_eq(&blake3_bytes(staged_code), exec_image_blake3)
    }
}
fn map_ouroboros_err(e: OuroborosBindingError) -> NpkgV3Error {
    use OuroborosBindingError as O;
    v3err!(
        match e {
            O::NonNpkgV3Container => K::StructuralInvalid,
            O::CodeDefNotReferenced => K::CodeNotReferenced,
            O::MeaningClosureMismatch => K::MeaningClosureMismatch,
            O::DevKeyNotRejected => K::DevKeyForbidden,
            _ => K::CodeBindingMismatch,
        },
        format!("ouroboros: {e:?}")
    )
}
fn check_v3_custody(
    view: &View<'_>,
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> V3Res<(Cc, bool)> {
    let (custody, is_dev_key) = auth_custody_and_dev_key(auth);
    verify_npkg_v3_custody_and_binding_counts(
        view.structure().version(),
        custody,
        is_dev_key,
        view.structure().symbols().len(),
        policy.expected_statements.len(),
        policy.symbol_bindings.len(),
    )
    .map_err(map_custody_binding_err)?;
    Ok((custody, is_dev_key))
}
pub fn verify_npkg_v3_and_replay_code_bound<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3CodeBound<'a>, NpkgV3Error> {
    let view = verify_npkg_v3_and_replay_nld1(npkg_bytes, auth, &policy.replay_policy())?;
    let (custody, is_dev_key) = check_v3_custody(&view, auth, policy)?;
    req_v3!(
        view.statement_bound(),
        K::UnboundStatement,
        "missing statement binding"
    );
    req_v3!(
        view.code_bound(),
        K::BindingRequired,
        "missing code binding"
    );
    let (dev_key_ok, mut wits) = (
        !(matches!(custody, Cc::Production) && is_dev_key),
        Vec::with_capacity(view.structure().proof_entries().len()),
    );
    for (entry, rep) in view
        .structure()
        .proof_entries()
        .iter()
        .zip(view.replayed_symbols())
    {
        let binding = policy
            .symbol_bindings
            .get(&entry.symbol_key())
            .ok_or_else(|| v3err!(K::BindingRequired, "missing binding"))?;
        let obs = rep
            .kernel_report()
            .meaning_closure_blake3()
            .ok_or_else(|| v3err!(K::CodeBindingMismatch, "missing closure"))?;
        wits.push(
            verify_genesis_delta_code_binding(
                npkg_bytes,
                entry.rx_bytes(),
                entry.rx_bytes(),
                true,
                &obs,
                &binding.meaning_closure_blake3,
                dev_key_ok,
            )
            .map_err(map_ouroboros_err)?,
        );
    }
    req_v3!(
        wits.len() == view.structure().symbols().len() && !wits.is_empty(),
        K::CodeBindingMismatch,
        "incomplete Genesis witnesses"
    );
    Ok(NpkgV3CodeBound {
        view,
        verus_genesis_witnesses: wits,
    })
}
fn pre_admit_check(
    auth: &NpkgV3Auth<'_>,
    p: &NpkgV3AdmissionPolicy<'_>,
    allow_int: bool,
) -> V3Res<()> {
    req_v3!(
        !npkg_v3_auth_is_unauthenticated(auth),
        K::Unauthenticated,
        "unauth v3"
    );
    req_v3!(
        allow_int
            || !p
                .expected_statements
                .values()
                .any(statement_is_integrity_only_nonempty),
        K::IntegrityOnlyNotIsaRefinement,
        "integrity-only `*CodeNonEmpty` needs verify_npkg_v3_and_admit_integrity_only"
    );
    Ok(())
}
fn post_admit_check<'a>(
    cb: NpkgV3CodeBound<'a>,
    auth: &NpkgV3Auth<'_>,
    p: &NpkgV3AdmissionPolicy<'_>,
) -> V3Res<NpkgV3CodeBound<'a>> {
    let _ = check_v3_custody(cb.view(), auth, p)?;
    req_v3!(
        cb.view().authenticated()
            && cb.view().admitted()
            && cb.verus_genesis_witness_count() == cb.view().structure().symbols().len()
            && cb.verus_genesis_witness_count() >= 1,
        K::Unauthenticated,
        "unauth replay"
    );
    Ok(cb)
}
pub fn verify_npkg_v3_and_admit<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3Admitted<'a>, NpkgV3Error> {
    pre_admit_check(auth, policy, false)?;
    let cb = verify_npkg_v3_and_replay_code_bound(npkg_bytes, auth, policy)?;
    Ok(NpkgV3Admitted {
        code_bound: post_admit_check(cb, auth, policy)?,
    })
}
pub fn verify_npkg_v3_and_admit_integrity_only<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> V3Res<NpkgV3IntegrityAdmitted<'a>> {
    pre_admit_check(auth, policy, true)?;
    let cb = verify_npkg_v3_and_replay_code_bound(npkg_bytes, auth, policy)?;
    Ok(NpkgV3IntegrityAdmitted {
        code_bound: post_admit_check(cb, auth, policy)?,
    })
}
fn seal_slot_with_verified_permit(
    staged: WxPageSlot,
    permit: &SealPermit,
    staged_code: &[u8],
    allowed: Prov,
) -> Result<WxPageSlot, WxHotswapError> {
    wx_seal_rx_after_verify(
        staged,
        permit.is_admitted() || permit.provenance() == allowed,
        permit.matches_staged_bytes(staged_code),
    )
}
#[doc = "```compile_fail,E0308\nuse noble_pcc_elf_core::wx_hotswap_core::wx_begin_stage; use noble_verify_core::npkg_v3_core::wx_seal_rx_with_permit; fn f(c: &[u8]) { let _ = wx_seal_rx_with_permit(wx_begin_stage(0x1000, 1, c.len() as u64, 1).unwrap(), c, c); }\n```"]
#[doc = "```compile_fail,E0308\nuse noble_pcc_elf_core::wx_hotswap_core::wx_begin_stage; use noble_verify_core::npkg_v3_core::{wx_seal_rx_with_permit, NpkgV3CodeBound}; fn f(cb: &NpkgV3CodeBound<'_>, c: &[u8]) { let _ = wx_seal_rx_with_permit(wx_begin_stage(0x1000, 1, c.len() as u64, 1).unwrap(), cb, c); }\n```"]
pub fn wx_seal_rx_with_permit(
    staged: WxPageSlot,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<WxPageSlot, WxHotswapError> {
    seal_slot_with_verified_permit(staged, permit, staged_code, Prov::Admitted)
}
macro_rules! def_wx_seal_fn {
    ($name:ident, $prov:ident) => {
        pub fn $name(
            staged: WxPageSlot,
            permit: &SealPermit,
            staged_code: &[u8],
        ) -> Result<WxPageSlot, WxHotswapError> {
            seal_slot_with_verified_permit(staged, permit, staged_code, Prov::$prov)
        }
    };
}
def_wx_seal_fn!(wx_seal_rx_with_code_bound_permit, CodeBoundOnly);
def_wx_seal_fn!(wx_seal_rx_with_integrity_permit, IntegrityBindingOnly);
#[doc = "```compile_fail,E0308\nuse noble_pcc_elf_core::wx_hotswap_core::wx_begin_stage; use noble_verify_core::npkg_v3_core::{wx_seal_rx_for_admitted, NpkgV3CodeBound}; fn f(cb: &NpkgV3CodeBound<'_>, c: &[u8]) { let _ = wx_seal_rx_for_admitted(wx_begin_stage(0x1000, 1, c.len() as u64, 1).unwrap(), cb, c); }\n```"]
pub fn wx_seal_rx_for_admitted(
    staged: WxPageSlot,
    admitted: &NpkgV3Admitted<'_>,
    staged_code: &[u8],
) -> Result<WxPageSlot, WxHotswapError> {
    wx_seal_rx_with_permit(
        staged,
        &admitted
            .mint_seal_permit()
            .map_err(|_| WxHotswapError::BytesHashMismatch)?,
        staged_code,
    )
}
#[doc = "```compile_fail,E0308\nuse noble_verify_core::{npkg_v3_core::stage_and_seal_exec_port_with_permit, ports::ExecMemoryPort}; fn f<M: ExecMemoryPort>(m: &mut M, c: &[u8]) { let _ = stage_and_seal_exec_port_with_permit(m, c, c); }\n```"]
pub fn stage_and_seal_exec_port_with_permit<M: ExecMemoryPort>(
    mem: &mut M,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<SealedExecRegion, ExecMemoryError> {
    let em = |m: &str| ExecMemoryError::new(E_NPKG_V3_UNAUTHENTICATED, m);
    let (h_isa, s_isa) = NpkgExecArch::native().map_or((0u16, 1u16), |a| {
        let id = a.meta().1;
        (id, id)
    });
    let w = verify_npkg_v3_seal_preconditions(
        h_isa,
        s_isa,
        staged_code.len(),
        permit.exec_len(),
        MIN_SEAL_PAGE_SIZE,
        *permit.exec_image_blake3(),
        blake3_bytes(staged_code),
        true,
    )
    .map_err(|e| ExecMemoryError::new(E_NPKG_V3_UNAUTHENTICATED, format!("SealPermit ({e:?})")))?;
    ensure!(w.exec_len() == permit.exec_len(), em("SealPermit mismatch"));
    let region = mem.alloc_rw_pages(w.exec_len())?;
    mem.write_code(region, 0, staged_code)?;
    let sealed = mem.seal_rx_and_flush(region)?;
    ensure!(
        sealed.byte_len() == w.exec_len()
            && verify_sealed_rx_digest_parity(&w.digest(), &sealed.code_blake3()).is_ok(),
        em("sealed RX diverged")
    );
    Ok(sealed)
}
pub fn verify_npkg_v3_structural_only_unadmitted<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    base_checkpoint: &BaseEnvCheckpoint,
    limits: KernelCheckLimits,
) -> V3Res<NpkgV3SpecVerifiedView<'a>> {
    verify_npkg_v3_and_replay_nld1(
        npkg_bytes,
        auth,
        &NpkgV3ReplayPolicy {
            base_checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: None,
            symbol_bindings: None,
            limits,
        },
    )
}
