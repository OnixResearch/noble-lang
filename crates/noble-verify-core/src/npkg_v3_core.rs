#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` `.npkg` v3 Container, Mandatory `NLD1` Proof-Table, `NoStdLeanKernel` CIC Replay & Dev-Key Firewall.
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
#[inline]
fn fail<T>(kind: NpkgV3ErrorKind, msg: impl Into<String>) -> Result<T, NpkgV3Error> {
    Err(NpkgV3Error::new(kind, msg))
}
#[inline]
fn serr(msg: impl Into<String>) -> NpkgV3Error {
    NpkgV3Error::new(NpkgV3ErrorKind::StructuralInvalid, msg)
}
macro_rules! req_v3 {
    ($c:expr, $k:expr, $m:expr) => {
        if !$c {
            return fail($k, $m);
        }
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
pub fn is_dev_ci_lms_pubkey_bytes(b: &[u8]) -> bool {
    crate::pqc_lms::is_dev_ci_lms_pubkey_bytes(b)
}
pub fn is_dev_ci_hss_pubkey_bytes(b: &[u8]) -> bool {
    crate::pqc_lms::is_dev_ci_hss_pubkey_bytes(b)
}
pub fn is_dev_ci_lms_pubkey(pk: &LmsPublicKey) -> bool {
    is_dev_ci_lms_pubkey_bytes(&pk.to_bytes())
}
pub fn is_dev_ci_hss_pubkey(pk: &HssPublicKey) -> bool {
    is_dev_ci_hss_pubkey_bytes(&pk.to_bytes())
}
fn auth_custody_and_dev_key(auth: &NpkgV3Auth<'_>) -> (CoreNpkgCustodyProfile, bool) {
    let to_c = |p| match p {
        ReleaseKeyCustodyProfile::ProductionRelease => CoreNpkgCustodyProfile::Production,
        ReleaseKeyCustodyProfile::DevTestOnly => CoreNpkgCustodyProfile::DevTestOnly,
    };
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: _,
            expected_exec_text_blake3: _,
            expected_artifact_blake3: _,
        } => (CoreNpkgCustodyProfile::Production, false),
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
    use NpkgV3ErrorKind as K;
    let (k, m) = match err {
        E::LegacyContainerRetired => (K::LegacyUnreplayedRetired, "legacy .npkg v1/v2 retired"),
        E::UnsupportedFutureVersion => (K::StructuralInvalid, "bad .npkg version"),
        E::DevKeyForbiddenInProduction => (K::DevKeyForbidden, "CI dev LMS key forbidden"),
        E::EmptyExecSymbols => (K::MissingEmbeddedNld1, "need >= 1 symbol"),
        E::InsufficientStatements => (K::UnboundStatement, "statements incomplete"),
        E::InsufficientCodeBindings => (K::BindingRequired, "bindings incomplete"),
    };
    NpkgV3Error::new(k, m)
}
pub fn enforce_release_lms_key_custody(
    pubkey: &LmsPublicKey,
    profile: ReleaseKeyCustodyProfile,
) -> Result<(), NpkgV3Error> {
    req_v3!(
        !(matches!(profile, ReleaseKeyCustodyProfile::ProductionRelease)
            && is_dev_ci_lms_pubkey(pubkey)),
        NpkgV3ErrorKind::DevKeyForbidden,
        "CI dev LMS key forbidden"
    );
    Ok(())
}
pub fn enforce_release_hss_key_custody(
    pubkey: &HssPublicKey,
    profile: ReleaseKeyCustodyProfile,
) -> Result<(), NpkgV3Error> {
    enforce_release_lms_key_custody(pubkey.top_pk(), profile)
}
pub fn enforce_single_executable_container_magic(bytes: &[u8]) -> Result<(), NpkgV3Error> {
    validate_single_executable_container_magic(bytes)
        .map_err(|_| serr("E_SECONDARY_CONTAINER_FORBIDDEN: only .npkg v3"))
}
pub fn reject_legacy_v1_v2_container(b: &[u8]) -> Result<(), NpkgV3Error> {
    if b.len() >= 12 {
        let (m, v) = (&b[0..8], read_u32_le(b, 8).unwrap_or(0));
        req_v3!(
            !((m == NPKG_MAGIC && v == NPKG_VERSION)
                || (m == NPKG_MAGIC_V2 && v == NPKG_VERSION_V2)),
            NpkgV3ErrorKind::LegacyUnreplayedRetired,
            format!("legacy .npkg v{v} retired")
        );
    }
    Ok(())
}
pub fn enforce_default_spec_verified_mode(mode: ReleaseAdmissionMode) -> Result<(), NpkgV3Error> {
    req_v3!(
        matches!(mode, ReleaseAdmissionMode::AllowUnreplayedAuthOnly),
        NpkgV3ErrorKind::UnreplayedForbiddenByDefault,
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NpkgLmsSigningInputsV3 {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub exec_text_blake3: [u8; 32],
    pub metadata_blake3: [u8; 32],
    pub symtab_blake3: [u8; 32],
    pub witness_blake3: [u8; 32],
    pub approval_blake3: [u8; 32],
    pub proof_table_blake3: [u8; 32],
    pub layout: NpkgFatLayoutMode,
    pub elf_kind: NpkgElfKind,
    pub version: u32,
    pub verification_depth: u32,
}
pub fn canonical_npkg_lms_signing_message_v3(i: &NpkgLmsSigningInputsV3) -> Vec<u8> {
    let NpkgLmsSigningInputsV3 {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        metadata_blake3,
        symtab_blake3,
        witness_blake3,
        approval_blake3,
        proof_table_blake3,
        layout,
        elf_kind,
        version,
        verification_depth,
    } = i;
    let (v, d) = (version.to_le_bytes(), verification_depth.to_le_bytes());
    build_npkg_lms_msg(
        NPKG_LMS_SIGNING_DOMAIN_V3,
        &[
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            exec_text_blake3,
            metadata_blake3,
            symtab_blake3,
            witness_blake3,
            approval_blake3,
            proof_table_blake3,
        ],
        &[
            layout.wire_byte(),
            elf_kind.wire_byte(),
            v[0],
            v[1],
            v[2],
            v[3],
            d[0],
            d[1],
            d[2],
            d[3],
        ],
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
    pub fn native_exec_image(&self) -> Result<Cow<'a, [u8]>, NpkgV3Error> {
        self.exec_image_for_arch(
            NpkgExecArch::native().ok_or_else(|| {
                NpkgV3Error::new(NpkgV3ErrorKind::ExecArchAbsent, "no native arch")
            })?,
        )
    }
    pub fn lms_signing_inputs_v3(&self) -> NpkgLmsSigningInputsV3 {
        let h = &self.h;
        NpkgLmsSigningInputsV3 {
            spec_id: h.spec_id,
            contract_id: h.contract_id,
            abi_id: h.abi_id,
            artifact_blake3: h.artifact_blake3,
            exec_text_blake3: h.exec_text_blake3,
            metadata_blake3: h.metadata_blake3,
            symtab_blake3: h.symtab_blake3,
            witness_blake3: h.witness_blake3,
            approval_blake3: h.approval_blake3,
            proof_table_blake3: self.proof_table_blake3,
            layout: self.layout,
            elf_kind: self.elf_kind,
            version: h.version,
            verification_depth: self.verification_depth,
        }
    }
    pub fn exec_image_for_arch(&self, arch: NpkgExecArch) -> Result<Cow<'a, [u8]>, NpkgV3Error> {
        let flags: Vec<bool> = self
            .symbols
            .iter()
            .map(|s| {
                Ok(NpkgExecArch::of_profile(
                    NpkgCoreIsaProfile::parse_relaxed(s.isa()).ok_or_else(|| serr("bad ISA"))?,
                ) == Some(arch))
            })
            .collect::<Result<_, NpkgV3Error>>()?;
        req_v3!(
            flags.iter().any(|&m| m),
            NpkgV3ErrorKind::ExecArchAbsent,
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
    pub const fn of_profile(p: NpkgCoreIsaProfile) -> Option<Self> {
        match p {
            NpkgCoreIsaProfile::X86_64Avx512Vl
            | NpkgCoreIsaProfile::X86_64Avx2
            | NpkgCoreIsaProfile::X86_64Baseline => Some(Self::X86_64),
            NpkgCoreIsaProfile::Aarch64Neon => Some(Self::Aarch64),
            NpkgCoreIsaProfile::Riscv64 => Some(Self::Riscv64),
            NpkgCoreIsaProfile::Wasm32 => None,
        }
    }
    pub const fn trap_fill_byte(self) -> u8 {
        match self {
            Self::X86_64 => 0xCC,
            Self::Aarch64 | Self::Riscv64 => 0x00,
        }
    }
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
            Self::Riscv64 => "riscv64",
        }
    }
    const fn elf_machine(self) -> u16 {
        match self {
            Self::X86_64 => EM_X86_64,
            Self::Aarch64 => EM_AARCH64,
            Self::Riscv64 => EM_RISCV,
        }
    }
}
fn sym_rx_range(sym: &NpkgFlatSymbolEntry, max_len: usize) -> Result<Range<usize>, NpkgV3Error> {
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
    pub expected_symbol_spec_ids: Option<&'a BTreeMap<(String, String), [u8; 32]>>,
    pub expected_statements: Option<&'a BTreeMap<(String, String), OptionBNoStdExprAst>>,
    pub symbol_bindings: Option<&'a BTreeMap<(String, String), DeltaCodeBinding>>,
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
fn hdr_u32(b: &[u8], off: usize) -> Result<u32, NpkgV3Error> {
    read_u32_le(b, off).ok_or_else(|| serr("trunc v3"))
}
fn hdr_u64(b: &[u8], off: usize) -> Result<u64, NpkgV3Error> {
    read_u64_le(b, off).ok_or_else(|| serr("trunc v3"))
}
fn map_v3_core_err(err: NpkgV3CoreError, ctx: &'static str) -> NpkgV3Error {
    use NpkgV3CoreError as E;
    use NpkgV3ErrorKind as K;
    NpkgV3Error::new(
        match err {
            E::UnverifiedDepthForbidden => K::UnverifiedForbidden,
            E::MissingProofTableFlag
            | E::MissingEmbeddedNld1
            | E::ProofCountMismatch
            | E::EmptyNld1Blob => K::MissingEmbeddedNld1,
            E::ProofPaddingTamper => K::ProofTampered,
            _ => K::StructuralInvalid,
        },
        format!("{ctx} ({err:?})"),
    )
}
pub fn verify_npkg_v3_structural_bytes<'a>(
    b: &'a [u8],
) -> Result<NpkgV3StructuralView<'a>, NpkgV3Error> {
    use NpkgV3ErrorKind as K;
    reject_legacy_v1_v2_container(b)?;
    let file_len_u64 = u64::try_from(b.len()).map_err(|_| serr("len ovf"))?;
    req_v3!(
        b.len() >= NPKG_V3_HEADER_SIZE_USIZE && file_len_u64 <= NPKG_MAX_FILE_BYTES,
        K::StructuralInvalid,
        "bad v3 len"
    );
    let h = parse_npkg_base_header(b, || serr("trunc v3 hdr"))?;
    req_v3!(
        h.magic == NPKG_MAGIC_V3
            && h.version == NPKG_VERSION_V3
            && (h.flags & !NPKG_V3_KNOWN_FLAGS_MASK) == 0,
        K::StructuralInvalid,
        "bad v3 magic/ver/flags"
    );
    let (ext_hdr_64, pt_off, pt_len, pt_count, pt_esz, verification_depth, v3_res, pt_blake3) = (
        read_arr_with::<64, _>(b, NPKG_HEADER_SIZE, || serr("trunc v3"))?,
        hdr_u64(b, 512)?,
        hdr_u64(b, 520)?,
        hdr_u32(b, 528)?,
        hdr_u32(b, 532)?,
        hdr_u32(b, 536)?,
        hdr_u32(b, 540)?,
        read_arr_with::<32, _>(b, 544, || serr("trunc v3"))?,
    );
    req_v3!(
        h.reserved_zero == 0 && v3_res == 0 && h.total_file_len == file_len_u64,
        K::StructuralInvalid,
        "bad reserved/len"
    );
    req_v3!(
        ct_root_eq(&compute_v3_ext_header_blake3(&ext_hdr_64), &h.slot_448)
            && ct_root_eq(
                &blake3_bytes(&b[0..NPKG_HEADER_HASH_COVERED]),
                &h.header_blake3
            ),
        K::ProofTampered,
        "hdr/ext hash mismatch"
    );
    let elf_kind = decode_elf_kind_from_flags(h.flags, || serr("need ELF_EXEC xor ELF_DYN"))?;
    h.check_section_flags_and_sizes(true)
        .map_err(|_| serr("bad section hdr"))?;
    validate_npkg_v3_section_layout(
        h.version,
        h.flags,
        verification_depth,
        file_len_u64,
        h.symtab_count,
        h.payload_off,
        h.payload_len,
        h.exec_text_off,
        h.exec_text_len,
        pt_off,
        pt_len,
        pt_count,
        pt_esz,
    )
    .map_err(|e| map_v3_core_err(e, "layout"))?;
    let s = verify_common_npkg_sections(
        b,
        &h,
        NPKG_V3_HEADER_SIZE_USIZE,
        Some((pt_off, pt_len, pt_blake3, "proof_table")),
        serr,
        |p, n| serr(format!("{p}/{n} overlap")),
        |byte, off| NpkgV3Error::new(K::ProofTampered, format!("pad 0x{byte:02x}@{off}")),
        |_| NpkgV3Error::new(K::ProofTampered, "v3 section hash"),
        || NpkgV3Error::new(K::ProofTampered, "v3 artifact hash"),
    )?;
    let layout = NpkgFatLayoutMode::from_is_fat_flag(h.flags);
    let (symbols, profs) =
        decode_npkg_symtab(s.symtab, &h, NPKG_V3_HEADER_SIZE, layout, true, |_, m| {
            serr(m)
        })?;
    let (sbounds, isas): (Vec<_>, Vec<_>) = symbols
        .iter()
        .zip(&profs)
        .map(|(sym, &p)| (sym.stack_bound_bytes(), p.wire_id()))
        .unzip();
    verify_v3_exec_text_coverage_and_padding(s.exec_text, &symbols, &profs)?;
    let fat_slices = match layout {
        NpkgFatLayoutMode::SingleIsa => {
            req_v3!(
                verify_or_borrow_isa_code(s.payload, elf_kind, profs[0])?.as_ref() == s.exec_text,
                K::ArtifactBindingMismatch,
                "payload != exec_text"
            );
            Vec::new()
        }
        NpkgFatLayoutMode::FatMultiIsa => {
            decode_v3_nfat_directory(s.payload, elf_kind, s.exec_text, &symbols, &profs)?
        }
    };
    let (n, pt_hdr) = (
        symbols.len(),
        parse_npkg_v3_proof_table_header(s.extra, h.symtab_count)
            .map_err(|e| map_v3_core_err(e, "pt hdr"))?,
    );
    let (mut geoms, mut raw_entries, mut proof_entries) = (
        Vec::with_capacity(n),
        Vec::with_capacity(n),
        Vec::with_capacity(n),
    );
    for idx in 0..n {
        let e = &s.extra
            [(NPKG_PROOF_TABLE_HEADER_BYTES as usize) + idx * (NPKG_PROOF_ENTRY_BYTES as usize)..]
            [..NPKG_PROOF_ENTRY_BYTES as usize];
        req_v3!(
            hdr_u32(e, 188)? == 0,
            K::StructuralInvalid,
            "pt reserved != 0"
        );
        geoms.push(NpkgV3ProofEntryGeom {
            nld1_off: hdr_u64(e, 160)?,
            nld1_len: hdr_u64(e, 168)?,
            stack_bound_bytes: hdr_u32(e, 176)?,
            isa_wire_id: hdr_u32(e, 180)?,
            verification_depth: hdr_u32(e, 184)?,
        });
        let r32 = |o| read_arr_with::<32, _>(e, o, || serr("trunc pt"));
        raw_entries.push((
            r32(0)?,
            r32(32)?,
            r32(64)?,
            r32(96)?,
            r32(128)?,
            decode_nul_padded_with(&e[192..256], "target_root", serr)?,
        ));
    }
    validate_npkg_v3_proof_bijection(pt_len, pt_hdr.dir_end, &geoms, &sbounds, &isas)
        .map_err(|e| map_v3_core_err(e, "bijection"))?;
    validate_npkg_v3_proof_table_zero_gaps(s.extra, pt_hdr.dir_end, &geoms)
        .map_err(|e| map_v3_core_err(e, "zero gaps"))?;
    for (idx, ((geom, (es, ec, ea, eart, enld, target_root)), (sym, &profile))) in geoms
        .into_iter()
        .zip(raw_entries)
        .zip(symbols.iter().zip(&profs))
        .enumerate()
    {
        let rx_bytes = &s.exec_text[sym_rx_range(sym, s.exec_text.len())?];
        req_v3!(
            ct_root_eq(&ec, &h.contract_id)
                && ct_root_eq(&ea, &h.abi_id)
                && ct_root_eq(&blake3_bytes(rx_bytes), &eart),
            K::ArtifactBindingMismatch,
            "pt binding mismatch"
        );
        let nld1_slice = checked_slice_with(s.extra, geom.nld1_off, geom.nld1_len, "nld1", serr)?;
        req_v3!(
            ct_root_eq(&blake3_bytes(nld1_slice), &enld),
            K::ProofTampered,
            "NLD1 hash mismatch"
        );
        let _ = decode_binary_delta_export_with_limit(nld1_slice, MAX_DELTA_WIRE_BYTES)
            .map_err(|e| NpkgV3Error::new(K::ProofTampered, format!("bad NLD1: {e}")))?;
        proof_entries.push(NpkgV3ProofEntry {
            symbol_index: idx,
            symbol_name: sym.name().to_owned(),
            isa_profile: profile,
            spec_id: es,
            contract_id: ec,
            abi_id: ea,
            artifact_blake3: eart,
            nld1_blake3: enld,
            stack_bound_bytes: geom.stack_bound_bytes,
            verification_depth: geom.verification_depth,
            target_root,
            nld1_slice,
            rx_bytes,
        });
    }
    Ok(NpkgV3StructuralView {
        layout,
        elf_kind,
        verification_depth,
        proof_table_off: pt_off,
        proof_table_len: pt_len,
        proof_table_blake3: pt_blake3,
        h,
        s,
        symbols,
        fat_slices,
        proof_entries,
    })
}
fn verify_v3_gap_padding_for_isa(
    gap: &[u8],
    gap_offset: usize,
    isa: NpkgCoreIsaProfile,
) -> Result<(), NpkgV3Error> {
    if gap.is_empty() || gap.iter().all(|&b| b == 0) {
        return Ok(());
    }
    let ok = match isa {
        NpkgCoreIsaProfile::X86_64Baseline
        | NpkgCoreIsaProfile::X86_64Avx2
        | NpkgCoreIsaProfile::X86_64Avx512Vl => {
            gap.iter().all(|&b| matches!(b, 0x00 | 0x90 | 0xcc))
        }
        NpkgCoreIsaProfile::Wasm32 => false,
        NpkgCoreIsaProfile::Aarch64Neon | NpkgCoreIsaProfile::Riscv64 => {
            let nop = if matches!(isa, NpkgCoreIsaProfile::Aarch64Neon) {
                [0x1f, 0x20, 0x03, 0xd5]
            } else {
                [0x13, 0x00, 0x00, 0x00]
            };
            gap_offset % 4 == 0
                && gap.len() % 4 == 0
                && gap.chunks_exact(4).all(|c| c == [0, 0, 0, 0] || c == nop)
        }
    };
    req_v3!(ok, NpkgV3ErrorKind::ProofTampered, "bad exec_text gap");
    Ok(())
}
fn verify_v3_exec_text_coverage_and_padding(
    exec_text: &[u8],
    symbols: &[NpkgFlatSymbolEntry],
    profs: &[NpkgCoreIsaProfile],
) -> Result<(), NpkgV3Error> {
    req_v3!(
        !symbols.is_empty() && symbols.len() == profs.len(),
        NpkgV3ErrorKind::StructuralInvalid,
        "missing syms"
    );
    let mut intervals: Vec<_> = symbols
        .iter()
        .zip(profs)
        .map(|(s, &p)| {
            let r = sym_rx_range(s, exec_text.len())?;
            Ok((r.start, r.end, p))
        })
        .collect::<Result<_, NpkgV3Error>>()?;
    intervals.sort_by_key(|&(s, e, _)| (s, e));
    let (mut cur, mut prev) = (0usize, None);
    for &(start, end, p) in &intervals {
        req_v3!(
            start >= cur,
            NpkgV3ErrorKind::StructuralInvalid,
            "overlapping syms"
        );
        verify_v3_gap_padding_for_isa(
            &exec_text[cur..start],
            cur,
            match prev {
                Some(pp) if pp != p => NpkgCoreIsaProfile::Wasm32,
                _ => p,
            },
        )?;
        cur = end;
        prev = Some(p);
    }
    if let Some(last) = prev {
        verify_v3_gap_padding_for_isa(&exec_text[cur..], cur, last)?;
    }
    Ok(())
}
fn verify_v3_elf64_payload_for_isa(
    elf_bytes: &[u8],
    elf_kind: NpkgElfKind,
    isa_profile: NpkgCoreIsaProfile,
) -> Result<Vec<u8>, NpkgV3Error> {
    let target_isa = match isa_profile {
        NpkgCoreIsaProfile::X86_64Avx512Vl
        | NpkgCoreIsaProfile::X86_64Avx2
        | NpkgCoreIsaProfile::X86_64Baseline => TargetIsa::X86_64,
        NpkgCoreIsaProfile::Aarch64Neon => TargetIsa::Aarch64,
        NpkgCoreIsaProfile::Riscv64 => TargetIsa::Riscv64,
        NpkgCoreIsaProfile::Wasm32 => return Err(serr("wasm32 != ELF64")),
    };
    let hdr = parse_elf64_header_for_isa(elf_bytes, target_isa)
        .map_err(|e| serr(format!("ELF64: {e:?}")))?;
    req_v3!(
        hdr.e_type
            == match elf_kind {
                NpkgElfKind::Exec => ET_EXEC,
                NpkgElfKind::Dyn => ET_DYN,
            }
            && hdr.e_phnum != 0,
        NpkgV3ErrorKind::StructuralInvalid,
        "bad ELF64 hdr"
    );
    validate_isa_entry_point(target_isa, hdr.e_entry)
        .map_err(|e| serr(format!("e_entry: {e:?}")))?;
    if matches!(elf_kind, NpkgElfKind::Exec) {
        validate_static_pvh_phdr_and_shdr(elf_bytes, &hdr)
            .map_err(|e| serr(format!("PVH: {e:?}")))?;
    }
    let (phoff, mut pt_loads, mut pt_dynamic, mut entry_ok) = (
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
        let (p_type, p_flags) = (hdr_u32(elf_bytes, base)?, hdr_u32(elf_bytes, base + 4)?);
        req_v3!(
            p_type != PT_INTERP
                && p_type != PT_TLS
                && !(p_type == PT_GNU_STACK && (p_flags & PF_X) != 0),
            NpkgV3ErrorKind::StructuralInvalid,
            "forbidden phdr"
        );
        if p_type != PT_DYNAMIC && p_type != PT_LOAD {
            continue;
        }
        let (p_offset, p_vaddr, p_paddr, p_filesz, p_memsz) = (
            hdr_u64(elf_bytes, base + 8)?,
            hdr_u64(elf_bytes, base + 16)?,
            hdr_u64(elf_bytes, base + 24)?,
            hdr_u64(elf_bytes, base + 32)?,
            hdr_u64(elf_bytes, base + 40)?,
        );
        if p_type == PT_DYNAMIC {
            req_v3!(
                !matches!(elf_kind, NpkgElfKind::Exec)
                    && pt_dynamic.is_none()
                    && p_filesz == p_memsz
                    && p_filesz != 0
                    && (p_filesz % 16) == 0,
                NpkgV3ErrorKind::StructuralInvalid,
                "bad PT_DYNAMIC"
            );
            pt_dynamic = Some((p_offset, p_vaddr, p_filesz));
        } else {
            req_v3!(
                (p_flags & (PF_W | PF_X)) != (PF_W | PF_X),
                NpkgV3ErrorKind::StructuralInvalid,
                "W^X violation"
            );
            if hdr.e_entry != 0
                && (p_flags & PF_X) != 0
                && p_vaddr
                    .checked_add(p_filesz)
                    .ok_or_else(|| serr("PF_X ovf"))?
                    .gt(&hdr.e_entry)
                && hdr.e_entry >= p_vaddr
            {
                entry_ok = true;
            }
            pt_loads.push(PtLoadEntry {
                p_flags,
                p_offset,
                p_vaddr,
                p_paddr,
                p_filesz,
                p_memsz,
            });
        }
    }
    req_v3!(
        !pt_loads.is_empty(),
        NpkgV3ErrorKind::StructuralInvalid,
        "zero PT_LOAD"
    );
    pt_loads.sort_by_key(|s| s.p_vaddr);
    validate_pt_load_geometry(
        &pt_loads,
        u64::try_from(elf_bytes.len()).map_err(|_| serr("ELF size"))?,
    )
    .map_err(|e| serr(format!("PT_LOAD: {e:?}")))?;
    match elf_kind {
        NpkgElfKind::Exec => {
            validate_pvh_physical_placement(&pt_loads).map_err(|e| serr(format!("PVH: {e:?}")))?
        }
        NpkgElfKind::Dyn => validate_dynamic_carrier_header_and_pt_loads(&hdr, &pt_loads)
            .map_err(|e| serr(format!("dyn: {e:?}")))?,
    }
    req_v3!(
        hdr.e_entry == 0 || entry_ok,
        NpkgV3ErrorKind::StructuralInvalid,
        "e_entry outside PF_X"
    );
    if let Some((doff, dv, dsz)) = pt_dynamic {
        let (ds, dve) = (
            checked_slice_with(elf_bytes, doff, dsz, "pt_dyn", serr)?,
            dv.checked_add(dsz).ok_or_else(|| serr("dyn vaddr ovf"))?,
        );
        let seg = pt_loads
            .iter()
            .filter(|s| (s.p_flags & PF_X) == 0)
            .find(|s| {
                s.p_vaddr
                    .checked_add(s.p_filesz)
                    .is_some_and(|ve| dv >= s.p_vaddr && dve <= ve)
            })
            .ok_or_else(|| serr("PT_DYNAMIC unmapped"))?;
        req_v3!(
            checked_slice_with(
                elf_bytes,
                seg.p_offset
                    .checked_add(dv - seg.p_vaddr)
                    .ok_or_else(|| serr("dyn map ovf"))?,
                dsz,
                "pt_dyn_map",
                serr
            )? == ds,
            NpkgV3ErrorKind::StructuralInvalid,
            "PT_DYNAMIC split-view"
        );
        let (mut saw_null, mut off) = (false, 0usize);
        while off + 16 <= ds.len() {
            let (dt, v) = (hdr_u64(ds, off)? as i64, hdr_u64(ds, off + 8)?);
            if dt == 0 {
                saw_null = true;
                break;
            }
            req_v3!(
                matches!(dt, 4 | 5 | 6 | 10 | 14 | 0x6fff_fef5) || (dt == 11 && v == 24),
                NpkgV3ErrorKind::StructuralInvalid,
                "bad dyn tag"
            );
            off += 16;
        }
        req_v3!(
            saw_null,
            NpkgV3ErrorKind::StructuralInvalid,
            "missing DT_NULL"
        );
    }
    let exec_segs: Vec<&PtLoadEntry> = pt_loads
        .iter()
        .filter(|s| (s.p_flags & PF_X) != 0)
        .collect();
    req_v3!(
        exec_segs.len() == 1
            && exec_segs[0].p_filesz == exec_segs[0].p_memsz
            && exec_segs[0].p_filesz != 0,
        NpkgV3ErrorKind::StructuralInvalid,
        "need 1 PF_X PT_LOAD"
    );
    Ok(checked_slice_with(
        elf_bytes,
        exec_segs[0].p_offset,
        exec_segs[0].p_filesz,
        "elf_pf_x",
        serr,
    )?
    .to_vec())
}
fn decode_v3_nfat_directory<'a>(
    payload: &'a [u8],
    elf_kind: NpkgElfKind,
    exec_text: &[u8],
    symbols: &[NpkgFlatSymbolEntry],
    profs: &[NpkgCoreIsaProfile],
) -> Result<Vec<NpkgFatSliceRecord<'a>>, NpkgV3Error> {
    let hdr = parse_nfat_header(payload).map_err(|e| serr(format!("NFAT: {e:?}")))?;
    let (records, mut covered) = (
        decode_nfat_entries_with_hdr(
            payload,
            hdr.slice_count,
            hdr.dir_end,
            |e, c| serr(format!("NFAT {c}: {e:?}")),
            |_| serr("bad ISA wire_id"),
            serr,
            |_| NpkgV3Error::new(NpkgV3ErrorKind::ProofTampered, "fat slice hash"),
        )?,
        BTreeSet::new(),
    );
    for rec in &records {
        let isa = rec.isa_profile();
        let Some((lo, hi)) = symbols.iter().zip(profs).filter(|(_, &p)| p == isa).fold(
            None::<(usize, usize)>,
            |acc, (sym, _)| {
                let (lo, hi) = (
                    sym.exec_offset() as usize,
                    (sym.exec_offset() as usize).saturating_add(sym.size_bytes() as usize),
                );
                Some(acc.map_or((lo, hi), |(a, b)| (a.min(lo), b.max(hi))))
            },
        ) else {
            return fail(
                NpkgV3ErrorKind::ArtifactBindingMismatch,
                "orphan NFAT slice",
            );
        };
        let bound = verify_or_borrow_isa_code(rec.payload_slice(), elf_kind, isa)?;
        let end = lo.checked_add(bound.len()).ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::ArtifactBindingMismatch, "NFAT ovf")
        })?;
        let cross = symbols.iter().zip(profs).any(|(sym, &p)| {
            let s = sym.exec_offset() as usize;
            p != isa && s < end && s.saturating_add(sym.size_bytes() as usize) > lo
        });
        req_v3!(
            end >= hi && end <= exec_text.len() && bound.as_ref() == &exec_text[lo..end] && !cross,
            NpkgV3ErrorKind::ArtifactBindingMismatch,
            "NFAT != exec_text"
        );
        covered.insert(isa);
    }
    req_v3!(
        profs.iter().all(|p| covered.contains(p)),
        NpkgV3ErrorKind::ArtifactBindingMismatch,
        "missing NFAT slice"
    );
    Ok(records)
}
fn verify_or_borrow_isa_code<'a>(
    bytes: &'a [u8],
    elf_kind: NpkgElfKind,
    isa: NpkgCoreIsaProfile,
) -> Result<Cow<'a, [u8]>, NpkgV3Error> {
    if bytes.starts_with(&ELF_MAGIC) {
        Ok(Cow::Owned(verify_v3_elf64_payload_for_isa(
            bytes, elf_kind, isa,
        )?))
    } else {
        Ok(Cow::Borrowed(bytes))
    }
}
pub fn verify_npkg_v3_auth(
    structure: &NpkgV3StructuralView<'_>,
    auth: &NpkgV3Auth<'_>,
) -> Result<NpkgAuthVerdict, NpkgV3Error> {
    use NpkgV3ErrorKind as K;
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        } => {
            for (act, exp, k) in [
                (structure.spec_id(), *expected_spec_id, K::SpecIdMismatch),
                (
                    structure.exec_text_blake3(),
                    *expected_exec_text_blake3,
                    K::ArtifactBindingMismatch,
                ),
                (
                    structure.artifact_blake3(),
                    *expected_artifact_blake3,
                    K::ArtifactBindingMismatch,
                ),
            ] {
                req_v3!(exp.is_none_or(|e| ct_root_eq(act, &e)), k, "pin mismatch");
            }
            Ok(
                if expected_exec_text_blake3.is_some() && expected_artifact_blake3.is_some() {
                    NpkgAuthVerdict::KeylessBlake3Pin
                } else {
                    NpkgAuthVerdict::Unauthenticated
                },
            )
        }
        NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        }
        | NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            enforce_release_lms_key_custody(pubkey, *custody)?;
            let emb = matches!(
                auth,
                NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
                    pubkey: _,
                    signature: _,
                    custody: _
                }
            );
            req_v3!(
                !emb || !structure.approval_slice().is_empty(),
                K::LmsSignatureInvalid,
                "embedded LMS needs approval"
            );
            let msg = if emb {
                structure.canonical_embedded_lms_signing_message_v3()
            } else {
                structure.canonical_lms_signing_message_v3()
            };
            Ok(NpkgAuthVerdict::LmsVerified(
                verify_lms_signature(pubkey, signature, &msg).map_err(|e| {
                    NpkgV3Error::new(K::LmsSignatureInvalid, format!("LMS v3: {e}"))
                })?,
            ))
        }
        NpkgV3Auth::PinnedHssSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            enforce_release_hss_key_custody(pubkey, *custody)?;
            Ok(NpkgAuthVerdict::HssVerified(
                verify_hss_signature(
                    pubkey,
                    &structure.canonical_lms_signing_message_v3(),
                    signature,
                )
                .map_err(|e| NpkgV3Error::new(K::LmsSignatureInvalid, format!("HSS v3: {e}")))?,
            ))
        }
    }
}
pub fn verify_npkg_v3_and_replay_nld1<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    rp: &NpkgV3ReplayPolicy<'_>,
) -> Result<NpkgV3SpecVerifiedView<'a>, NpkgV3Error> {
    use NpkgV3ErrorKind as K;
    let (structure, kernel) = (
        verify_npkg_v3_structural_bytes(npkg_bytes)?,
        NoStdLeanKernel::new(),
    );
    let (auth_verdict, mut replayed_symbols) = (
        verify_npkg_v3_auth(&structure, auth)?,
        Vec::with_capacity(structure.proof_entries().len()),
    );
    for entry in structure.proof_entries() {
        let key = (
            entry.isa_profile().as_str().to_owned(),
            entry.symbol_name().to_owned(),
        );
        if let Some(specs) = rp.expected_symbol_spec_ids {
            req_v3!(
                specs
                    .get(&key)
                    .is_some_and(|exp| ct_root_eq(entry.spec_id(), exp)),
                K::SpecIdMismatch,
                "symbol spec_id mismatch"
            );
        }
        req_v3!(
            !rp.base_checkpoint
                .base_decl_names()
                .contains(entry.target_root()),
            K::MissingEmbeddedNld1,
            "target_root in base"
        );
        let (expected_stmt, binding) = (
            rp.expected_statements.and_then(|m| m.get(&key).cloned()),
            rp.symbol_bindings.and_then(|m| m.get(&key)),
        );
        req_v3!(
            rp.expected_statements.is_none() || expected_stmt.is_some(),
            K::UnboundStatement,
            "missing expected_statement"
        );
        req_v3!(
            rp.symbol_bindings.is_none() || binding.is_some(),
            K::BindingRequired,
            "missing symbol_binding"
        );
        req_v3!(
            binding.is_none() || expected_stmt.is_some(),
            K::UnboundStatement,
            "binding needs statement"
        );
        let policy = DeltaVerifyPolicy {
            target_root: Some(entry.target_root().to_owned()),
            expected_statement: expected_stmt,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits: rp.limits,
        };
        let report = match binding {
            Some(b) => kernel.verify_binary_delta_export_with_code_binding(
                rp.base_checkpoint,
                entry.nld1_slice(),
                &policy,
                b,
                entry.rx_bytes(),
            ),
            None => {
                kernel.verify_binary_delta_export(rp.base_checkpoint, entry.nld1_slice(), &policy)
            }
        }
        .map_err(|e| {
            NpkgV3Error::new(
                match e.code {
                    E_DELTA_CODE_BINDING_MISMATCH => K::CodeBindingMismatch,
                    E_DELTA_CODE_NOT_REFERENCED => K::CodeNotReferenced,
                    E_DELTA_MEANING_CLOSURE_MISMATCH => K::MeaningClosureMismatch,
                    _ => K::ReplayFailed,
                },
                format!(
                    "CIC replay `{}@{}`: {e}",
                    entry.symbol_name(),
                    entry.isa_profile().as_str()
                ),
            )
        })?;
        req_v3!(
            binding.is_none() || report.meaning_closure_blake3().is_some(),
            K::CodeBindingMismatch,
            "missing meaning closure"
        );
        req_v3!(
            report.delta_checked_decls() > 0 && report.delta_checked_theorems() > 0,
            K::MissingEmbeddedNld1,
            "zero delta theorems"
        );
        replayed_symbols.push(NpkgV3ReplayedSymbolReceipt {
            symbol_name: entry.symbol_name().to_owned(),
            isa_profile: entry.isa_profile(),
            target_root: entry.target_root().to_owned(),
            spec_id: *entry.spec_id(),
            artifact_blake3: *entry.artifact_blake3(),
            nld1_blake3: *entry.nld1_blake3(),
            kernel_report: report,
        });
    }
    req_v3!(
        replayed_symbols.len() == structure.symbols().len() && !replayed_symbols.is_empty(),
        K::MissingEmbeddedNld1,
        "incomplete replay"
    );
    Ok(NpkgV3SpecVerifiedView {
        structure,
        auth_verdict,
        code_bound: rp.symbol_bindings.is_some()
            && replayed_symbols
                .iter()
                .all(|r| r.kernel_report().meaning_closure_blake3().is_some()),
        replayed_symbols,
        statement_bound: rp.expected_statements.is_some(),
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
fn native_exec_len_and_hash(
    view: &NpkgV3SpecVerifiedView<'_>,
) -> Result<(usize, [u8; 32]), NpkgV3Error> {
    let img = view.structure().native_exec_image()?;
    Ok((img.len(), blake3_bytes(img.as_ref())))
}
fn statement_is_integrity_only_nonempty(stmt: &OptionBNoStdExprAst) -> bool {
    stmt.visit_consts(
        usize::MAX,
        || (),
        |n, is_proj| {
            Ok(!is_proj && {
                let s = n.rsplit('.').next().unwrap_or(n);
                s == "dogfoodCodeNonEmpty"
                    || s == "quineCodeNonEmpty"
                    || s.ends_with("CodeNonEmpty")
            })
        },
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
    pub fn verus_genesis_witness_count(&self) -> usize {
        self.verus_genesis_witnesses.len()
    }
    pub fn mint_code_bound_seal_permit(&self) -> Result<SealPermit, NpkgV3Error> {
        let (exec_len, exec_image_blake3) = native_exec_len_and_hash(&self.view)?;
        Ok(SealPermit {
            exec_len,
            exec_image_blake3,
            provenance: SealPermitProvenance::CodeBoundOnly,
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
    pub fn mint_seal_permit(&self) -> Result<SealPermit, NpkgV3Error> {
        let (exec_len, exec_image_blake3) = native_exec_len_and_hash(self.view())?;
        Ok(SealPermit {
            exec_len,
            exec_image_blake3,
            provenance: SealPermitProvenance::Admitted,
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
    pub fn mint_integrity_seal_permit(&self) -> Result<SealPermit, NpkgV3Error> {
        let (exec_len, exec_image_blake3) = native_exec_len_and_hash(self.view())?;
        Ok(SealPermit {
            exec_len,
            exec_image_blake3,
            provenance: SealPermitProvenance::IntegrityBindingOnly,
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
        matches!(self.provenance, SealPermitProvenance::Admitted)
    }
    pub const fn is_integrity_admitted(&self) -> bool {
        matches!(self.provenance, SealPermitProvenance::IntegrityBindingOnly)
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
pub fn verify_npkg_v3_and_replay_code_bound<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3CodeBound<'a>, NpkgV3Error> {
    let (view, (custody, is_dev_key)) = (
        verify_npkg_v3_and_replay_nld1(npkg_bytes, auth, &policy.replay_policy())?,
        auth_custody_and_dev_key(auth),
    );
    verify_npkg_v3_custody_and_binding_counts(
        view.structure().version(),
        custody,
        is_dev_key,
        view.structure().symbols().len(),
        policy.expected_statements.len(),
        policy.symbol_bindings.len(),
    )
    .map_err(map_custody_binding_err)?;
    req_v3!(
        view.statement_bound(),
        NpkgV3ErrorKind::UnboundStatement,
        "missing statement binding"
    );
    req_v3!(
        view.code_bound(),
        NpkgV3ErrorKind::BindingRequired,
        "missing code binding"
    );
    let (dev_key_ok, mut verus_genesis_witnesses) = (
        !(matches!(custody, CoreNpkgCustodyProfile::Production) && is_dev_key),
        Vec::with_capacity(view.structure().proof_entries().len()),
    );
    for (entry, replayed) in view
        .structure()
        .proof_entries()
        .iter()
        .zip(view.replayed_symbols())
    {
        let key = (
            entry.isa_profile().as_str().to_owned(),
            entry.symbol_name().to_owned(),
        );
        let binding = policy.symbol_bindings.get(&key).ok_or_else(|| {
            NpkgV3Error::new(NpkgV3ErrorKind::BindingRequired, "missing symbol_binding")
        })?;
        let observed_mc = replayed
            .kernel_report()
            .meaning_closure_blake3()
            .ok_or_else(|| {
                NpkgV3Error::new(
                    NpkgV3ErrorKind::CodeBindingMismatch,
                    "missing meaning closure",
                )
            })?;
        verus_genesis_witnesses.push(
            verify_genesis_delta_code_binding(
                npkg_bytes,
                entry.rx_bytes(),
                entry.rx_bytes(),
                true,
                &observed_mc,
                &binding.meaning_closure_blake3,
                dev_key_ok,
            )
            .map_err(|e| {
                NpkgV3Error::new(
                    match e {
                        OuroborosBindingError::NonNpkgV3Container => {
                            NpkgV3ErrorKind::StructuralInvalid
                        }
                        OuroborosBindingError::CodeDefNotReferenced => {
                            NpkgV3ErrorKind::CodeNotReferenced
                        }
                        OuroborosBindingError::MeaningClosureMismatch => {
                            NpkgV3ErrorKind::MeaningClosureMismatch
                        }
                        OuroborosBindingError::DevKeyNotRejected => {
                            NpkgV3ErrorKind::DevKeyForbidden
                        }
                        _ => NpkgV3ErrorKind::CodeBindingMismatch,
                    },
                    format!("ouroboros: {e:?}"),
                )
            })?,
        );
    }
    req_v3!(
        verus_genesis_witnesses.len() == view.structure().symbols().len()
            && !verus_genesis_witnesses.is_empty(),
        NpkgV3ErrorKind::CodeBindingMismatch,
        "incomplete Genesis witnesses"
    );
    Ok(NpkgV3CodeBound {
        view,
        verus_genesis_witnesses,
    })
}
fn check_admitted_postconditions(
    cb: &NpkgV3CodeBound<'_>,
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<(), NpkgV3Error> {
    let (custody, is_dev_key) = auth_custody_and_dev_key(auth);
    verify_npkg_v3_custody_and_binding_counts(
        cb.view().structure().version(),
        custody,
        is_dev_key,
        cb.view().structure().symbols().len(),
        policy.expected_statements.len(),
        policy.symbol_bindings.len(),
    )
    .map_err(map_custody_binding_err)?;
    req_v3!(
        cb.view().authenticated()
            && cb.view().admitted()
            && cb.verus_genesis_witness_count() == cb.view().structure().symbols().len()
            && cb.verus_genesis_witness_count() >= 1,
        NpkgV3ErrorKind::Unauthenticated,
        "unauthenticated replay"
    );
    Ok(())
}
pub fn verify_npkg_v3_and_admit<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3Admitted<'a>, NpkgV3Error> {
    req_v3!(
        !npkg_v3_auth_is_unauthenticated(auth),
        NpkgV3ErrorKind::Unauthenticated,
        "unauthenticated v3 admission"
    );
    req_v3!(
        !policy
            .expected_statements
            .values()
            .any(statement_is_integrity_only_nonempty),
        NpkgV3ErrorKind::IntegrityOnlyNotIsaRefinement,
        "integrity-only `*CodeNonEmpty` requires verify_npkg_v3_and_admit_integrity_only"
    );
    let code_bound = verify_npkg_v3_and_replay_code_bound(npkg_bytes, auth, policy)?;
    check_admitted_postconditions(&code_bound, auth, policy)?;
    Ok(NpkgV3Admitted { code_bound })
}
pub fn verify_npkg_v3_and_admit_integrity_only<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3IntegrityAdmitted<'a>, NpkgV3Error> {
    req_v3!(
        !npkg_v3_auth_is_unauthenticated(auth),
        NpkgV3ErrorKind::Unauthenticated,
        "unauthenticated v3 admission"
    );
    let code_bound = verify_npkg_v3_and_replay_code_bound(npkg_bytes, auth, policy)?;
    check_admitted_postconditions(&code_bound, auth, policy)?;
    Ok(NpkgV3IntegrityAdmitted { code_bound })
}
fn seal_slot_with_verified_permit(
    staged: WxPageSlot,
    permit: &SealPermit,
    staged_code: &[u8],
    allowed: SealPermitProvenance,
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
    seal_slot_with_verified_permit(staged, permit, staged_code, SealPermitProvenance::Admitted)
}
pub fn wx_seal_rx_with_code_bound_permit(
    staged: WxPageSlot,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<WxPageSlot, WxHotswapError> {
    seal_slot_with_verified_permit(
        staged,
        permit,
        staged_code,
        SealPermitProvenance::CodeBoundOnly,
    )
}
pub fn wx_seal_rx_with_integrity_permit(
    staged: WxPageSlot,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<WxPageSlot, WxHotswapError> {
    seal_slot_with_verified_permit(
        staged,
        permit,
        staged_code,
        SealPermitProvenance::IntegrityBindingOnly,
    )
}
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
    let (h_isa, s_isa) = NpkgExecArch::native().map_or((0u16, 1u16), |a| {
        let id = a.elf_machine();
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
    .map_err(|e| {
        ExecMemoryError::new(
            E_NPKG_V3_UNAUTHENTICATED,
            format!("SealPermit mismatch ({e:?})"),
        )
    })?;
    ensure!(
        w.exec_len() == permit.exec_len(),
        ExecMemoryError::new(E_NPKG_V3_UNAUTHENTICATED, "SealPermit mismatch")
    );
    let region = mem.alloc_rw_pages(w.exec_len())?;
    mem.write_code(region, 0, staged_code)?;
    let sealed = mem.seal_rx_and_flush(region)?;
    ensure!(
        sealed.byte_len() == w.exec_len()
            && verify_sealed_rx_digest_parity(&w.digest(), &sealed.code_blake3()).is_ok(),
        ExecMemoryError::new(E_NPKG_V3_UNAUTHENTICATED, "sealed RX diverged")
    );
    Ok(sealed)
}
pub fn verify_npkg_v3_structural_only_unadmitted<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    base_checkpoint: &BaseEnvCheckpoint,
    limits: KernelCheckLimits,
) -> Result<NpkgV3SpecVerifiedView<'a>, NpkgV3Error> {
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
