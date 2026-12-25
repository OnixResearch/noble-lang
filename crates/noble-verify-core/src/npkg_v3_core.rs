#![forbid(unsafe_code)]
use crate::{
    binary_delta_export::{decode_binary_delta_export_with_limit, MAX_DELTA_WIRE_BYTES},
    lean_kernel_nostd::*,
    npkg_core::*,
    option_b_dag::OptionBNoStdExprAst,
    ports::*,
    pqc_lms::{ct_root_eq as ceq, *},
    recipe::*,
};
use alloc::{
    borrow::{Cow, ToOwned},
    collections::{BTreeMap, BTreeSet as BSet},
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
pub const NPKG_V3_TARGET_ROOT_MAX: usize = 64;
pub_strs!(
    NPKG_V3_EXT_HEADER_DIGEST_DOMAIN = "noble-npkg-v3-ext-hdr/v1",
    NPKG_LMS_SIGNING_DOMAIN_V3 = "noble-lms-npkg/v3",
    DEV_CI_LMS_PUBKEY_BLAKE3_HEX =
        "68b037bd70adb2f75b65676800f5b6b3623852fc8398415276368cce70f54ad8",
);
pub const DEV_CI_LMS_PUBKEY_BLAKE3: [u8; 32] = [
    0x68, 0xb0, 0x37, 0xbd, 0x70, 0xad, 0xb2, 0xf7, 0x5b, 0x65, 0x67, 0x68, 0x00, 0xf5, 0xb6, 0xb3,
    0x62, 0x38, 0x52, 0xfc, 0x83, 0x98, 0x41, 0x52, 0x76, 0x36, 0x8c, 0xce, 0x70, 0xf5, 0x4a, 0xd8,
];
macro_rules! v3_errors {
    ($($a:ident : $v:ident => $c:ident),* $(,)?) => {
        pub_err_codes!($($c),*);
        define_kind_enum!(NpkgV3ErrorKind { $($v => $c),* });
        $(const $a: K = K::$v;)*
    };
}
v3_errors!(
    K_LEG: LegacyUnreplayedRetired => E_NPKG_LEGACY_UNREPLAYED_RETIRED,
    K_NLD: MissingEmbeddedNld1 => E_NPKG_V3_MISSING_EMBEDDED_NLD1,
    K_UVF: UnverifiedForbidden => E_NPKG_V3_UNVERIFIED_FORBIDDEN,
    K_TMP: ProofTampered => E_NPKG_V3_PROOF_TAMPERED,
    K_ART: ArtifactBindingMismatch => E_NPKG_V3_ARTIFACT_BINDING_MISMATCH,
    K_SPC: SpecIdMismatch => E_NPKG_V3_SPEC_ID_MISMATCH,
    K_RPL: ReplayFailed => E_NPKG_V3_REPLAY_FAILED,
    K_UBS: UnboundStatement => E_NPKG_V3_UNBOUND_STATEMENT,
    K_BND: BindingRequired => E_NPKG_V3_BINDING_REQUIRED,
    K_CBM: CodeBindingMismatch => E_NPKG_V3_CODE_BINDING_MISMATCH,
    K_CNR: CodeNotReferenced => E_NPKG_V3_CODE_NOT_REFERENCED,
    K_MCM: MeaningClosureMismatch => E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
    K_UNA: Unauthenticated => E_NPKG_V3_UNAUTHENTICATED,
    K_LMS: LmsSignatureInvalid => E_NPKG_V3_LMS_SIGNATURE_INVALID,
    K_DEV: DevKeyForbidden => E_RELEASE_DEV_KEY_FORBIDDEN,
    K_URD: UnreplayedForbiddenByDefault => E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT,
    K_STR: StructuralInvalid => E_NPKG_V3_STRUCTURAL_INVALID,
    K_ARC: ExecArchAbsent => E_NPKG_V3_EXEC_ARCH_ABSENT,
    K_INT: IntegrityOnlyNotIsaRefinement => E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT,
);
define_kind_error!(NpkgV3Error, NpkgV3ErrorKind);
type Err = NpkgV3Error;
type R<T> = Result<T, Err>;
type O<T> = Option<T>;
type V<T> = Vec<T>;
type B3 = [u8; 32];
type View<'a> = NpkgV3SpecVerifiedView<'a>;
type SView<'a> = NpkgV3StructuralView<'a>;
type SymMap<X> = BTreeMap<(String, String), X>;
type Sym = NpkgFlatSymbolEntry;
type Fat<'a> = NpkgFatSliceRecord<'a>;
type Auth<'a> = NpkgV3Auth<'a>;
type Verd = NpkgAuthVerdict;
type Arch = NpkgExecArch;
type Ast = OptionBNoStdExprAst;
type Pe<'a> = NpkgV3ProofEntry<'a>;
type Rep = NpkgV3ReplayedSymbolReceipt;
type Gw = GenesisCodeBoundWitness;
type Pol<'a> = NpkgV3AdmissionPolicy<'a>;
type RPol<'a> = NpkgV3ReplayPolicy<'a>;
type Cb<'a> = NpkgV3CodeBound<'a>;
type Adm<'a> = NpkgV3Admitted<'a>;
type IAdm<'a> = NpkgV3IntegrityAdmitted<'a>;
type Sp = SealPermit;
type Psc = ProofSemanticsClass;
type Ram = ReleaseAdmissionMode;
type LmsIn = NpkgLmsSigningInputsV3;
type Bc = BaseEnvCheckpoint;
type Kl = KernelCheckLimits;
type Bdr = BinaryDeltaKernelReport;
type Lpk = LmsPublicKey;
type Lsg = LmsSignature;
type Hpk = HssPublicKey;
type Hsg = HssSignature;
use CoreNpkgCustodyProfile as Cc;
use NpkgCoreIsaProfile as Isa;
use NpkgElfKind as Ek;
use NpkgFatLayoutMode as Lay;
use NpkgV3ErrorKind as K;
use ReleaseKeyCustodyProfile as Rk;
use SealPermitProvenance as Prov;
fn v3e(k: K, m: impl Into<String>) -> Err {
    Err::new(k, m)
}
fn serr(m: impl Into<String>) -> Err {
    v3e(K_STR, m)
}
macro_rules! rq {
    ($c:expr, $k:expr, $m:expr) => {
        ensure!($c, v3e($k, $m))
    };
}
macro_rules! rk {
    ($c:expr, $k:expr) => {
        ensure!($c, Err::new($k, ""))
    };
}
macro_rules! rs {
    ($c:expr) => {
        rk!($c, K_STR)
    };
}
fn ve<T>(o: O<T>, k: K) -> R<T> {
    o.ok_or_else(|| Err::new(k, ""))
}
fn sr<T, E>(r: Result<T, E>) -> R<T> {
    r.map_err(|_| Err::new(K_STR, ""))
}
fn so<T>(o: O<T>) -> R<T> {
    ve(o, K_STR)
}
macro_rules! sealed_lt {
    (pub struct $ty:ident<$lt:lifetime> { $($k:ident $f:ident : $t:ty $(=> $r:ty)?),* $(,)? }) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct $ty<$lt> { $($f: $t,)* }
        impl<$lt> $ty<$lt> { $(sealed_lt!(@g $k $f : $t $(=> $r)?);)* }
    };
    (@g copy $f:ident : $t:ty) => { pub const fn $f(&self) -> $t { self.$f } };
    (@g cref $f:ident : $t:ty) => { pub const fn $f(&self) -> &$t { &self.$f } };
    (@g ref $f:ident : $t:ty => $r:ty) => { pub fn $f(&self) -> &$r { &self.$f } };
    (@g raw $f:ident : $t:ty) => {};
}
fn ra<const N: usize>(b: &[u8], o: usize) -> R<[u8; N]> {
    read_arr_with(b, o, || serr(""))
}
fn to_u(v: u64) -> R<usize> {
    sr(usize::try_from(v))
}
fn add64(a: u64, b: u64) -> R<u64> {
    so(a.checked_add(b))
}
fn h32(b: &[u8], o: usize) -> R<u32> {
    so(read_u32_le(b, o))
}
fn h64(b: &[u8], o: usize) -> R<u64> {
    so(read_u64_le(b, o))
}
macro_rules! copy_enums {
    ($(pub enum $ty:ident { $($v:ident),+ $(,)? })+) => {
        $(#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum $ty { $($v),+ })+
    };
}
copy_enums! {
    pub enum ProofSemanticsClass { IsaRefinement, IntegrityByteBindingOnly }
    pub enum ReleaseKeyCustodyProfile { ProductionRelease, DevTestOnly }
    pub enum ReleaseAdmissionMode { RequireSpecVerifiedReplay, AllowUnreplayedAuthOnly }
    pub enum SealPermitProvenance { Admitted, CodeBoundOnly, IntegrityBindingOnly }
}
pub use crate::pqc_lms::{is_dev_ci_hss_pubkey_bytes, is_dev_ci_lms_pubkey_bytes};
pub fn is_dev_ci_lms_pubkey(pk: &Lpk) -> bool {
    is_dev_ci_lms_pubkey_bytes(&pk.to_bytes())
}
pub fn is_dev_ci_hss_pubkey(pk: &Hpk) -> bool {
    is_dev_ci_hss_pubkey_bytes(&pk.to_bytes())
}
pub fn enforce_release_lms_key_custody(pk: &Lpk, p: Rk) -> R<()> {
    rk!(
        !(matches!(p, Rk::ProductionRelease) && is_dev_ci_lms_pubkey(pk)),
        K_DEV
    );
    Ok(())
}
pub fn enforce_release_hss_key_custody(pk: &Hpk, p: Rk) -> R<()> {
    enforce_release_lms_key_custody(pk.top_pk(), p)
}
pub fn enforce_single_executable_container_magic(b: &[u8]) -> R<()> {
    validate_single_executable_container_magic(b)
        .map_err(|_| serr("E_SECONDARY_CONTAINER_FORBIDDEN"))
}
pub fn reject_legacy_v1_v2_container(b: &[u8]) -> R<()> {
    if b.len() >= 12 {
        let (m, v) = (&b[0..8], read_u32_le(b, 8).unwrap_or(0));
        rq!(
            !((m == NPKG_MAGIC && v == NPKG_VERSION)
                || (m == NPKG_MAGIC_V2 && v == NPKG_VERSION_V2)),
            K_LEG,
            format!("legacy v{v}")
        );
    }
    Ok(())
}
pub fn enforce_default_spec_verified_mode(m: Ram) -> R<()> {
    rk!(matches!(m, Ram::AllowUnreplayedAuthOnly), K_URD);
    Ok(())
}
pub fn compute_v3_ext_header_blake3(ext: &[u8; 64]) -> B3 {
    blake3_slices(&[NPKG_V3_EXT_HEADER_DIGEST_DOMAIN.as_bytes(), &[0], ext])
}
def_lms_inputs!(NpkgLmsSigningInputsV3 {
    approval_blake3: B3,
    proof_table_blake3: B3,
    layout: Lay,
    elf_kind: Ek,
    version: u32,
    verification_depth: u32,
});
pub fn canonical_npkg_lms_signing_message_v3(i: &LmsIn) -> V<u8> {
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
        expected_spec_id: O<B3>,
        expected_exec_text_blake3: O<B3>,
        expected_artifact_blake3: O<B3>,
    },
    PinnedLmsSignatureV3 {
        pubkey: &'a Lpk,
        signature: &'a Lsg,
        custody: Rk,
    },
    PinnedEmbeddedLmsSignatureV3 {
        pubkey: &'a Lpk,
        signature: &'a Lsg,
        custody: Rk,
    },
    PinnedHssSignatureV3 {
        pubkey: &'a Hpk,
        signature: &'a Hsg,
        custody: Rk,
    },
}
sealed_lt! {
    pub struct NpkgV3ProofEntry<'a> {
        copy symbol_index: usize,
        ref symbol_name: String => str,
        copy isa_profile: Isa,
        cref spec_id: B3,
        cref contract_id: B3,
        cref abi_id: B3,
        cref artifact_blake3: B3,
        cref nld1_blake3: B3,
        copy stack_bound_bytes: u32,
        copy verification_depth: u32,
        ref target_root: String => str,
        copy nld1_slice: &'a [u8],
        copy rx_bytes: &'a [u8],
    }
}
impl Pe<'_> {
    fn key(&self) -> (String, String) {
        (
            self.isa_profile.as_str().to_owned(),
            self.symbol_name.clone(),
        )
    }
}
sealed_lt! {
    pub struct NpkgV3StructuralView<'a> {
        copy layout: Lay,
        copy elf_kind: Ek,
        copy verification_depth: u32,
        copy proof_table_off: u64,
        copy proof_table_len: u64,
        cref proof_table_blake3: B3,
        raw h: RawNpkgBaseHeader,
        raw s: CommonNpkgSlices<'a>,
        ref symbols: V<Sym> => [Sym],
        ref fat_slices: V<Fat<'a>> => [Fat<'a>],
        ref proof_entries: V<Pe<'a>> => [Pe<'a>],
    }
}
delegate_npkg_common!(NpkgV3StructuralView<'a>);
delegate_getters!(NpkgV3StructuralView<'a> => s { copy proof_table_slice => extra: &'a [u8] });
impl<'a> SView<'a> {
    pub const fn is_fat_multi_isa(&self) -> bool {
        matches!(self.layout, Lay::FatMultiIsa)
    }
    pub fn canonical_lms_signing_message_v3(&self) -> V<u8> {
        canonical_npkg_lms_signing_message_v3(&self.lms_signing_inputs_v3())
    }
    pub fn canonical_embedded_lms_signing_message_v3(&self) -> V<u8> {
        let mut i = self.lms_signing_inputs_v3();
        i.approval_blake3 = blake3_bytes(b"");
        canonical_npkg_lms_signing_message_v3(&i)
    }
    pub fn native_exec_image(&self) -> R<Cow<'a, [u8]>> {
        self.exec_image_for_arch(ve(Arch::native(), K_ARC)?)
    }
    pub fn lms_signing_inputs_v3(&self) -> LmsIn {
        lms_inputs_from_hdr!(NpkgLmsSigningInputsV3, self.h, {
            approval_blake3: self.h.approval_blake3,
            proof_table_blake3: self.proof_table_blake3,
            layout: self.layout,
            elf_kind: self.elf_kind,
            version: self.h.version,
            verification_depth: self.verification_depth,
        })
    }
    pub fn exec_image_for_arch(&self, arch: Arch) -> R<Cow<'a, [u8]>> {
        let fl: V<bool> = self
            .symbols
            .iter()
            .map(|s| Ok(Arch::of_profile(so(Isa::parse_relaxed(s.isa()))?) == Some(arch)))
            .collect::<R<_>>()?;
        rq!(
            fl.iter().any(|&m| m),
            K_ARC,
            format!("no `{}` sym", arch.as_str())
        );
        if fl.iter().all(|&m| m) {
            return Ok(Cow::Borrowed(self.s.exec_text));
        }
        let mut img = vec![arch.trap_fill_byte(); self.s.exec_text.len()];
        for (sym, &m) in self.symbols.iter().zip(&fl) {
            if m {
                let r = sym_rx_range(sym, self.s.exec_text.len())?;
                img[r.clone()].copy_from_slice(&self.s.exec_text[r]);
            }
        }
        Ok(Cow::Owned(img))
    }
}
str_enum!(pub enum NpkgExecArch { X86_64 => "x86_64", Aarch64 => "aarch64", Riscv64 => "riscv64" });
impl Arch {
    pub const fn native() -> O<Self> {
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
    pub const fn of_profile(p: Isa) -> O<Self> {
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
            Self::Aarch64 => (TargetIsa::Aarch64, EM_AARCH64, 0),
            Self::Riscv64 => (TargetIsa::Riscv64, EM_RISCV, 0),
        }
    }
    pub const fn trap_fill_byte(self) -> u8 {
        self.meta().2
    }
}
fn sym_rx_range(sym: &Sym, max_len: usize) -> R<Range<usize>> {
    let (s, l) = (
        to_u(u64::from(sym.exec_offset()))?,
        to_u(u64::from(sym.size_bytes()))?,
    );
    Ok(s..sr(verify_npkg_v3_symbol_in_exec_bounds(s, l, max_len))?)
}
#[derive(Clone)]
pub struct NpkgV3ReplayPolicy<'a> {
    pub base_checkpoint: &'a Bc,
    pub expected_symbol_spec_ids: O<&'a SymMap<B3>>,
    pub expected_statements: O<&'a SymMap<Ast>>,
    pub symbol_bindings: O<&'a SymMap<DeltaCodeBinding>>,
    pub limits: Kl,
}
#[doc = "```compile_fail,E0063\nuse noble_verify_core::{npkg_v3_core::NpkgV3AdmissionPolicy, BaseEnvCheckpoint, KernelCheckLimits, OptionBNoStdExprAst}; fn f(c: &BaseEnvCheckpoint, s: &std::collections::BTreeMap<(String, String), OptionBNoStdExprAst>) { let _ = NpkgV3AdmissionPolicy { base_checkpoint: c, expected_symbol_spec_ids: None, expected_statements: s, limits: KernelCheckLimits::default_nostd() }; }\n```"]
#[doc = "```compile_fail,E0308\nuse noble_verify_core::{npkg_v3_core::NpkgV3AdmissionPolicy, BaseEnvCheckpoint, KernelCheckLimits, OptionBNoStdExprAst}; fn f(c: &BaseEnvCheckpoint, s: &std::collections::BTreeMap<(String, String), OptionBNoStdExprAst>) { let _ = NpkgV3AdmissionPolicy { base_checkpoint: c, expected_symbol_spec_ids: None, expected_statements: s, symbol_bindings: None, limits: KernelCheckLimits::default_nostd() }; }\n```"]
#[derive(Clone, Copy)]
pub struct NpkgV3AdmissionPolicy<'a> {
    pub base_checkpoint: &'a Bc,
    pub expected_symbol_spec_ids: O<&'a SymMap<B3>>,
    pub expected_statements: &'a BTreeMap<(String, String), Ast>,
    pub symbol_bindings: &'a BTreeMap<(String, String), DeltaCodeBinding>,
    pub limits: Kl,
}
impl<'a> Pol<'a> {
    pub const fn replay_policy(&self) -> RPol<'a> {
        let Self {
            base_checkpoint,
            expected_symbol_spec_ids,
            expected_statements,
            symbol_bindings,
            limits,
        } = *self;
        RPol {
            base_checkpoint,
            expected_symbol_spec_ids,
            expected_statements: Some(expected_statements),
            symbol_bindings: Some(symbol_bindings),
            limits,
        }
    }
}
sealed_record! {
    pub struct NpkgV3ReplayedSymbolReceipt {
        ref symbol_name: String => str,
        copy isa_profile: Isa,
        ref target_root: String => str,
        cref spec_id: B3,
        cref artifact_blake3: B3,
        cref nld1_blake3: B3,
        cref kernel_report: Bdr,
    }
}
sealed_lt! {
    pub struct NpkgV3SpecVerifiedView<'a> {
        cref structure: SView<'a>,
        cref auth_verdict: Verd,
        ref replayed_symbols: V<Rep> => [Rep],
        copy statement_bound: bool,
        copy code_bound: bool,
    }
}
impl<'a> View<'a> {
    pub const fn authenticated(&self) -> bool {
        !matches!(self.auth_verdict, Verd::Unauthenticated)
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
fn map_v3e(e: NpkgV3CoreError) -> Err {
    use NpkgV3CoreError as E;
    v3e(
        match e {
            E::UnverifiedDepthForbidden => K_UVF,
            E::MissingProofTableFlag
            | E::MissingEmbeddedNld1
            | E::ProofCountMismatch
            | E::EmptyNld1Blob => K_NLD,
            E::ProofPaddingTamper => K_TMP,
            _ => K_STR,
        },
        format!("v3:{e:?}"),
    )
}
pub fn verify_npkg_v3_structural_bytes<'a>(b: &'a [u8]) -> R<SView<'a>> {
    reject_legacy_v1_v2_container(b)?;
    let flen = sr(u64::try_from(b.len()))?;
    rs!(b.len() >= NPKG_V3_HEADER_SIZE_USIZE && flen <= NPKG_MAX_FILE_BYTES);
    let h = parse_npkg_base_header(b, || serr(""))?;
    let (ext64, pto, ptl, ptc, pte, vd, res, ptb) = (
        ra::<64>(b, NPKG_HEADER_SIZE)?,
        h64(b, 512)?,
        h64(b, 520)?,
        h32(b, 528)?,
        h32(b, 532)?,
        h32(b, 536)?,
        h32(b, 540)?,
        ra::<32>(b, 544)?,
    );
    rs!(h.magic == NPKG_MAGIC_V3
        && h.version == NPKG_VERSION_V3
        && (h.flags & !NPKG_V3_KNOWN_FLAGS_MASK) == 0
        && h.reserved_zero == 0
        && res == 0
        && h.total_file_len == flen);
    rk!(
        ceq(&compute_v3_ext_header_blake3(&ext64), &h.slot_448)
            && ceq(
                &blake3_bytes(&b[0..NPKG_HEADER_HASH_COVERED]),
                &h.header_blake3
            ),
        K_TMP
    );
    let ek = decode_elf_kind_from_flags(h.flags, || serr(""))?;
    sr(h.check_section_flags_and_sizes(true))?;
    validate_npkg_v3_section_layout(
        h.version,
        h.flags,
        vd,
        flen,
        h.symtab_count,
        h.payload_off,
        h.payload_len,
        h.exec_text_off,
        h.exec_text_len,
        pto,
        ptl,
        ptc,
        pte,
    )
    .map_err(map_v3e)?;
    let s = verify_common_npkg_sections(
        b,
        &h,
        NPKG_V3_HEADER_SIZE_USIZE,
        Some((pto, ptl, ptb, "pt")),
        |c, m| v3e(if c < 2 { K_STR } else { K_TMP }, m),
    )?;
    let lay = Lay::from_is_fat_flag(h.flags);
    let (syms, ps) =
        decode_npkg_symtab(s.symtab, &h, NPKG_V3_HEADER_SIZE, lay, true, |_, m| serr(m))?;
    let (sb, isas): (V<_>, V<_>) = syms
        .iter()
        .zip(&ps)
        .map(|(x, &p)| (x.stack_bound_bytes(), p.wire_id()))
        .unzip();
    verify_v3_exec_text(s.exec_text, &syms, &ps)?;
    let fat_slices = match lay {
        Lay::SingleIsa => {
            rk!(
                verify_or_borrow_isa_code(s.payload, ek, ps[0])?.as_ref() == s.exec_text,
                K_ART
            );
            vec![]
        }
        Lay::FatMultiIsa => decode_v3_nfat(s.payload, ek, s.exec_text, &syms, &ps)?,
    };
    let (n, ph) = (
        syms.len(),
        parse_npkg_v3_proof_table_header(s.extra, h.symtab_count).map_err(map_v3e)?,
    );
    let (mut gs, mut raw, mut pes) = (
        V::with_capacity(n),
        V::with_capacity(n),
        V::with_capacity(n),
    );
    let (phb, peb) = (
        NPKG_PROOF_TABLE_HEADER_BYTES as usize,
        NPKG_PROOF_ENTRY_BYTES as usize,
    );
    for i in 0..n {
        let e = &s.extra[phb + i * peb..][..peb];
        rs!(h32(e, 188)? == 0);
        gs.push(NpkgV3ProofEntryGeom {
            nld1_off: h64(e, 160)?,
            nld1_len: h64(e, 168)?,
            stack_bound_bytes: h32(e, 176)?,
            isa_wire_id: h32(e, 180)?,
            verification_depth: h32(e, 184)?,
        });
        let hs = [ra(e, 0)?, ra(e, 32)?, ra(e, 64)?, ra(e, 96)?, ra(e, 128)?];
        raw.push((hs, decode_nul_padded_with(&e[192..256], "rt", serr)?));
    }
    validate_npkg_v3_proof_bijection(ptl, ph.dir_end, &gs, &sb, &isas).map_err(map_v3e)?;
    validate_npkg_v3_proof_table_zero_gaps(s.extra, ph.dir_end, &gs).map_err(map_v3e)?;
    for (i, ((g, ([es, ec, ea, eart, enld], tr)), (sym, &prof))) in gs
        .into_iter()
        .zip(raw)
        .zip(syms.iter().zip(&ps))
        .enumerate()
    {
        let rx = &s.exec_text[sym_rx_range(sym, s.exec_text.len())?];
        rk!(
            ceq(&ec, &h.contract_id) && ceq(&ea, &h.abi_id) && ceq(&blake3_bytes(rx), &eart),
            K_ART
        );
        let ns = checked_slice_with(s.extra, g.nld1_off, g.nld1_len, "nld1", serr)?;
        rk!(ceq(&blake3_bytes(ns), &enld), K_TMP);
        decode_binary_delta_export_with_limit(ns, MAX_DELTA_WIRE_BYTES)
            .map_err(|_| Err::new(K_TMP, ""))?;
        pes.push(Pe {
            symbol_index: i,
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
    Ok(SView {
        layout: lay,
        elf_kind: ek,
        verification_depth: vd,
        proof_table_off: pto,
        proof_table_len: ptl,
        proof_table_blake3: ptb,
        h,
        s,
        symbols: syms,
        fat_slices,
        proof_entries: pes,
    })
}
fn verify_v3_gap(gap: &[u8], off: usize, isa: Isa) -> R<()> {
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
            off % 4 == 0
                && gap.len() % 4 == 0
                && gap.chunks_exact(4).all(|c| c == [0; 4] || c == nop)
        }
    };
    rk!(ok, K_TMP);
    Ok(())
}
fn verify_v3_exec_text(et: &[u8], syms: &[Sym], ps: &[Isa]) -> R<()> {
    rs!(!syms.is_empty() && syms.len() == ps.len());
    let mut ivs: V<_> = syms
        .iter()
        .zip(ps)
        .map(|(s, &p)| {
            let r = sym_rx_range(s, et.len())?;
            Ok((r.start, r.end, p))
        })
        .collect::<R<_>>()?;
    ivs.sort_by_key(|&(s, e, _)| (s, e));
    let (mut cur, mut prev) = (0usize, None);
    for &(st, en, p) in &ivs {
        rs!(st >= cur);
        verify_v3_gap(
            &et[cur..st],
            cur,
            if prev.is_some_and(|x| x != p) {
                Isa::Wasm32
            } else {
                p
            },
        )?;
        (cur, prev) = (en, Some(p));
    }
    if let Some(last) = prev {
        verify_v3_gap(&et[cur..], cur, last)?;
    }
    Ok(())
}
fn verify_v3_elf64(eb: &[u8], ek: Ek, isa: Isa) -> R<V<u8>> {
    let (ti, cs) = (so(Arch::of_profile(isa))?.meta().0, |o, l| {
        checked_slice_with(eb, o, l, "elf", serr)
    });
    let hdr = sr(parse_elf64_header_for_isa(eb, ti))?;
    rs!(hdr.e_type == if ek == Ek::Exec { ET_EXEC } else { ET_DYN } && hdr.e_phnum != 0);
    sr(validate_isa_entry_point(ti, hdr.e_entry))?;
    if ek == Ek::Exec {
        sr(validate_static_pvh_phdr_and_shdr(eb, &hdr))?;
    }
    let (phoff, mut ls, mut dynp, mut eok) = (to_u(hdr.e_phoff)?, vec![], None, false);
    for i in 0..usize::from(hdr.e_phnum) {
        let base = so(i
            .checked_mul(usize::from(ELF64_PHENTSIZE))
            .and_then(|o| phoff.checked_add(o)))?;
        let (pt, pf) = (h32(eb, base)?, h32(eb, base + 4)?);
        rs!(pt != PT_INTERP && pt != PT_TLS && !(pt == PT_GNU_STACK && (pf & PF_X) != 0));
        if pt != PT_DYNAMIC && pt != PT_LOAD {
            continue;
        }
        let mut q = [0u64; 5];
        for (j, slot) in q.iter_mut().enumerate() {
            *slot = h64(eb, base + 8 + j * 8)?;
        }
        let [po, pv, pp, pfz, pmz] = q;
        if pt == PT_DYNAMIC {
            rs!(ek != Ek::Exec && dynp.is_none() && pfz == pmz && pfz != 0 && (pfz % 16) == 0);
            dynp = Some((po, pv, pfz));
        } else {
            rs!((pf & (PF_W | PF_X)) != (PF_W | PF_X));
            eok |= hdr.e_entry != 0
                && (pf & PF_X) != 0
                && add64(pv, pfz)? > hdr.e_entry
                && hdr.e_entry >= pv;
            ls.push(PtLoadEntry {
                p_flags: pf,
                p_offset: po,
                p_vaddr: pv,
                p_paddr: pp,
                p_filesz: pfz,
                p_memsz: pmz,
            });
        }
    }
    rs!(!ls.is_empty());
    ls.sort_by_key(|s| s.p_vaddr);
    sr(validate_pt_load_geometry(&ls, sr(u64::try_from(eb.len()))?))?;
    match ek {
        Ek::Exec => sr(validate_pvh_physical_placement(&ls))?,
        Ek::Dyn => sr(validate_dynamic_carrier_header_and_pt_loads(&hdr, &ls))?,
    }
    rs!(hdr.e_entry == 0 || eok);
    if let Some((doff, dv, dsz)) = dynp {
        let ds = cs(doff, dsz)?;
        let seg = &ls[sr(find_containing_pt_load(&ls, dv, dsz, 0, PF_X))?];
        let rel = dv - seg.p_vaddr;
        rs!(add64(rel, dsz)? <= seg.p_filesz && cs(add64(seg.p_offset, rel)?, dsz)? == ds);
        let mut nul = false;
        for ch in ds.chunks_exact(16) {
            let (dt, v) = (h64(ch, 0)? as i64, h64(ch, 8)?);
            if dt == 0 {
                nul = true;
                break;
            }
            rs!(matches!(dt, 4 | 5 | 6 | 10 | 14 | 0x6fff_fef5) || (dt == 11 && v == 24));
        }
        rs!(nul);
    }
    let exec: V<_> = ls.iter().filter(|s| (s.p_flags & PF_X) != 0).collect();
    rs!(exec.len() == 1 && exec[0].p_filesz == exec[0].p_memsz && exec[0].p_filesz != 0);
    Ok(cs(exec[0].p_offset, exec[0].p_filesz)?.to_vec())
}
fn decode_v3_nfat<'a>(pay: &'a [u8], ek: Ek, et: &[u8], syms: &[Sym], ps: &[Isa]) -> R<V<Fat<'a>>> {
    let hdr = sr(parse_nfat_header(pay))?;
    let (rs, mut cov) = (
        decode_nfat_entries_with_hdr(
            pay,
            hdr.slice_count,
            hdr.dir_end,
            |e, c| serr(format!("NFAT {c}:{e:?}")),
            |c, m| v3e(if c == 2 { K_TMP } else { K_STR }, m),
        )?,
        BSet::new(),
    );
    for rec in &rs {
        let isa = rec.isa_profile();
        let (lo, hi) = ve(
            syms.iter().zip(ps).filter(|(_, &p)| p == isa).fold(
                None::<(usize, usize)>,
                |acc, (s, _)| {
                    let lo = s.exec_offset() as usize;
                    let hi = lo.saturating_add(s.size_bytes() as usize);
                    Some(acc.map_or((lo, hi), |(a, b)| (a.min(lo), b.max(hi))))
                },
            ),
            K_ART,
        )?;
        let bnd = verify_or_borrow_isa_code(rec.payload_slice(), ek, isa)?;
        let end = ve(lo.checked_add(bnd.len()), K_ART)?;
        let cross = syms.iter().zip(ps).any(|(s, &p)| {
            let o = s.exec_offset() as usize;
            p != isa && o < end && o.saturating_add(s.size_bytes() as usize) > lo
        });
        rk!(
            end >= hi && end <= et.len() && bnd.as_ref() == &et[lo..end] && !cross,
            K_ART
        );
        cov.insert(isa);
    }
    rk!(ps.iter().all(|p| cov.contains(p)), K_ART);
    Ok(rs)
}
fn verify_or_borrow_isa_code<'a>(b: &'a [u8], ek: Ek, isa: Isa) -> R<Cow<'a, [u8]>> {
    if b.starts_with(&ELF_MAGIC) {
        Ok(Cow::Owned(verify_v3_elf64(b, ek, isa)?))
    } else {
        Ok(Cow::Borrowed(b))
    }
}
pub fn verify_npkg_v3_auth(st: &SView<'_>, auth: &Auth<'_>) -> R<Verd> {
    let lms = |pk, sig, c, msg: &[u8]| -> R<Verd> {
        enforce_release_lms_key_custody(pk, c)?;
        verify_lms_signature(pk, sig, msg)
            .map(Verd::LmsVerified)
            .map_err(|e| v3e(K_LMS, format!("LMS:{e}")))
    };
    match *auth {
        Auth::ProofReplayWithOptionalPins {
            expected_spec_id: sp,
            expected_exec_text_blake3: ex,
            expected_artifact_blake3: ar,
        } => {
            for (a, e, k) in [
                (st.spec_id(), sp, K_SPC),
                (st.exec_text_blake3(), ex, K_ART),
                (st.artifact_blake3(), ar, K_ART),
            ] {
                rk!(e.is_none_or(|x| ceq(a, &x)), k);
            }
            Ok(if ex.is_some() && ar.is_some() {
                Verd::KeylessBlake3Pin
            } else {
                Verd::Unauthenticated
            })
        }
        Auth::PinnedLmsSignatureV3 {
            pubkey: pk,
            signature: sig,
            custody: c,
        } => lms(pk, sig, c, &st.canonical_lms_signing_message_v3()),
        Auth::PinnedEmbeddedLmsSignatureV3 {
            pubkey: pk,
            signature: sig,
            custody: c,
        } => {
            rk!(!st.approval_slice().is_empty(), K_LMS);
            lms(pk, sig, c, &st.canonical_embedded_lms_signing_message_v3())
        }
        Auth::PinnedHssSignatureV3 {
            pubkey: pk,
            signature: sig,
            custody: c,
        } => {
            enforce_release_hss_key_custody(pk, c)?;
            verify_hss_signature(pk, &st.canonical_lms_signing_message_v3(), sig)
                .map(Verd::HssVerified)
                .map_err(|e| v3e(K_LMS, format!("HSS:{e}")))
        }
    }
}
pub fn verify_npkg_v3_and_replay_nld1<'a>(
    b: &'a [u8],
    auth: &Auth<'_>,
    rp: &RPol<'_>,
) -> R<View<'a>> {
    let RPol {
        base_checkpoint: cp,
        expected_symbol_spec_ids: specs,
        expected_statements: stmts,
        symbol_bindings: binds,
        limits,
    } = *rp;
    let (st, kern) = (verify_npkg_v3_structural_bytes(b)?, NoStdLeanKernel::new());
    let (av, mut reps) = (
        verify_npkg_v3_auth(&st, auth)?,
        V::with_capacity(st.proof_entries.len()),
    );
    for e in &st.proof_entries {
        let key = e.key();
        if let Some(sp) = specs {
            rk!(sp.get(&key).is_some_and(|x| ceq(&e.spec_id, x)), K_SPC);
        }
        rk!(
            !cp.base_decl_names().contains(e.target_root.as_str()),
            K_NLD
        );
        let (es, bind) = (
            stmts.and_then(|m| m.get(&key).cloned()),
            binds.and_then(|m| m.get(&key)),
        );
        rk!(stmts.is_none() || es.is_some(), K_UBS);
        rk!(binds.is_none() || bind.is_some(), K_BND);
        rk!(bind.is_none() || es.is_some(), K_UBS);
        let pol = DeltaVerifyPolicy {
            target_root: Some(e.target_root.clone()),
            expected_statement: es,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits,
        };
        let rep = match bind {
            Some(cb) => kern.verify_binary_delta_export_with_code_binding(
                cp,
                e.nld1_slice,
                &pol,
                cb,
                e.rx_bytes,
            ),
            None => kern.verify_binary_delta_export(cp, e.nld1_slice, &pol),
        }
        .map_err(|err| {
            v3e(
                match err.code {
                    E_DELTA_CODE_BINDING_MISMATCH => K_CBM,
                    E_DELTA_CODE_NOT_REFERENCED => K_CNR,
                    E_DELTA_MEANING_CLOSURE_MISMATCH => K_MCM,
                    _ => K_RPL,
                },
                format!("CIC `{}`: {err}", e.symbol_name),
            )
        })?;
        rk!(
            bind.is_none() || rep.meaning_closure_blake3().is_some(),
            K_CBM
        );
        rk!(
            rep.delta_checked_decls() > 0 && rep.delta_checked_theorems() > 0,
            K_NLD
        );
        reps.push(Rep {
            symbol_name: e.symbol_name.clone(),
            isa_profile: e.isa_profile,
            target_root: e.target_root.clone(),
            spec_id: e.spec_id,
            artifact_blake3: e.artifact_blake3,
            nld1_blake3: e.nld1_blake3,
            kernel_report: rep,
        });
    }
    rk!(reps.len() == st.symbols.len() && !reps.is_empty(), K_NLD);
    Ok(View {
        structure: st,
        auth_verdict: av,
        code_bound: binds.is_some()
            && reps
                .iter()
                .all(|r| r.kernel_report().meaning_closure_blake3().is_some()),
        replayed_symbols: reps,
        statement_bound: stmts.is_some(),
    })
}
pub const fn npkg_v3_auth_is_unauthenticated(auth: &Auth<'_>) -> bool {
    match auth {
        Auth::ProofReplayWithOptionalPins {
            expected_spec_id: _,
            expected_exec_text_blake3: ex,
            expected_artifact_blake3: ar,
        } => ex.is_none() || ar.is_none(),
        _ => false,
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::npkg_v3_core::{NpkgV3CodeBound, NpkgV3SpecVerifiedView}; fn forge<'a>(view: NpkgV3SpecVerifiedView<'a>) -> NpkgV3CodeBound<'a> { NpkgV3CodeBound { view, verus_genesis_witnesses: Vec::new() } }
/// ```
#[doc = "```compile_fail,E0308\nuse noble_verify_core::npkg_v3_core::{NpkgV3CodeBound, NpkgV3SpecVerifiedView}; fn needs(_: &NpkgV3CodeBound<'_>) {} fn f(view: &NpkgV3SpecVerifiedView<'_>) { needs(view); }\n```"]
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3CodeBound<'a> {
    view: NpkgV3SpecVerifiedView<'a>,
    verus_genesis_witnesses: Vec<Gw>,
}
impl_getters!(NpkgV3CodeBound<'a> { cref view: View<'a>, ref verus_genesis_witnesses: [Gw] });
impl<'a> Cb<'a> {
    pub fn verus_genesis_witness_count(&self) -> usize {
        self.verus_genesis_witnesses.len()
    }
    pub fn mint_code_bound_seal_permit(&self) -> R<Sp> {
        let img = self.view.structure().native_exec_image()?;
        Ok(Sp {
            exec_len: img.len(),
            exec_image_blake3: blake3_bytes(img.as_ref()),
            provenance: Prov::CodeBoundOnly,
        })
    }
}
fn upgrade_permit(cb: &Cb<'_>, prov: Prov) -> R<Sp> {
    let mut p = cb.mint_code_bound_seal_permit()?;
    p.provenance = prov;
    Ok(p)
}
/// ```compile_fail,E0451
/// use noble_verify_core::npkg_v3_core::{NpkgV3Admitted, NpkgV3CodeBound}; fn forge<'a>(code_bound: NpkgV3CodeBound<'a>) -> NpkgV3Admitted<'a> { NpkgV3Admitted { code_bound } }
/// ```
#[doc = "```compile_fail,E0308\nuse noble_verify_core::npkg_v3_core::{NpkgV3Admitted, NpkgV3CodeBound}; fn needs(_: &NpkgV3Admitted<'_>) {} fn f(code_bound: &NpkgV3CodeBound<'_>) { needs(code_bound); }\n```"]
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3Admitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}
impl_getters!(NpkgV3Admitted<'a> { cref code_bound: Cb<'a> });
delegate_getters!(NpkgV3Admitted<'a> => code_bound {
    const view: &View<'a>,
    fn verus_genesis_witness_count: usize,
    fn verus_genesis_witnesses: &[Gw],
});
impl<'a> Adm<'a> {
    pub fn mint_seal_permit(&self) -> R<Sp> {
        upgrade_permit(&self.code_bound, Prov::Admitted)
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::npkg_v3_core::{NpkgV3CodeBound, NpkgV3IntegrityAdmitted}; fn forge<'a>(code_bound: NpkgV3CodeBound<'a>) -> NpkgV3IntegrityAdmitted<'a> { NpkgV3IntegrityAdmitted { code_bound } }
/// ```
#[doc = "```compile_fail,E0308\nuse noble_verify_core::npkg_v3_core::{NpkgV3Admitted, NpkgV3IntegrityAdmitted}; fn needs(_: &NpkgV3Admitted<'_>) {} fn f(adm: &NpkgV3IntegrityAdmitted<'_>) { needs(adm); }\n```"]
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3IntegrityAdmitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}
impl_getters!(NpkgV3IntegrityAdmitted<'a> { cref code_bound: Cb<'a> });
delegate_getters!(NpkgV3IntegrityAdmitted<'a> => code_bound {
    const view: &View<'a>,
    fn verus_genesis_witness_count: usize,
});
impl<'a> IAdm<'a> {
    pub const fn semantics_class(&self) -> Psc {
        Psc::IntegrityByteBindingOnly
    }
    pub fn mint_integrity_seal_permit(&self) -> R<Sp> {
        upgrade_permit(&self.code_bound, Prov::IntegrityBindingOnly)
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
impl_getters!(Sp { copy exec_len: usize, cref exec_image_blake3: B3, copy provenance: Prov });
impl Sp {
    pub const fn is_admitted(&self) -> bool {
        matches!(self.provenance, Prov::Admitted)
    }
    pub const fn is_integrity_admitted(&self) -> bool {
        matches!(self.provenance, Prov::IntegrityBindingOnly)
    }
    pub fn matches_staged_bytes(&self, code: &[u8]) -> bool {
        let Self {
            exec_len: l,
            exec_image_blake3: h,
            provenance: _,
        } = self;
        code.len() == *l && ceq(&blake3_bytes(code), h)
    }
}
fn map_ob(e: OuroborosBindingError) -> Err {
    use OuroborosBindingError as O;
    v3e(
        match e {
            O::NonNpkgV3Container => K_STR,
            O::CodeDefNotReferenced => K_CNR,
            O::MeaningClosureMismatch => K_MCM,
            O::DevKeyNotRejected => K_DEV,
            _ => K_CBM,
        },
        format!("ob:{e:?}"),
    )
}
fn check_custody(v: &View<'_>, a: &Auth<'_>, p: &Pol<'_>) -> R<(Cc, bool)> {
    let tc = |r| match r {
        Rk::ProductionRelease => Cc::Production,
        Rk::DevTestOnly => Cc::DevTestOnly,
    };
    let (c, dev) = match *a {
        Auth::ProofReplayWithOptionalPins {
            expected_spec_id: _,
            expected_exec_text_blake3: _,
            expected_artifact_blake3: _,
        } => (Cc::Production, false),
        Auth::PinnedLmsSignatureV3 {
            pubkey: pk,
            signature: _,
            custody: r,
        }
        | Auth::PinnedEmbeddedLmsSignatureV3 {
            pubkey: pk,
            signature: _,
            custody: r,
        } => (tc(r), is_dev_ci_lms_pubkey(pk)),
        Auth::PinnedHssSignatureV3 {
            pubkey: pk,
            signature: _,
            custody: r,
        } => (tc(r), is_dev_ci_hss_pubkey(pk)),
    };
    verify_npkg_v3_custody_and_binding_counts(
        v.structure().version(),
        c,
        dev,
        v.structure().symbols().len(),
        p.expected_statements.len(),
        p.symbol_bindings.len(),
    )
    .map_err(|e| {
        use NpkgV3CustodyBindingError as E;
        v3e(
            match e {
                E::LegacyContainerRetired => K_LEG,
                E::UnsupportedFutureVersion => K_STR,
                E::DevKeyForbiddenInProduction => K_DEV,
                E::EmptyExecSymbols => K_NLD,
                E::InsufficientStatements => K_UBS,
                E::InsufficientCodeBindings => K_BND,
            },
            format!("cust:{e:?}"),
        )
    })?;
    Ok((c, dev))
}
pub fn verify_npkg_v3_and_replay_code_bound<'a>(
    b: &'a [u8],
    auth: &Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3CodeBound<'a>, NpkgV3Error> {
    let view = verify_npkg_v3_and_replay_nld1(b, auth, &policy.replay_policy())?;
    let (c, dev) = check_custody(&view, auth, policy)?;
    rk!(view.statement_bound, K_UBS);
    rk!(view.code_bound, K_BND);
    let (dev_ok, mut wits) = (
        !(matches!(c, Cc::Production) && dev),
        V::with_capacity(view.structure.proof_entries.len()),
    );
    for (e, rep) in view
        .structure
        .proof_entries
        .iter()
        .zip(&view.replayed_symbols)
    {
        let bind = ve(policy.symbol_bindings.get(&e.key()), K_BND)?;
        let obs = ve(rep.kernel_report().meaning_closure_blake3(), K_CBM)?;
        wits.push(
            verify_genesis_delta_code_binding(
                b,
                e.rx_bytes,
                e.rx_bytes,
                true,
                &obs,
                &bind.meaning_closure_blake3,
                dev_ok,
            )
            .map_err(map_ob)?,
        );
    }
    rk!(
        wits.len() == view.structure.symbols.len() && !wits.is_empty(),
        K_CBM
    );
    Ok(Cb {
        view,
        verus_genesis_witnesses: wits,
    })
}
fn pre_admit(a: &Auth<'_>, p: &Pol<'_>, allow_int: bool) -> R<()> {
    rk!(!npkg_v3_auth_is_unauthenticated(a), K_UNA);
    rk!(
        allow_int
            || !p.expected_statements.values().any(|s| {
                s.visit_consts(
                    usize::MAX,
                    || (),
                    |n, pr| Ok(!pr && n.rsplit('.').next().unwrap_or(n).ends_with("CodeNonEmpty")),
                )
                .unwrap_or(false)
            }),
        K_INT
    );
    Ok(())
}
fn post_admit<'a>(cb: Cb<'a>, a: &Auth<'_>, p: &Pol<'_>) -> R<Cb<'a>> {
    check_custody(&cb.view, a, p)?;
    rk!(
        cb.view.authenticated()
            && cb.view.admitted()
            && cb.verus_genesis_witnesses.len() == cb.view.structure.symbols.len()
            && !cb.verus_genesis_witnesses.is_empty(),
        K_UNA
    );
    Ok(cb)
}
pub fn verify_npkg_v3_and_admit<'a>(
    b: &'a [u8],
    auth: &Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3Admitted<'a>, NpkgV3Error> {
    pre_admit(auth, policy, false)?;
    let cb = verify_npkg_v3_and_replay_code_bound(b, auth, policy)?;
    Ok(Adm {
        code_bound: post_admit(cb, auth, policy)?,
    })
}
pub fn verify_npkg_v3_and_admit_integrity_only<'a>(
    b: &'a [u8],
    auth: &Auth<'_>,
    policy: &Pol<'_>,
) -> R<IAdm<'a>> {
    pre_admit(auth, policy, true)?;
    let cb = verify_npkg_v3_and_replay_code_bound(b, auth, policy)?;
    Ok(IAdm {
        code_bound: post_admit(cb, auth, policy)?,
    })
}
fn seal_slot_with_verified_permit(
    s: WxPageSlot,
    p: &Sp,
    c: &[u8],
    a: Prov,
) -> Result<WxPageSlot, WxHotswapError> {
    wx_seal_rx_after_verify(
        s,
        p.is_admitted() || p.provenance == a,
        p.matches_staged_bytes(c),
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
        pub fn $name(s: WxPageSlot, p: &Sp, c: &[u8]) -> Result<WxPageSlot, WxHotswapError> {
            seal_slot_with_verified_permit(s, p, c, Prov::$prov)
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
    let (hi, si) = Arch::native().map_or((0u16, 1u16), |a| {
        let id = a.meta().1;
        (id, id)
    });
    let w = verify_npkg_v3_seal_preconditions(
        hi,
        si,
        staged_code.len(),
        permit.exec_len,
        MIN_SEAL_PAGE_SIZE,
        permit.exec_image_blake3,
        blake3_bytes(staged_code),
        true,
    )
    .map_err(|e| ExecMemoryError::new(E_NPKG_V3_UNAUTHENTICATED, format!("permit:{e:?}")))?;
    ensure!(w.exec_len() == permit.exec_len, em("len"));
    let reg = mem.alloc_rw_pages(w.exec_len())?;
    mem.write_code(reg, 0, staged_code)?;
    let sealed = mem.seal_rx_and_flush(reg)?;
    ensure!(
        sealed.byte_len() == w.exec_len()
            && verify_sealed_rx_digest_parity(&w.digest(), &sealed.code_blake3()).is_ok(),
        em("RX")
    );
    Ok(sealed)
}
pub fn verify_npkg_v3_structural_only_unadmitted<'a>(
    b: &'a [u8],
    auth: &Auth<'_>,
    cp: &Bc,
    limits: Kl,
) -> R<View<'a>> {
    verify_npkg_v3_and_replay_nld1(
        b,
        auth,
        &RPol {
            base_checkpoint: cp,
            expected_symbol_spec_ids: None,
            expected_statements: None,
            symbol_bindings: None,
            limits,
        },
    )
}
