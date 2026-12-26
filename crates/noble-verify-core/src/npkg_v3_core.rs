#![forbid(unsafe_code)]
use crate::{
    binary_delta_export::*,
    lean_kernel_nostd::*,
    npkg_core::*,
    option_b_dag::{t::*, OptionBNoStdExprAst as Ast},
    ports::*,
    pqc_lms::{ct_root_eq as ceq, *},
    recipe::*,
};
use alloc::borrow::Cow;
use noble_pcc_elf_core::{
    elf64_loader::*, nld1_nfat_core::parse_nfat_header, npkg_header_core::*, npkg_v3_seal_core::*,
    ouroboros_binding_core::*, wx_hotswap_core::*,
};
pub_consts! {
    U: NPKG_V3_HEADER_SIZE_USIZE = NPKG_V3_HEADER_SIZE as U, NPKG_V3_TARGET_ROOT_MAX = 64;
    u32: NPKG_V3_KNOWN_FLAGS_MASK = NPKG_KNOWN_FLAGS_MASK | NPKG_FLAG_HAS_PROOF_TABLE;
}
pub_strs!(
    NPKG_V3_EXT_HEADER_DIGEST_DOMAIN = "noble-npkg-v3-ext-hdr/v1",
    NPKG_LMS_SIGNING_DOMAIN_V3 = "noble-lms-npkg/v3",
    DEV_CI_LMS_PUBKEY_BLAKE3_HEX =
        "68b037bd70adb2f75b65676800f5b6b3623852fc8398415276368cce70f54ad8",
);
pub const DEV_CI_LMS_PUBKEY_BLAKE3: B3 = [
    104, 176, 55, 189, 112, 173, 178, 247, 91, 101, 103, 104, 0, 245, 182, 179, 98, 56, 82, 252,
    131, 152, 65, 82, 118, 54, 140, 206, 112, 245, 74, 216,
];
macro_rules! v3_errors {
    ($($a:ident : $v:ident => $c:ident),* $(,)?) => {
        pub_err_codes!($($c),*);
        define_kind_enum!(NpkgV3ErrorKind { $($v => $c),* });
        $(const $a: K = K::$v;)*
    };
}
v3_errors!(
    KL: LegacyUnreplayedRetired => E_NPKG_LEGACY_UNREPLAYED_RETIRED,
    KN: MissingEmbeddedNld1 => E_NPKG_V3_MISSING_EMBEDDED_NLD1,
    KUV: UnverifiedForbidden => E_NPKG_V3_UNVERIFIED_FORBIDDEN,
    KT: ProofTampered => E_NPKG_V3_PROOF_TAMPERED,
    KA: ArtifactBindingMismatch => E_NPKG_V3_ARTIFACT_BINDING_MISMATCH,
    KSP: SpecIdMismatch => E_NPKG_V3_SPEC_ID_MISMATCH,
    KR: ReplayFailed => E_NPKG_V3_REPLAY_FAILED,
    KU: UnboundStatement => E_NPKG_V3_UNBOUND_STATEMENT,
    KB: BindingRequired => E_NPKG_V3_BINDING_REQUIRED,
    KC: CodeBindingMismatch => E_NPKG_V3_CODE_BINDING_MISMATCH,
    KNR: CodeNotReferenced => E_NPKG_V3_CODE_NOT_REFERENCED,
    KM: MeaningClosureMismatch => E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
    KUA: Unauthenticated => E_NPKG_V3_UNAUTHENTICATED,
    KLM: LmsSignatureInvalid => E_NPKG_V3_LMS_SIGNATURE_INVALID,
    KD: DevKeyForbidden => E_RELEASE_DEV_KEY_FORBIDDEN,
    KUR: UnreplayedForbiddenByDefault => E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT,
    KS: StructuralInvalid => E_NPKG_V3_STRUCTURAL_INVALID,
    KAR: ExecArchAbsent => E_NPKG_V3_EXEC_ARCH_ABSENT,
    KI: IntegrityOnlyNotIsaRefinement => E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT,
);
define_kind_error!(NpkgV3Error, NpkgV3ErrorKind);
use {
    self::canonical_npkg_lms_signing_message_v3 as lms_msg, alloc::collections::BTreeMap,
    CoreNpkgCustodyProfile as Cc, GenesisCodeBoundWitness as Gw, NpkgAuthVerdict as Vd,
    NpkgCoreIsaProfile as Isa, NpkgElfKind as Ek, NpkgExecArch as Arch, NpkgFatLayoutMode as Lay,
    NpkgLmsSigningInputsV3 as Li, NpkgV3AdmissionPolicy as P, NpkgV3Auth as A,
    NpkgV3CodeBound as Cb, NpkgV3Error as E, NpkgV3ErrorKind as K, NpkgV3ProofEntry as Pe,
    NpkgV3ReplayPolicy as RP, NpkgV3ReplayedSymbolReceipt as Rep, NpkgV3SpecVerifiedView as Vw,
    NpkgV3StructuralView as SV, ReleaseKeyCustodyProfile as Rk, SealPermit as Sp,
    SealPermitProvenance as Pv,
};
type R<T = ()> = Result<T, E>;
type SymMap<X> = M<(String, String), X>;
fn es() -> E {
    E::ke(KS)
}
fn serr(m: impl Into<String>) -> E {
    E::new(KS, m)
}
fn ec(c: u8, m: String) -> E {
    E::new(if c < 2 { KS } else { KT }, m)
}
macro_rules! rs {
    ($c:expr) => {
        ck!($c, KS)
    };
}
fn ra<const N: U>(b: &[u8], o: U) -> R<[u8; N]> {
    read_arr_with(b, o, es)
}
fn to_u(v: u64) -> R<U> {
    U::try_from(v).ek(KS)
}
fn add64(a: u64, b: u64) -> R<u64> {
    a.checked_add(b).ek(KS)
}
fn h32(b: &[u8], o: U) -> R<u32> {
    read_u32_le(b, o).ek(KS)
}
fn h64(b: &[u8], o: U) -> R<u64> {
    read_u64_le(b, o).ek(KS)
}
der_c! {
    pub enum ProofSemanticsClass { IsaRefinement, IntegrityByteBindingOnly }
    pub enum ReleaseKeyCustodyProfile { ProductionRelease, DevTestOnly }
    pub enum ReleaseAdmissionMode { RequireSpecVerifiedReplay, AllowUnreplayedAuthOnly }
    pub enum SealPermitProvenance { Admitted, CodeBoundOnly, IntegrityBindingOnly }
}
pub use crate::pqc_lms::{is_dev_ci_hss_pubkey_bytes, is_dev_ci_lms_pubkey_bytes};
pub fn is_dev_ci_lms_pubkey(pk: &LmsPublicKey) -> B {
    is_dev_ci_lms_pubkey_bytes(&pk.to_bytes())
}
pub fn is_dev_ci_hss_pubkey(pk: &HssPublicKey) -> B {
    is_dev_ci_hss_pubkey_bytes(&pk.to_bytes())
}
pub fn enforce_release_lms_key_custody(pk: &LmsPublicKey, p: Rk) -> R {
    ck!(p != Rk::ProductionRelease || !is_dev_ci_lms_pubkey(pk), KD);
    Ok(())
}
pub fn enforce_release_hss_key_custody(pk: &HssPublicKey, p: Rk) -> R {
    enforce_release_lms_key_custody(pk.top_pk(), p)
}
pub fn enforce_single_executable_container_magic(b: &[u8]) -> R {
    validate_single_executable_container_magic(b)
        .map_err(|_| serr("E_SECONDARY_CONTAINER_FORBIDDEN"))
}
pub fn reject_legacy_v1_v2_container(b: &[u8]) -> R {
    if b.len() >= 12 {
        let (m, v) = (&b[0..8], read_u32_le(b, 8).unwrap_or(0));
        ck!(
            !((m == NPKG_MAGIC && v == NPKG_VERSION)
                || (m == NPKG_MAGIC_V2 && v == NPKG_VERSION_V2)),
            KL
        );
    }
    Ok(())
}
pub fn enforce_default_spec_verified_mode(m: ReleaseAdmissionMode) -> R {
    ck!(m == ReleaseAdmissionMode::AllowUnreplayedAuthOnly, KUR);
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
pub fn canonical_npkg_lms_signing_message_v3(i: &Li) -> V<u8> {
    npkg_lms_msg!(
        i,
        NpkgLmsSigningInputsV3,
        NPKG_LMS_SIGNING_DOMAIN_V3,
        [approval_blake3, proof_table_blake3],
        [layout, elf_kind, version, verification_depth],
        &[
            &[layout.wire_byte(), elf_kind.wire_byte()],
            &version.to_le_bytes(),
            &verification_depth.to_le_bytes()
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
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
        custody: Rk,
    },
    PinnedEmbeddedLmsSignatureV3 {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
        custody: Rk,
    },
    PinnedHssSignatureV3 {
        pubkey: &'a HssPublicKey,
        signature: &'a HssSignature,
        custody: Rk,
    },
}
sealed_record! {
    pub struct NpkgV3ProofEntry<'a>(
        0 copy symbol_index: U,
        1 ref symbol_name: String => str,
        2 copy isa_profile: Isa,
        3 cref spec_id: B3,
        4 cref contract_id: B3,
        5 cref abi_id: B3,
        6 cref artifact_blake3: B3,
        7 cref nld1_blake3: B3,
        8 copy stack_bound_bytes: u32,
        9 copy verification_depth: u32,
        10 ref target_root: String => str,
        11 copy nld1_slice: &'a [u8],
        12 copy rx_bytes: &'a [u8],
    )
}
impl Pe<'_> {
    im!(s; key() -> (String, String) => (s.2.as_str().into(), s.1.clone()));
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3StructuralView<'a> {
    l: Lay,
    e: Ek,
    v: u32,
    o: u64,
    n: u64,
    b: B3,
    h: RawNpkgBaseHeader,
    s: CommonNpkgSlices<'a>,
    y: V<NpkgFlatSymbolEntry>,
    f: V<NpkgFatSliceRecord<'a>>,
    p: V<Pe<'a>>,
}
delegate_npkg_common!(NpkgV3StructuralView<'a>);
delegate_getters!(NpkgV3StructuralView<'a> => s { copy proof_table_slice => extra: &'a [u8] });
impl_getters!(NpkgV3StructuralView<'a> {
    copy layout at l: Lay,
    copy elf_kind at e: Ek,
    copy verification_depth at v: u32,
    copy proof_table_off at o: u64,
    copy proof_table_len at n: u64,
    cref proof_table_blake3 at b: B3,
    ref symbols at y: [NpkgFlatSymbolEntry],
    ref fat_slices at f: [NpkgFatSliceRecord<'a>],
    ref proof_entries at p: [Pe<'a>],
});
impl<'a> SV<'a> {
    cim!(s; pub is_fat_multi_isa() -> B => matches!(s.l, Lay::FatMultiIsa));
    im! {
        s;
        pub canonical_lms_signing_message_v3() -> V<u8> => lms_msg(&s.lms_signing_inputs_v3());
        pub canonical_embedded_lms_signing_message_v3() -> V<u8> => {
            let mut i = s.lms_signing_inputs_v3();
            i.approval_blake3 = blake3_bytes(b"");
            lms_msg(&i)
        };
        pub native_exec_image() -> R<Cow<'a, [u8]>> => s.exec_image_for_arch(Arch::native().ek(KAR)?);
        pub lms_signing_inputs_v3() -> Li => lms_inputs_from_hdr!(Li, s.h, {
            approval_blake3: s.h.approval_blake3, proof_table_blake3: s.b, layout: s.l, elf_kind: s.e, version: s.h.version, verification_depth: s.v,
        });
        pub exec_image_for_arch(arch: Arch) -> R<Cow<'a, [u8]>> => {
            let (et, fl): (_, V<B>) = (s.s.exec_text, s.p.iter().map(|x| Arch::of_profile(x.2) == Some(arch)).collect());
            ensure!(fl.iter().any(|&m| m), E::new(KAR, arch.as_str()));
            if fl.iter().all(|&m| m) { return Ok(Cow::Borrowed(et)); }
            let mut img = vec![arch.trap_fill_byte(); et.len()];
            for (sym, &m) in s.y.iter().zip(&fl) {
                if m {
                    let (a, b) = sym_rx_range(sym, et)?;
                    img[a..b].copy_from_slice(&et[a..b]);
                }
            }
            Ok(Cow::Owned(img))
        };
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
        use Isa::*;
        match p {
            X86_64Avx512Vl | X86_64Avx2 | X86_64Baseline => Some(Self::X86_64),
            Aarch64Neon => Some(Self::Aarch64),
            Riscv64 => Some(Self::Riscv64),
            Wasm32 => None,
        }
    }
    cim! {
        val s;
        meta() -> (TargetIsa, u16, u8) => match s {
            Self::X86_64 => (TargetIsa::X86_64, EM_X86_64, 0xCC),
            Self::Aarch64 => (TargetIsa::Aarch64, EM_AARCH64, 0),
            Self::Riscv64 => (TargetIsa::Riscv64, EM_RISCV, 0),
        };
        pub trap_fill_byte() -> u8 => s.meta().2;
    }
}
fn sym_rx_range(sym: &NpkgFlatSymbolEntry, et: &[u8]) -> R<(U, U)> {
    let (s, l) = (
        to_u(u64::from(sym.exec_offset()))?,
        to_u(u64::from(sym.size_bytes()))?,
    );
    Ok((
        s,
        verify_npkg_v3_symbol_in_exec_bounds(s, l, et.len()).ek(KS)?,
    ))
}
#[derive(Clone)]
pub struct NpkgV3ReplayPolicy<'a> {
    pub base_checkpoint: &'a BaseEnvCheckpoint,
    pub expected_symbol_spec_ids: O<&'a SymMap<B3>>,
    pub expected_statements: O<&'a SymMap<Ast>>,
    pub symbol_bindings: O<&'a SymMap<DeltaCodeBinding>>,
    pub limits: KernelCheckLimits,
}
/// ```compile_fail,E0063
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3AdmissionPolicy { base_checkpoint: todo!(), expected_symbol_spec_ids: None, expected_statements: todo!(), limits: todo!() };
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3AdmissionPolicy { base_checkpoint: todo!(), expected_symbol_spec_ids: None, expected_statements: todo!(), symbol_bindings: None, limits: todo!() };
/// ```
#[derive(Clone, Copy)]
pub struct NpkgV3AdmissionPolicy<'a> {
    pub base_checkpoint: &'a BaseEnvCheckpoint,
    pub expected_symbol_spec_ids: O<&'a SymMap<B3>>,
    pub expected_statements: &'a BTreeMap<(String, String), Ast>,
    pub symbol_bindings: &'a BTreeMap<(String, String), DeltaCodeBinding>,
    pub limits: KernelCheckLimits,
}
impl<'a> P<'a> {
    cim!(s; pub replay_policy() -> RP<'a> => {
        let Self { base_checkpoint, expected_symbol_spec_ids, expected_statements, symbol_bindings, limits } = *s;
        RP { base_checkpoint, expected_symbol_spec_ids, expected_statements: Some(expected_statements), symbol_bindings: Some(symbol_bindings), limits }
    });
}
sealed_record! {
    pub struct NpkgV3ReplayedSymbolReceipt(
        0 ref symbol_name: String => str,
        1 copy isa_profile: Isa,
        2 ref target_root: String => str,
        3 cref spec_id: B3,
        4 cref artifact_blake3: B3,
        5 cref nld1_blake3: B3,
        6 cref kernel_report: BinaryDeltaKernelReport,
    )
}
sealed_record! {
    pub struct NpkgV3SpecVerifiedView<'a>(
        0 cref structure: SV<'a>,
        1 cref auth_verdict: Vd,
        2 ref replayed_symbols: V<Rep> => [Rep],
        3 copy statement_bound: B,
        4 copy code_bound: B,
    )
}
impl<'a> Vw<'a> {
    cim! {
        _s;
        pub authenticated() -> B => !matches!(_s.1, Vd::Unauthenticated);
        pub spec_verified() -> B => _s.3 && _s.4;
        pub admitted() -> B => _s.spec_verified() && _s.authenticated();
        pub live_replayed() -> B => true;
        pub independent_kernel_verified() -> B => false;
    }
    im!(s; pub replayed_symbol_count() -> U => s.2.len());
}
fn map_v3e(e: NpkgV3CoreError) -> E {
    use NpkgV3CoreError::*;
    E::ke(match e {
        UnverifiedDepthForbidden => KUV,
        MissingProofTableFlag | MissingEmbeddedNld1 | ProofCountMismatch | EmptyNld1Blob => KN,
        ProofPaddingTamper => KT,
        _ => KS,
    })
}
pub fn verify_npkg_v3_structural_bytes<'a>(raw: &'a [u8]) -> R<SV<'a>> {
    const PH: U = NPKG_PROOF_TABLE_HEADER_BYTES as U;
    const PE: U = NPKG_PROOF_ENTRY_BYTES as U;
    reject_legacy_v1_v2_container(raw)?;
    let fl = u64::try_from(raw.len()).ek(KS)?;
    rs!(raw.len() >= NPKG_V3_HEADER_SIZE_USIZE && fl <= NPKG_MAX_FILE_BYTES);
    let h = parse_npkg_base_header(raw, es)?;
    let x = ra::<64>(raw, NPKG_HEADER_SIZE)?;
    let (q3, q6) = (|o| h32(&x, o), |o| h64(&x, o));
    let (o, n, ptc, pte, v, res, b) = (
        q6(0)?,
        q6(8)?,
        q3(16)?,
        q3(20)?,
        q3(24)?,
        q3(28)?,
        ra(&x, 32)?,
    );
    rs!(h.magic == NPKG_MAGIC_V3
        && h.version == NPKG_VERSION_V3
        && (h.flags & !NPKG_V3_KNOWN_FLAGS_MASK) == 0
        && h.reserved_zero == 0
        && res == 0
        && h.total_file_len == fl);
    ck!(
        ceq(&compute_v3_ext_header_blake3(&x), &h.slot_448)
            && ceq(
                &blake3_bytes(&raw[0..NPKG_HEADER_HASH_COVERED]),
                &h.header_blake3
            ),
        KT
    );
    let e = decode_elf_kind_from_flags(h.flags, es)?;
    h.check_section_flags_and_sizes(true).ek(KS)?;
    validate_npkg_v3_section_layout(
        h.version,
        h.flags,
        v,
        fl,
        h.symtab_count,
        h.payload_off,
        h.payload_len,
        h.exec_text_off,
        h.exec_text_len,
        o,
        n,
        ptc,
        pte,
    )
    .map_err(map_v3e)?;
    let s = verify_common_npkg_sections(
        raw,
        &h,
        NPKG_V3_HEADER_SIZE_USIZE,
        Some((o, n, b, "pt")),
        ec,
    )?;
    let l = Lay::from_is_fat_flag(h.flags);
    let (y, ps) = decode_npkg_symtab(s.symtab, &h, NPKG_V3_HEADER_SIZE, l, true, |_, m| serr(m))?;
    let (sb, isas): (V<_>, V<_>) = y
        .iter()
        .zip(&ps)
        .map(|(x, &p)| (x.stack_bound_bytes(), p.wire_id()))
        .unzip();
    verify_v3_exec_text(s.exec_text, &y, &ps)?;
    let f = match l {
        Lay::SingleIsa => {
            ck!(
                verify_or_borrow_isa_code(s.payload, e, ps[0])?.as_ref() == s.exec_text,
                KA
            );
            vec![]
        }
        Lay::FatMultiIsa => decode_v3_nfat(s.payload, e, s.exec_text, &y, &ps)?,
    };
    let ph = parse_npkg_v3_proof_table_header(s.extra, h.symtab_count).map_err(map_v3e)?;
    let pe = |i| &s.extra[PH + i * PE..][..PE];
    let gs: V<_> = (0..y.len())
        .map(|i| {
            let e = pe(i);
            let (o6, o3) = (|k| h64(e, k), |k| h32(e, k));
            rs!(o3(188)? == 0);
            Ok(NpkgV3ProofEntryGeom {
                nld1_off: o6(160)?,
                nld1_len: o6(168)?,
                stack_bound_bytes: o3(176)?,
                isa_wire_id: o3(180)?,
                verification_depth: o3(184)?,
            })
        })
        .collect::<R<_>>()?;
    validate_npkg_v3_proof_bijection(n, ph.dir_end, &gs, &sb, &isas).map_err(map_v3e)?;
    validate_npkg_v3_proof_table_zero_gaps(s.extra, ph.dir_end, &gs).map_err(map_v3e)?;
    let p = gs
        .into_iter()
        .zip(y.iter().zip(&ps))
        .enumerate()
        .map(|(i, (g, (sym, &prof)))| {
            let e = pe(i);
            let f = |o| ra(e, o);
            let [es, ec, ea, er, en] = [f(0)?, f(32)?, f(64)?, f(96)?, f(128)?];
            let tr = decode_nul_padded_with(&e[192..256], "", serr)?;
            let (a, z) = sym_rx_range(sym, s.exec_text)?;
            let rx = &s.exec_text[a..z];
            ck!(
                ceq(&ec, &h.contract_id) && ceq(&ea, &h.abi_id) && ceq(&blake3_bytes(rx), &er),
                KA
            );
            let ns = checked_slice_with(s.extra, g.nld1_off, g.nld1_len, "", serr)?;
            ck!(ceq(&blake3_bytes(ns), &en), KT);
            decode_binary_delta_export_with_limit(ns, MAX_DELTA_WIRE_BYTES).ek(KT)?;
            Ok(Pe(
                i,
                sym.name().into(),
                prof,
                es,
                ec,
                ea,
                er,
                en,
                g.stack_bound_bytes,
                g.verification_depth,
                tr,
                ns,
                rx,
            ))
        })
        .collect::<R<_>>()?;
    Ok(SV {
        l,
        e,
        v,
        o,
        n,
        b,
        h,
        s,
        y,
        f,
        p,
    })
}
fn verify_v3_gap(gap: &[u8], off: U, isa: Isa) -> R {
    use Isa::*;
    if gap.iter().all(|&b| b == 0) {
        return Ok(());
    }
    let ok = match isa {
        X86_64Baseline | X86_64Avx2 | X86_64Avx512Vl => {
            gap.iter().all(|&b| matches!(b, 0 | 0x90 | 0xcc))
        }
        Wasm32 => false,
        Aarch64Neon | Riscv64 => {
            let nop = if isa == Aarch64Neon {
                [0x1f, 0x20, 3, 0xd5]
            } else {
                [0x13, 0, 0, 0]
            };
            off % 4 == 0
                && gap.len() % 4 == 0
                && gap.chunks_exact(4).all(|c| c == [0; 4] || c == nop)
        }
    };
    ck!(ok, KT);
    Ok(())
}
fn verify_v3_exec_text(et: &[u8], syms: &[NpkgFlatSymbolEntry], ps: &[Isa]) -> R {
    rs!(!syms.is_empty() && syms.len() == ps.len());
    let mut ivs: V<_> = syms
        .iter()
        .zip(ps)
        .map(|(s, &p)| {
            let (a, b) = sym_rx_range(s, et)?;
            Ok((a, b, p))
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
    let (ti, is_ex, cs) = (
        Arch::of_profile(isa).ek(KS)?.meta().0,
        ek == Ek::Exec,
        |o, l| checked_slice_with(eb, o, l, "", serr),
    );
    let hdr = parse_elf64_header_for_isa(eb, ti).ek(KS)?;
    let ent = hdr.e_entry;
    rs!(hdr.e_type == if is_ex { ET_EXEC } else { ET_DYN } && hdr.e_phnum != 0);
    validate_isa_entry_point(ti, ent).ek(KS)?;
    if is_ex {
        validate_static_pvh_phdr_and_shdr(eb, &hdr).ek(KS)?;
    }
    let (phoff, mut ls, mut dynp, mut eok) = (to_u(hdr.e_phoff)?, vec![], None, false);
    for i in 0..U::from(hdr.e_phnum) {
        let base = phoff.checked_add(i * ELF64_PHENTSIZE as U).ek(KS)?;
        let (pt, pf) = (h32(eb, base)?, h32(eb, base + 4)?);
        rs!(pt != PT_INTERP && pt != PT_TLS && !(pt == PT_GNU_STACK && (pf & PF_X) != 0));
        if pt != PT_DYNAMIC && pt != PT_LOAD {
            continue;
        }
        let q = |j: U| h64(eb, base + 8 + j * 8);
        let (po, pv, pp, pfz, pmz) = (q(0)?, q(1)?, q(2)?, q(3)?, q(4)?);
        if pt == PT_DYNAMIC {
            rs!(!is_ex && dynp.is_none() && pfz == pmz && pfz != 0 && (pfz % 16) == 0);
            dynp = Some((po, pv, pfz));
        } else {
            rs!((pf & (PF_W | PF_X)) != (PF_W | PF_X));
            eok |= ent != 0 && (pf & PF_X) != 0 && add64(pv, pfz)? > ent && ent >= pv;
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
    validate_pt_load_geometry(&ls, u64::try_from(eb.len()).ek(KS)?).ek(KS)?;
    if is_ex {
        validate_pvh_physical_placement(&ls).ek(KS)?;
    } else {
        validate_dynamic_carrier_header_and_pt_loads(&hdr, &ls).ek(KS)?;
    }
    rs!(ent == 0 || eok);
    if let Some((doff, dv, dsz)) = dynp {
        let ds = cs(doff, dsz)?;
        let seg = &ls[find_containing_pt_load(&ls, dv, dsz, 0, PF_X).ek(KS)?];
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
    let [ex] = *ls
        .iter()
        .filter(|s| (s.p_flags & PF_X) != 0)
        .collect::<V<_>>()
    else {
        return Err(es());
    };
    rs!(ex.p_filesz == ex.p_memsz && ex.p_filesz != 0);
    Ok(cs(ex.p_offset, ex.p_filesz)?.to_vec())
}
fn decode_v3_nfat<'a>(
    pay: &'a [u8],
    ek: Ek,
    et: &[u8],
    syms: &[NpkgFlatSymbolEntry],
    ps: &[Isa],
) -> R<V<NpkgFatSliceRecord<'a>>> {
    let hdr = parse_nfat_header(pay).ek(KS)?;
    let (rs, mut cov) = (
        decode_nfat_entries_with_hdr(pay, hdr.slice_count, hdr.dir_end, |_, _| es(), ec)?,
        S::new(),
    );
    let rgs: V<_> = syms
        .iter()
        .zip(ps)
        .map(|(s, &p)| {
            let o = s.exec_offset() as U;
            (p, o, o.saturating_add(s.size_bytes() as U))
        })
        .collect();
    for rec in &rs {
        let isa = rec.isa_profile();
        let (lo, hi) = rgs
            .iter()
            .filter(|&&(p, _, _)| p == isa)
            .fold(None::<(U, U)>, |a, &(_, l, h)| {
                Some(a.map_or((l, h), |(x, y)| (x.min(l), y.max(h))))
            })
            .ek(KA)?;
        let bnd = verify_or_borrow_isa_code(rec.payload_slice(), ek, isa)?;
        let end = lo.checked_add(bnd.len()).ek(KA)?;
        ck!(
            end >= hi
                && end <= et.len()
                && bnd.as_ref() == &et[lo..end]
                && !rgs.iter().any(|&(p, o, e)| p != isa && o < end && e > lo),
            KA
        );
        cov.insert(isa);
    }
    ck!(ps.iter().all(|p| cov.contains(p)), KA);
    Ok(rs)
}
fn verify_or_borrow_isa_code<'a>(b: &'a [u8], ek: Ek, isa: Isa) -> R<Cow<'a, [u8]>> {
    if b.starts_with(&ELF_MAGIC) {
        Ok(Cow::Owned(verify_v3_elf64(b, ek, isa)?))
    } else {
        Ok(Cow::Borrowed(b))
    }
}
pub fn verify_npkg_v3_auth(st: &SV<'_>, auth: &A<'_>) -> R<Vd> {
    use A::*;
    let msg = || st.canonical_lms_signing_message_v3();
    let lms = |pk, sig, c, m: &[u8]| -> R<Vd> {
        enforce_release_lms_key_custody(pk, c)?;
        verify_lms_signature(pk, sig, m)
            .map(Vd::LmsVerified)
            .ek(KLM)
    };
    match *auth {
        ProofReplayWithOptionalPins {
            expected_spec_id: sp,
            expected_exec_text_blake3: ex,
            expected_artifact_blake3: ar,
        } => {
            for (a, e, k) in [
                (st.spec_id(), sp, KSP),
                (st.exec_text_blake3(), ex, KA),
                (st.artifact_blake3(), ar, KA),
            ] {
                ck!(e.is_none_or(|x| ceq(a, &x)), k);
            }
            Ok(if ex.is_some() && ar.is_some() {
                Vd::KeylessBlake3Pin
            } else {
                Vd::Unauthenticated
            })
        }
        PinnedLmsSignatureV3 {
            pubkey: pk,
            signature: sig,
            custody: c,
        } => lms(pk, sig, c, &msg()),
        PinnedEmbeddedLmsSignatureV3 {
            pubkey: pk,
            signature: sig,
            custody: c,
        } => {
            ck!(!st.approval_slice().is_empty(), KLM);
            lms(pk, sig, c, &st.canonical_embedded_lms_signing_message_v3())
        }
        PinnedHssSignatureV3 {
            pubkey: pk,
            signature: sig,
            custody: c,
        } => {
            enforce_release_hss_key_custody(pk, c)?;
            verify_hss_signature(pk, &msg(), sig)
                .map(Vd::HssVerified)
                .ek(KLM)
        }
    }
}
pub fn verify_npkg_v3_and_replay_nld1<'a>(b: &'a [u8], auth: &A<'_>, rp: &RP<'_>) -> R<Vw<'a>> {
    let RP {
        base_checkpoint: cp,
        expected_symbol_spec_ids: specs,
        expected_statements: stmts,
        symbol_bindings: binds,
        limits,
    } = *rp;
    let (st, kern) = (verify_npkg_v3_structural_bytes(b)?, NoStdLeanKernel::new());
    let (av, mut reps, ubs) = (verify_npkg_v3_auth(&st, auth)?, vec![], || {
        E::new(KU, "expected_statements")
    });
    for e in &st.p {
        let (key, tr) = (e.key(), &e.10);
        if let Some(sp) = specs {
            ck!(sp.get(&key).is_some_and(|x| ceq(&e.3, x)), KSP);
        }
        ck!(!cp.base_decl_names().contains(tr.as_str()), KN);
        let es = stmts
            .map(|m| m.get(&key).cloned().ok_or_else(ubs))
            .transpose()?;
        let bind = binds.map(|m| m.get(&key).ek(KB)).transpose()?;
        ensure!(bind.is_none() || es.is_some(), ubs());
        let pol = DeltaVerifyPolicy {
            target_root: Some(tr.clone()),
            expected_statement: es,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits,
        };
        let rep = match bind {
            Some(cb) => kern.verify_binary_delta_export_with_code_binding(cp, e.11, &pol, cb, e.12),
            None => kern.verify_binary_delta_export(cp, e.11, &pol),
        }
        .map_err(|err| {
            E::new(
                match err.code {
                    E_DELTA_CODE_BINDING_MISMATCH => KC,
                    E_DELTA_CODE_NOT_REFERENCED => KNR,
                    E_DELTA_MEANING_CLOSURE_MISMATCH => KM,
                    _ => KR,
                },
                e.2.as_str(),
            )
        })?;
        ck!(bind.is_none() || rep.meaning_closure_blake3().is_some(), KC);
        ck!(
            rep.delta_checked_decls() > 0 && rep.delta_checked_theorems() > 0,
            KN
        );
        reps.push(Rep(e.1.clone(), e.2, tr.clone(), e.3, e.6, e.7, rep));
    }
    ck!(reps.len() == st.y.len() && !reps.is_empty(), KN);
    Ok(Vw(st, av, reps, stmts.is_some(), binds.is_some()))
}
pub const fn npkg_v3_auth_is_unauthenticated(auth: &A<'_>) -> B {
    match auth {
        A::ProofReplayWithOptionalPins {
            expected_spec_id: _,
            expected_exec_text_blake3: ex,
            expected_artifact_blake3: ar,
        } => ex.is_none() || ar.is_none(),
        _ => false,
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3CodeBound { view: todo!(), verus_genesis_witnesses: vec![] };
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let v: &NpkgV3SpecVerifiedView<'_> = todo!();
/// let _: &NpkgV3CodeBound<'_> = v;
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3CodeBound<'a> {
    view: NpkgV3SpecVerifiedView<'a>,
    verus_genesis_witnesses: V<Gw>,
}
impl_getters!(NpkgV3CodeBound<'a> { cref view: Vw<'a>, ref verus_genesis_witnesses: [Gw] });
impl<'a> Cb<'a> {
    im!(s; pub verus_genesis_witness_count() -> U => s.verus_genesis_witnesses.len());
    pub fn mint_code_bound_seal_permit(&self) -> R<Sp> {
        let img = self.view.0.native_exec_image()?;
        Ok(Sp {
            exec_len: img.len(),
            exec_image_blake3: blake3_bytes(img.as_ref()),
            provenance: Pv::CodeBoundOnly,
        })
    }
}
fn upgrade_permit(cb: &Cb<'_>, prov: Pv) -> R<Sp> {
    let mut p = cb.mint_code_bound_seal_permit()?;
    p.provenance = prov;
    Ok(p)
}
/// ```compile_fail,E0451
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3Admitted { code_bound: todo!() };
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let c: &NpkgV3CodeBound<'_> = todo!();
/// let _: &NpkgV3Admitted<'_> = c;
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3Admitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}
impl_getters!(NpkgV3Admitted<'a> { cref code_bound: Cb<'a> });
delegate_getters!(NpkgV3Admitted<'a> => code_bound {
    const view: &Vw<'a>,
    fn verus_genesis_witness_count: U,
    fn verus_genesis_witnesses: &[Gw],
});
impl<'a> NpkgV3Admitted<'a> {
    pub fn mint_seal_permit(&self) -> R<Sp> {
        upgrade_permit(&self.code_bound, Pv::Admitted)
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3IntegrityAdmitted { code_bound: todo!() };
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let a: &NpkgV3IntegrityAdmitted<'_> = todo!();
/// let _: &NpkgV3Admitted<'_> = a;
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3IntegrityAdmitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}
impl_getters!(NpkgV3IntegrityAdmitted<'a> { cref code_bound: Cb<'a> });
delegate_getters!(NpkgV3IntegrityAdmitted<'a> => code_bound {
    const view: &Vw<'a>,
    fn verus_genesis_witness_count: U,
});
impl<'a> NpkgV3IntegrityAdmitted<'a> {
    cim!(_s; pub semantics_class() -> ProofSemanticsClass => ProofSemanticsClass::IntegrityByteBindingOnly);
    pub fn mint_integrity_seal_permit(&self) -> R<Sp> {
        upgrade_permit(&self.code_bound, Pv::IntegrityBindingOnly)
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::*;
/// let _ = SealPermit { exec_len: 4, exec_image_blake3: [0; 32], provenance: SealPermitProvenance::Admitted };
/// ```
/// ```compile_fail,E0599
/// use noble_verify_core::*;
/// let p: SealPermit = todo!();
/// let _ = p.clone();
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct SealPermit {
    exec_len: usize,
    exec_image_blake3: [u8; 32],
    provenance: SealPermitProvenance,
}
impl_getters!(Sp { copy exec_len: U, cref exec_image_blake3: B3, copy provenance: Pv });
impl Sp {
    cim! {
        s;
        pub is_admitted() -> B => matches!(s.provenance, Pv::Admitted);
        pub is_integrity_admitted() -> B => matches!(s.provenance, Pv::IntegrityBindingOnly);
    }
    im!(s; pub matches_staged_bytes(code: &[u8]) -> B => {
        let Self { exec_len: l, exec_image_blake3: h, provenance: _ } = s;
        code.len() == *l && ceq(&blake3_bytes(code), h)
    });
}
fn map_ob(e: OuroborosBindingError) -> E {
    use OuroborosBindingError as O;
    E::ke(match e {
        O::NonNpkgV3Container => KS,
        O::CodeDefNotReferenced => KNR,
        O::MeaningClosureMismatch => KM,
        O::DevKeyNotRejected => KD,
        _ => KC,
    })
}
fn check_custody(v: &Vw<'_>, a: &A<'_>, p: &P<'_>) -> R<(Cc, B)> {
    use A::*;
    let (r, dev) = match *a {
        ProofReplayWithOptionalPins {
            expected_spec_id: _,
            expected_exec_text_blake3: _,
            expected_artifact_blake3: _,
        } => (Rk::ProductionRelease, false),
        PinnedLmsSignatureV3 {
            pubkey: pk,
            signature: _,
            custody: r,
        }
        | PinnedEmbeddedLmsSignatureV3 {
            pubkey: pk,
            signature: _,
            custody: r,
        } => (r, is_dev_ci_lms_pubkey(pk)),
        PinnedHssSignatureV3 {
            pubkey: pk,
            signature: _,
            custody: r,
        } => (r, is_dev_ci_hss_pubkey(pk)),
    };
    let c = match r {
        Rk::ProductionRelease => Cc::Production,
        Rk::DevTestOnly => Cc::DevTestOnly,
    };
    verify_npkg_v3_custody_and_binding_counts(
        v.0.version(),
        c,
        dev,
        v.0.y.len(),
        p.expected_statements.len(),
        p.symbol_bindings.len(),
    )
    .map_err(|e| {
        use NpkgV3CustodyBindingError::*;
        E::ke(match e {
            LegacyContainerRetired => KL,
            UnsupportedFutureVersion => KS,
            DevKeyForbiddenInProduction => KD,
            EmptyExecSymbols => KN,
            InsufficientStatements => KU,
            InsufficientCodeBindings => KB,
        })
    })?;
    Ok((c, dev))
}
pub fn verify_npkg_v3_and_replay_code_bound<'a>(
    b: &'a [u8],
    auth: &A<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3CodeBound<'a>, NpkgV3Error> {
    let view = verify_npkg_v3_and_replay_nld1(b, auth, &policy.replay_policy())?;
    let (c, dev) = check_custody(&view, auth, policy)?;
    ck!(view.3, KU);
    ck!(view.4, KB);
    let dev_ok = !dev || c == Cc::DevTestOnly;
    let wits: V<_> = view
        .0
        .p
        .iter()
        .zip(&view.2)
        .map(|(e, rep)| {
            let bind = policy.symbol_bindings.get(&e.key()).ek(KB)?;
            let obs = rep.6.meaning_closure_blake3().ek(KC)?;
            verify_genesis_delta_code_binding(
                b,
                e.12,
                e.12,
                true,
                &obs,
                &bind.meaning_closure_blake3,
                dev_ok,
            )
            .map_err(map_ob)
        })
        .collect::<R<_>>()?;
    ck!(wits.len() == view.0.y.len() && !wits.is_empty(), KC);
    Ok(Cb {
        view,
        verus_genesis_witnesses: wits,
    })
}
pub fn verify_npkg_v3_and_admit<'a>(
    b: &'a [u8],
    auth: &A<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3Admitted<'a>, NpkgV3Error> {
    ck!(!npkg_v3_auth_is_unauthenticated(auth), KUA);
    ck!(
        !policy.expected_statements.values().any(|s| {
            s.visit_consts(
                U::MAX,
                || (),
                |n, pr| Ok(!pr && n.ends_with("CodeNonEmpty")),
            )
            .unwrap_or(false)
        }),
        KI
    );
    let code_bound = verify_npkg_v3_and_replay_code_bound(b, auth, policy)?;
    ck!(code_bound.view.admitted(), KUA);
    Ok(NpkgV3Admitted { code_bound })
}
pub fn verify_npkg_v3_and_admit_integrity_only<'a>(
    b: &'a [u8],
    auth: &A<'_>,
    policy: &P<'_>,
) -> R<NpkgV3IntegrityAdmitted<'a>> {
    ck!(!npkg_v3_auth_is_unauthenticated(auth), KUA);
    let code_bound = verify_npkg_v3_and_replay_code_bound(b, auth, policy)?;
    ck!(code_bound.view.admitted(), KUA);
    Ok(NpkgV3IntegrityAdmitted { code_bound })
}
fn seal_slot_with_verified_permit(
    s: WxPageSlot,
    p: &Sp,
    c: &[u8],
    a: Pv,
) -> Result<WxPageSlot, WxHotswapError> {
    wx_seal_rx_after_verify(
        s,
        p.is_admitted() || p.provenance == a,
        p.matches_staged_bytes(c),
    )
}
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = wx_seal_rx_with_permit(todo!(), &b""[..], &[]);
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let c: &NpkgV3CodeBound<'_> = todo!();
/// let _ = wx_seal_rx_with_permit(todo!(), c, &[]);
/// ```
pub fn wx_seal_rx_with_permit(
    s: WxPageSlot,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<WxPageSlot, WxHotswapError> {
    seal_slot_with_verified_permit(s, permit, staged_code, Pv::Admitted)
}
macro_rules! def_wx_seal_fn {
    ($name:ident, $prov:ident) => {
        pub fn $name(s: WxPageSlot, p: &Sp, c: &[u8]) -> Result<WxPageSlot, WxHotswapError> {
            seal_slot_with_verified_permit(s, p, c, Pv::$prov)
        }
    };
}
def_wx_seal_fn!(wx_seal_rx_with_code_bound_permit, CodeBoundOnly);
def_wx_seal_fn!(wx_seal_rx_with_integrity_permit, IntegrityBindingOnly);
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let c: &NpkgV3CodeBound<'_> = todo!();
/// let _ = wx_seal_rx_for_admitted(todo!(), c, &[]);
/// ```
pub fn wx_seal_rx_for_admitted(
    s: WxPageSlot,
    admitted: &NpkgV3Admitted<'_>,
    staged_code: &[u8],
) -> Result<WxPageSlot, WxHotswapError> {
    wx_seal_rx_with_permit(
        s,
        &admitted
            .mint_seal_permit()
            .map_err(|_| WxHotswapError::BytesHashMismatch)?,
        staged_code,
    )
}
/// ```compile_fail,E0308
/// use noble_verify_core::{npkg_v3_core::*, ports::*};
/// let m: &mut SimulatedWxMemoryPort = todo!();
/// let _ = stage_and_seal_exec_port_with_permit(m, &b""[..], &[]);
/// ```
pub fn stage_and_seal_exec_port_with_permit<M: ExecMemoryPort>(
    m: &mut M,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<SealedExecRegion, ExecMemoryError> {
    let (ea, sc, p) = (KUA.code(), staged_code, permit);
    let ((hi, si), l) = (
        Arch::native().map_or((0, 1), |a| {
            let i = a.meta().1;
            (i, i)
        }),
        p.exec_len,
    );
    let w = verify_npkg_v3_seal_preconditions(
        hi,
        si,
        sc.len(),
        l,
        MIN_SEAL_PAGE_SIZE,
        p.exec_image_blake3,
        blake3_bytes(sc),
        true,
    )
    .ek(ea)?;
    let n = w.exec_len();
    ck!(n == l, ea);
    let r = m.alloc_rw_pages(n)?;
    m.write_code(r, 0, sc)?;
    let se = m.seal_rx_and_flush(r)?;
    ck!(
        se.byte_len() == n
            && verify_sealed_rx_digest_parity(&w.digest(), &se.code_blake3()).is_ok(),
        ea
    );
    Ok(se)
}
pub fn verify_npkg_v3_structural_only_unadmitted<'a>(
    b: &'a [u8],
    auth: &A<'_>,
    cp: &BaseEnvCheckpoint,
    limits: KernelCheckLimits,
) -> R<Vw<'a>> {
    verify_npkg_v3_and_replay_nld1(
        b,
        auth,
        &RP {
            base_checkpoint: cp,
            expected_symbol_spec_ids: None,
            expected_statements: None,
            symbol_bindings: None,
            limits,
        },
    )
}
