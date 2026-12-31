#![forbid(unsafe_code)]
use crate::{
    binary_delta_export::*,
    lean_kernel_nostd::*,
    npkg_core::*,
    option_b_dag::{ByteListLayout, Ops, OptionBNoStdExprAst as Ast},
    ports::*,
    pqc_lms::{hss_vd, lms_vd, *},
    recipe::*,
    resource_bound::next_item,
};
use alloc::{borrow::Cow, collections::BTreeMap};
use core::marker::PhantomData;
pub use noble_pcc_elf_core::tcb_parsers::{
    npkg_v3_parse_core::*, store_lms_delta_core::npkg_v3_pub::*,
    v3_delta_ev_core::VerifiedV3ReplayPlanWitness,
};
use noble_pcc_elf_core::{
    nld1_nfat_core::parse_nfat_header, tcb_parsers::v3_delta_ev_core::v3_ops as vc,
    wx_hotswap_core::wx_seal_rx_after_verify,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl crate::recipe::ErrorKindCode for NpkgV3ErrorKind {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn kind_code(self) -> &'static str {
        self.code()
    }
}
pub type NpkgV3Error = crate::recipe::KindError<NpkgV3ErrorKind>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
trait _Ek<T>: crate::recipe::ToEk<T> + Sized {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn k(self, k: NpkgV3ErrorKind) -> Result<T, NpkgV3Error> {
        self.ek(k)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T, I: crate::recipe::ToEk<T>> _Ek<T> for I {}
use vc::{Arch, Ek, Gw, Lay, Pm, Pv, RelMode, Rk, SemCls, WxErr, WxSlot, K};
use {
    BaseEnvCheckpoint as Bcp, BinaryDeltaKernelReport as Bdr, DeltaCodeBinding as Dcb,
    HssPublicKey as Hpk, HssSignature as Hsg, KernelCheckLimits as Kl, LmsPublicKey as Lpk,
    LmsSignature as Lsg, NpkgAuthVerdict as Vd, NpkgFatSliceRecord as Fat,
    NpkgFlatSymbolEntry as Sym, NpkgV3AdmissionPolicy as P, NpkgV3Auth as A, NpkgV3CodeBound as Cb,
    NpkgV3Error as E, NpkgV3ProofEntry as Pe, NpkgV3ReplayPolicy as RP,
    NpkgV3ReplayedSymbolReceipt as Rep, NpkgV3SpecVerifiedView as Vw, NpkgV3StructuralView as SV,
    SealPermit as Sp,
};
type R<T = ()> = Result<T, E>;
type SymMap<X> = M<(String, String), X>;
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<K> for E {
    open spec fn obeys_from_spec() -> bool {
        false
    }

    closed spec fn from_spec(v: K) -> Self {
        arbitrary()
    }
}

impl vstd::std_specs::convert::FromSpecImpl<vc::CoreErr> for E {
    open spec fn obeys_from_spec() -> bool {
        false
    }

    closed spec fn from_spec(v: vc::CoreErr) -> Self {
        arbitrary()
    }
}

impl vstd::std_specs::convert::FromSpecImpl<vc::ObErr> for E {
    open spec fn obeys_from_spec() -> bool {
        false
    }

    closed spec fn from_spec(v: vc::ObErr) -> Self {
        arbitrary()
    }
}
} // verus!
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<K> for E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(x: K) -> Self {
        Self::ke(x)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<vc::CoreErr> for E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(x: vc::CoreErr) -> Self {
        Self::ke(vc::map_core(x))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<vc::ObErr> for E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(x: vc::ObErr) -> Self {
        Self::ke(vc::map_ob(x))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn es() -> E {
    E::ke(K::StructuralInvalid)
}
pub use crate::pqc_lms::{is_dev_ci_hss_pubkey_bytes, is_dev_ci_lms_pubkey_bytes};
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn is_dev_ci_lms_pubkey(pk: &Lpk) -> B {
    let b = pk.to_bytes();
    is_dev_ci_lms_pubkey_bytes(&b)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn is_dev_ci_hss_pubkey(pk: &Hpk) -> B {
    let b = pk.to_bytes();
    is_dev_ci_hss_pubkey_bytes(&b)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn enforce_release_lms_key_custody(pk: &Lpk, p: Rk) -> R {
    vc::cust(p, is_dev_ci_lms_pubkey(pk))?;
    Ok(())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn enforce_release_hss_key_custody(pk: &Hpk, p: Rk) -> R {
    enforce_release_lms_key_custody(pk.top_pk(), p)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn enforce_single_executable_container_magic(b: &[u8]) -> R {
    match vc::magic_ok(b) {
        Ok(()) => Ok(()),
        Err(_) => Err(E::new(K::StructuralInvalid, vc::E_SEC_CONT)),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn reject_legacy_v1_v2_container(b: &[u8]) -> R {
    vc::no_v12(b)?;
    Ok(())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn enforce_default_spec_verified_mode(m: RelMode) -> R {
    vc::def_mode(m)?;
    Ok(())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn canonical_npkg_lms_signing_message_v3(i: &NpkgLmsSigningInputsV3) -> V<u8> {
    let m = vc::lms_msg(i, false);
    bytes_to_vec(&m)
}
pub type NpkgV3Auth<'a> = vc::AuthC<'a, Lpk, Lsg, Hpk, Hsg>;
pub type NpkgV3ReplayPolicy<'a> = vc::RpC<'a, Bcp, SymMap<B3>, SymMap<Ast>, SymMap<Dcb>>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3ProofEntry<'a>(vc::PeMeta<'a>, String, String);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3ProofEntry<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn symbol_name(&self) -> &str {
        &self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn target_root(&self) -> &str {
        &self.2
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3ProofEntry<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn symbol_index(&self) -> U {
        self.0.symbol_index
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn isa_profile(&self) -> vc::Isa {
        self.0.isa_profile
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn stack_bound_bytes(&self) -> u32 {
        self.0.stack_bound_bytes
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verification_depth(&self) -> u32 {
        self.0.verification_depth
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nld1_slice(&self) -> &'a [u8] {
        self.0.nld1_slice
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn rx_bytes(&self) -> &'a [u8] {
        self.0.rx_bytes
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn spec_id(&self) -> &B3 {
        self.0.spec_id()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn contract_id(&self) -> &B3 {
        self.0.contract_id()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn abi_id(&self) -> &B3 {
        self.0.abi_id()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn artifact_blake3(&self) -> &B3 {
        self.0.artifact_blake3()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nld1_blake3(&self) -> &B3 {
        self.0.nld1_blake3()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> vc::PeV<'a, String> for Pe<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn pe_meta(&self) -> &vc::PeMeta<'a> {
        &self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn pe_names(&self) -> (&String, &String) {
        (&self.1, &self.2)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3ReplayedSymbolReceipt(vc::PeDigests, String, String, Bdr);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NpkgV3ReplayedSymbolReceipt {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn symbol_name(&self) -> &str {
        &self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn target_root(&self) -> &str {
        &self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn kernel_report(&self) -> &Bdr {
        &self.3
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NpkgV3ReplayedSymbolReceipt {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn isa_profile(&self) -> vc::Isa {
        self.0.isa_profile
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn spec_id(&self) -> &B3 {
        self.0.spec_id()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn artifact_blake3(&self) -> &B3 {
        self.0.artifact_blake3()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nld1_blake3(&self) -> &B3 {
        self.0.nld1_blake3()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl vc::McV for Rep {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rep_observed_mc(&self) -> O<B3> {
        self.3.meaning_closure_blake3()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3SpecVerifiedView<'a>(SV<'a>, Vd, V<Rep>, vc::VwFlags);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3SpecVerifiedView<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn structure(&self) -> &SV<'a> {
        &self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn auth_verdict(&self) -> &Vd {
        &self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn replayed_symbols(&self) -> &[Rep] {
        &self.2
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3SpecVerifiedView<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn authenticated(&self) -> B {
        self.3.authenticated
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn statement_bound(&self) -> B {
        self.3.statement_bound
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn code_bound(&self) -> B {
        self.3.code_bound
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn custody_profile(&self) -> Rk {
        self.3.custody_profile
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_dev_key(&self) -> B {
        self.3.is_dev_key
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn spec_verified(&self) -> B {
        self.3.spec_verified()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn admitted(&self) -> B {
        self.3.admitted()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn live_replayed(&self) -> B {
        self.3.live_replayed()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn independent_kernel_verified(&self) -> B {
        self.3.independent_kernel_verified()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Vw<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn replayed_symbol_count(&self) -> U {
        self.2.len()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgV3StructuralView<'a>(
    vc::HdrMeta,
    vc::RawHdr,
    CommonNpkgSlices<'a>,
    V<Sym>,
    V<Fat<'a>>,
    V<Pe<'a>>,
    V<vc::Span>,
);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3StructuralView<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn symbols(&self) -> &[Sym] {
        &self.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn fat_slices(&self) -> &[Fat<'a>] {
        &self.4
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn proof_entries(&self) -> &[Pe<'a>] {
        &self.5
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3StructuralView<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn layout(&self) -> Lay {
        self.0.layout
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn elf_kind(&self) -> Ek {
        self.0.elf_kind
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verification_depth(&self) -> u32 {
        self.0.verification_depth
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn proof_table_off(&self) -> u64 {
        self.0.proof_table_off
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn proof_table_len(&self) -> u64 {
        self.0.proof_table_len
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn proof_table_blake3(&self) -> &B3 {
        self.0.proof_table_blake3()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3StructuralView<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn version(&self) -> u32 {
        self.1.version
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn flags(&self) -> u32 {
        self.1.flags
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_text_off(&self) -> u64 {
        self.1.exec_text_off
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_text_len(&self) -> u64 {
        self.1.exec_text_len
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn payload_off(&self) -> u64 {
        self.1.payload_off
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn payload_len(&self) -> u64 {
        self.1.payload_len
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn total_file_len(&self) -> u64 {
        self.1.total_file_len
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3StructuralView<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn spec_id(&self) -> &B3 {
        &self.1.spec_id
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn contract_id(&self) -> &B3 {
        &self.1.contract_id
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn abi_id(&self) -> &B3 {
        &self.1.abi_id
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn artifact_blake3(&self) -> &B3 {
        &self.1.artifact_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn header_blake3(&self) -> &B3 {
        &self.1.header_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_text_blake3(&self) -> &B3 {
        &self.1.exec_text_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn symtab_slice(&self) -> &'a [u8] {
        self.2 .0[0]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn metadata_slice(&self) -> &'a [u8] {
        self.2 .0[1]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_text_slice(&self) -> &'a [u8] {
        self.2 .0[2]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn payload_slice(&self) -> &'a [u8] {
        self.2 .0[3]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn witness_slice(&self) -> &'a [u8] {
        self.2 .0[4]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn approval_slice(&self) -> &'a [u8] {
        self.2 .0[5]
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> SV<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn proof_table_slice(&self) -> &'a [u8] {
        self.2 .0[6]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_fat_multi_isa(&self) -> B {
        match self.0.layout {
            Lay::FatMultiIsa => true,
            Lay::SingleIsa => false,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn lms_msg(&self, e: B) -> V<u8> {
        {
            let inp = self.lms_signing_inputs_v3();
            let m = vc::lms_msg(&inp, e);
            bytes_to_vec(&m)
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn canonical_lms_signing_message_v3(&self) -> V<u8> {
        self.lms_msg(false)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn canonical_embedded_lms_signing_message_v3(&self) -> V<u8> {
        self.lms_msg(true)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lms_signing_inputs_v3(&self) -> NpkgLmsSigningInputsV3 {
        self.0.lms_inputs(&self.1)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> SV<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn native_exec_image(&self) -> R<Cow<'a, [u8]>> {
        {
            let a = Arch::native().k(K::ExecArchAbsent)?;
            self.exec_image_for_arch(a)
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn exec_image_for_arch(&self, a: Arch) -> R<Cow<'a, [u8]>> {
        {
            let et = self.2 .0[2];
            match vc::exec_for_arch(&Ops, et, self.6.as_slice(), a) {
                Ok(Some(owned)) => Ok(Cow::Owned(owned)),
                Ok(None) => Ok(Cow::Borrowed(et)),
                Err(_) => Err(E::new(K::ExecArchAbsent, a.as_str())),
            }
        }
    }
}
/// ```compile_fail,E0063
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3AdmissionPolicy {
///     base_checkpoint: todo!(), expected_symbol_spec_ids: None,
///     expected_statements: todo!(), limits: todo!(),
/// };
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3AdmissionPolicy {
///     base_checkpoint: todo!(), expected_symbol_spec_ids: None,
///     expected_statements: todo!(), symbol_bindings: None, limits: todo!(),
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub struct NpkgV3AdmissionPolicy<'a> {
    pub base_checkpoint: &'a Bcp,
    pub expected_symbol_spec_ids: O<&'a SymMap<B3>>,
    pub expected_statements: &'a BTreeMap<(String, String), Ast>,
    pub symbol_bindings: &'a BTreeMap<(String, String), Dcb>,
    pub limits: Kl,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> P<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn replay_policy(&self) -> RP<'a> {
        {
            let Self {
                base_checkpoint,
                expected_symbol_spec_ids,
                expected_statements,
                symbol_bindings,
                limits,
            } = *self;
            RP {
                base_checkpoint,
                expected_symbol_spec_ids,
                expected_statements: Some(expected_statements),
                symbol_bindings: Some(symbol_bindings),
                limits,
            }
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn dec_nfat<'a>(pay: &'a [u8]) -> R<V<Fat<'a>>> {
    let h = parse_nfat_header(pay).k(K::StructuralInvalid)?;
    match decode_nfat_entries_with_hdr(pay, h.slice_count, h.dir_end) {
        Ok(v) => Ok(v),
        Err(c) => Err(E::ke(vc::nfat_err(c))),
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct StH;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> vc::StH<'a, String, V<Sym>, V<Fat<'a>>, V<vc::Isa>, Pe<'a>, E> for StH {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn st_parse_base(&self, raw: &'a [u8]) -> R<vc::RawHdr> {
        match parse_npkg_base_header(raw) {
            Ok(h) => Ok(h),
            Err(_) => Err(es()),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn st_decode_symtab(&self, st: &'a [u8], h: &vc::RawHdr, l: Lay) -> R<(V<Sym>, V<vc::Isa>)> {
        {
            match decode_npkg_symtab(st, h, vc::HDR_SZ, l, true) {
                Ok(v) => Ok(v),
                Err(_) => Err(es()),
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn st_sym_meta(&self, y: &V<Sym>, i: U) -> (u32, u32, u32, String) {
        {
            if i < y.len() {
                let s = &y[i];
                (
                    s.exec_offset(),
                    s.size_bytes(),
                    s.stack_bound_bytes(),
                    s.name().to_string(),
                )
            } else {
                (0, 0, 0, String::new())
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn st_decode_nfat(&self, pay: &'a [u8]) -> R<V<Fat<'a>>> {
        dec_nfat(pay)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn st_fat_meta(&self, f: &V<Fat<'a>>, i: U) -> (&'a [u8], u32) {
        {
            if i < f.len() {
                (f[i].payload_slice(), f[i].isa_profile().wire_id())
            } else {
                (&[], 0)
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn st_mk_pe(&self, m: vc::PeMeta<'a>, sn: String, tr: String) -> Pe<'a> {
        Pe(m, sn, tr)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn st_check_nld1(&self, nld1: &[u8]) -> R {
        {
            let _d = decode_binary_delta_export_with_limit(nld1, MAX_DELTA_WIRE_BYTES)
                .k(K::ProofTampered)?;
            Ok(())
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn st_map_kind(&self, k: K) -> E {
        E::ke(k)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_structural_bytes<'a>(raw: &'a [u8]) -> R<SV<'a>> {
    let mut sc = vc::StSc {
        inp: V::new(),
        sb: V::new(),
        isas: V::new(),
        ar: V::new(),
        gs: V::new(),
        trl: V::new(),
        ms: V::new(),
        trs: V::new(),
        _lt: PhantomData,
    };
    let (hm, h, sl, y, f, p, spn) = vc::verify_structural(&Ops, &StH, raw, &mut sc)?;
    Ok(SV(hm, h, CommonNpkgSlices(sl), y, f, p, spn))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct AuthH;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl vc::AuH<Lpk, Lsg, Hpk, Hsg, Vd> for AuthH {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn a_lms<'a>(&self, pk: &'a Lpk, sg: &'a Lsg) -> (&'a vc::LmsPkCore, &'a vc::LmsSigCore) {
        (&pk.0, &sg.0)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn a_hss<'a>(
        &self,
        pk: &'a Hpk,
        sg: &'a Hsg,
    ) -> (
        &'a vc::LmsPkCore,
        &'a vc::LmsSigCore,
        &'a vc::LmsPkCore,
        &'a vc::LmsSigCore,
    ) {
        (
            &pk.top_pk().0,
            &sg.signed_pub_key_sig().0,
            &sg.child_pk().0,
            &sg.msg_sig().0,
        )
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn a_mk_keyless(&self, pin: B) -> Vd {
        if pin {
            Vd::KeylessBlake3Pin
        } else {
            Vd::Unauthenticated
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn a_mk_lms(&self, pk: &Lpk, w: &vc::LmsWit) -> Vd {
        Vd::LmsVerified(lms_vd(pk, w))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn a_mk_hss(&self, pk: &Hpk, sg: &Hsg, w: &vc::LmsWit) -> Vd {
        Vd::HssVerified(hss_vd(pk, sg.child_pk(), w))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn auth_verify(st: &SV<'_>, auth: &A<'_>) -> R<(Vd, Rk, B)> {
    let inp = st.lms_signing_inputs_v3();
    let has_appr = st.approval_slice().len() != 0;
    let res = vc::verify_auth(&AuthH, auth, &inp, has_appr)?;
    Ok(res)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_auth(st: &SV<'_>, auth: &A<'_>) -> R<Vd> {
    let (vd, _rk, _dev) = auth_verify(st, auth)?;
    Ok(vd)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct RepH<'a>(&'a Bcp, NoStdLeanKernel);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl vc::RpH<String, Ast, Rep, E> for RepH<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn r_exec_delta(
        &self,
        dg: vc::PeDigests,
        sn: String,
        tr: String,
        n: &[u8],
        p: &DeltaVerifyPolicy,
        cb: O<&Dcb>,
        rx: &[u8],
    ) -> R<(Rep, B, U, U)> {
        {
            let r = match cb {
                Some(b) => self
                    .1
                    .verify_binary_delta_export_with_code_binding(self.0, n, p, b, rx),
                None => self.1.verify_binary_delta_export(self.0, n, p),
            };
            let r = match r {
                Ok(v) => v,
                Err(e) => return Err(E::ke(vc::map_dr(e.code.as_bytes()))),
            };
            let (m, d, t) = (
                r.meaning_closure_blake3().is_some(),
                r.delta_checked_decls(),
                r.delta_checked_theorems(),
            );
            Ok((Rep(dg, sn, tr, r), m, d, t))
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn r_clone_ast(&self, a: &Ast) -> Ast {
        a.clone_ast()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn r_map_kind(&self, k: K) -> E {
        E::ke(k)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn replay_nld1_witnessed<'a>(
    b: &'a [u8],
    auth: &A<'_>,
    rp: &RP<'_>,
) -> R<(Vw<'a>, VerifiedV3ReplayPlanWitness)> {
    let v = verify_npkg_v3_structural_bytes(b)?;
    let (av, cust, dev) = auth_verify(&v, auth)?;
    let authed = match av {
        Vd::Unauthenticated => false,
        _ => true,
    };
    let is_dev_cust = match cust {
        Rk::DevTestOnly => true,
        _ => false,
    };
    let rh = RepH(rp.base_checkpoint, NoStdLeanKernel::new());
    let (reps, rw) = vc::replay_entries(
        &Ops,
        &rh,
        v.5.as_slice(),
        rp.base_checkpoint.base_decl_names(),
        rp.expected_symbol_spec_ids,
        rp.expected_statements,
        rp.symbol_bindings,
        rp.limits,
        v.3.len(),
        authed,
        is_dev_cust,
        v.version(),
    )?;
    let fl = vc::VwFlags::new(
        authed,
        rp.expected_statements.is_some(),
        rp.symbol_bindings.is_some(),
        cust,
        dev,
    );
    Ok((Vw(v, av, reps, fl), rw))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_and_replay_nld1<'a>(b: &'a [u8], auth: &A<'_>, rp: &RP<'_>) -> R<Vw<'a>> {
    let (vw, _rw) = replay_nld1_witnessed(b, auth, rp)?;
    Ok(vw)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn npkg_v3_auth_is_unauthenticated(auth: &A<'_>) -> B {
    vc::is_unauth(auth)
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3CodeBound<'a> {
    view: NpkgV3SpecVerifiedView<'a>,
    verus_genesis_witnesses: V<Gw>,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3CodeBound<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn view(&self) -> &Vw<'a> {
        &self.view
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verus_genesis_witnesses(&self) -> &[Gw] {
        &self.verus_genesis_witnesses
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Cb<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verus_genesis_witness_count(&self) -> U {
        self.verus_genesis_witnesses.len()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn mint_code_bound_seal_permit(&self) -> R<Sp> {
        let img = self.view.structure().native_exec_image()?;
        let sl = crate::recipe::cow_bytes(&img);
        Ok(Sp {
            exec_len: sl.len(),
            exec_image_blake3: vc::permit_digest(sl),
            provenance: Pv::CodeBoundOnly,
        })
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3Admitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3Admitted<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn code_bound(&self) -> &Cb<'a> {
        &self.code_bound
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3Admitted<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn view(&self) -> &Vw<'a> {
        self.code_bound.view()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verus_genesis_witness_count(&self) -> U {
        self.code_bound.verus_genesis_witness_count()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verus_genesis_witnesses(&self) -> &[Gw] {
        self.code_bound.verus_genesis_witnesses()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3Admitted<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3IntegrityAdmitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3IntegrityAdmitted<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn code_bound(&self) -> &Cb<'a> {
        &self.code_bound
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3IntegrityAdmitted<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn view(&self) -> &Vw<'a> {
        self.code_bound.view()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verus_genesis_witness_count(&self) -> U {
        self.code_bound.verus_genesis_witness_count()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgV3IntegrityAdmitted<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn semantics_class(&self) -> SemCls {
        SemCls::IntegrityByteBindingOnly
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct SealPermit {
    exec_len: usize,
    exec_image_blake3: [u8; 32],
    provenance: SealPermitProvenance,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Sp {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_len(&self) -> U {
        self.exec_len
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_image_blake3(&self) -> &B3 {
        &self.exec_image_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn provenance(&self) -> Pv {
        self.provenance
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Sp {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_admitted(&self) -> B {
        matches!(self.provenance, Pv::Admitted)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_integrity_admitted(&self) -> B {
        matches!(self.provenance, Pv::IntegrityBindingOnly)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn matches_staged_bytes(&self, code: &[u8]) -> B {
        {
            let Self {
                exec_len,
                exec_image_blake3,
                provenance: _,
            } = self;
            vc::permit_match(*exec_len, exec_image_blake3, code)
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn fin_cb<'a>(cb: Cb<'a>, p: &P<'_>, m: Pm) -> R<Cb<'a>> {
    let (v, s) = (&cb.view, cb.view.structure());
    let _aw = v.3.fin_admit(
        s.version(),
        m,
        s.native_exec_image().is_ok(),
        s.3.len(),
        p.expected_statements.len(),
        p.symbol_bindings.len(),
        v.2.len(),
        cb.verus_genesis_witnesses.len(),
    )?;
    Ok(cb)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_and_replay_code_bound<'a>(
    b: &'a [u8],
    a: &A<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3CodeBound<'a>, NpkgV3Error> {
    let rp = policy.replay_policy();
    let (view, rw) = replay_nld1_witnessed(b, a, &rp)?;
    let s = view.structure();
    let pw = view.3.check_pol(
        s.version(),
        Pm::CodeBound,
        s.native_exec_image().is_ok(),
        s.3.len(),
        policy.expected_statements.len(),
        policy.symbol_bindings.len(),
        view.2.len(),
    )?;
    let (wits, _w) = vc::bind_genesis(
        &Ops,
        b,
        s.5.as_slice(),
        view.2.as_slice(),
        policy.symbol_bindings,
        &pw,
        &rw,
        s.3.len(),
    )?;
    Ok(Cb {
        view,
        verus_genesis_witnesses: wits,
    })
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ast_has_code_non_empty(root: &Ast) -> B {
    let mut st: V<&Ast> = V::new();
    st.push(root);
    let mut fuel: U = U::MAX;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
    while fuel > 0 {
        let n = match st.pop() {
            Some(x) => x,
            None => return false,
        };
        fuel = fuel - 1;
        match n {
            Ast::Const(nm) | Ast::ConstLevels(nm, _) => {
                if vc::is_cne(nm.as_str().as_bytes(), false) {
                    return true;
                }
            }
            Ast::App(f, a) => {
                st.push(a);
                st.push(f);
            }
            Ast::Lam { ty, body } => {
                st.push(body);
                st.push(ty);
            }
            Ast::ForallE { ty, body } => {
                st.push(body);
                st.push(ty);
            }
            Ast::LetE { ty, val, body } => {
                st.push(body);
                st.push(val);
                st.push(ty);
            }
            Ast::Proj {
                type_name,
                idx: _,
                struct_expr,
            } => {
                st.push(struct_expr);
                if vc::is_cne(type_name.as_str().as_bytes(), true) {
                    return true;
                }
            }
            Ast::BVar(_) | Ast::Sort(_) | Ast::NatVal(_) | Ast::StrVal(_) => {}
        }
    }
    false
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn any_stmt_has_code_non_empty<'a, I: Iterator<Item = &'a Ast>>(it: &mut I, mut rem: U) -> B {
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
    while rem > 0 {
        match next_item(it) {
            Some(s) => {
                if ast_has_code_non_empty(s) {
                    return true;
                }
                rem = rem - 1;
            }
            None => return false,
        }
    }
    false
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn any_binding_is_bytearray_ref<'a, I: Iterator<Item = &'a Dcb>>(it: &mut I, mut rem: U) -> B {
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
    while rem > 0 {
        match next_item(it) {
            Some(b) => {
                if matches!(b.code_layout, ByteListLayout::Blake3ByteArrayRef) {
                    return true;
                }
                rem = rem - 1;
            }
            None => return false,
        }
    }
    false
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_and_admit<'a>(
    b: &'a [u8],
    a: &A<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3Admitted<'a>, NpkgV3Error> {
    let mut vals = policy.expected_statements.values();
    let hi = any_stmt_has_code_non_empty(&mut vals, policy.expected_statements.len());
    let mut bvals = policy.symbol_bindings.values();
    let has_bref = any_binding_is_bytearray_ref(&mut bvals, policy.symbol_bindings.len());
    vc::pre_admit(npkg_v3_auth_is_unauthenticated(a), hi || has_bref, true)?;
    let cb = verify_npkg_v3_and_replay_code_bound(b, a, policy)?;
    Ok(NpkgV3Admitted {
        code_bound: fin_cb(cb, policy, Pm::FullIsaAdmit)?,
    })
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_and_admit_integrity_only<'a>(
    b: &'a [u8],
    a: &A<'_>,
    policy: &P<'_>,
) -> R<NpkgV3IntegrityAdmitted<'a>> {
    vc::pre_admit(npkg_v3_auth_is_unauthenticated(a), false, false)?;
    let cb = verify_npkg_v3_and_replay_code_bound(b, a, policy)?;
    Ok(NpkgV3IntegrityAdmitted {
        code_bound: fin_cb(cb, policy, Pm::IntegrityOnlyAdmit)?,
    })
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn seal_slot_with_verified_permit(s: WxSlot, p: &Sp, c: &[u8], a: Pv) -> Result<WxSlot, WxErr> {
    wx_seal_rx_after_verify(s, vc::prov_ok(p.provenance, a), p.matches_staged_bytes(c))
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wx_seal_rx_with_permit(
    s: WxSlot,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<WxSlot, WxErr> {
    seal_slot_with_verified_permit(s, permit, staged_code, Pv::Admitted)
}
type WxR = Result<WxSlot, WxErr>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wx_seal_rx_with_code_bound_permit(s: WxSlot, p: &Sp, c: &[u8]) -> WxR {
    let pv = Pv::CodeBoundOnly;
    seal_slot_with_verified_permit(s, p, c, pv)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wx_seal_rx_with_integrity_permit(s: WxSlot, p: &Sp, c: &[u8]) -> WxR {
    seal_slot_with_verified_permit(s, p, c, Pv::IntegrityBindingOnly)
}
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let c: &NpkgV3CodeBound<'_> = todo!();
/// let _ = wx_seal_rx_for_admitted(todo!(), c, &[]);
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wx_seal_rx_for_admitted(
    s: WxSlot,
    admitted: &NpkgV3Admitted<'_>,
    staged_code: &[u8],
) -> Result<WxSlot, WxErr> {
    let p = match admitted.mint_seal_permit() {
        Ok(p) => p,
        Err(_) => return Err(WxErr::BytesHashMismatch),
    };
    wx_seal_rx_with_permit(s, &p, staged_code)
}
/// ```compile_fail,E0308
/// use noble_verify_core::{npkg_v3_core::*, ports::*};
/// let m: &mut SimulatedWxMemoryPort = todo!();
/// let _ = stage_and_seal_exec_port_with_permit(m, &b""[..], &[]);
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn stage_and_seal_exec_port_with_permit<M: ExecMemoryPort>(
    m: &mut M,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<SealedExecRegion, ExecMemoryError> {
    let ea = K::Unauthenticated.code();
    let w = vc::seal_plan(permit.exec_len, &permit.exec_image_blake3, staged_code).ek(ea)?;
    let r = m.alloc_rw_pages(w.exec_len())?;
    m.write_code(r, 0, staged_code)?;
    let se = m.seal_rx_and_flush(r)?;
    vc::sealed_ok(&w, se.byte_len(), &se.code_blake3()).ek(ea)?;
    Ok(se)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_structural_only_unadmitted<'a>(
    b: &'a [u8],
    auth: &A<'_>,
    cp: &Bcp,
    limits: Kl,
) -> R<Vw<'a>> {
    verify_npkg_v3_and_replay_nld1(b, auth, &RP::unadmitted(cp, limits))
}
#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn spec_prov_is_admitted(p: Pv) -> bool {
        match p {
            Pv::Admitted => true,
            Pv::IntegrityBindingOnly => false,
            Pv::CodeBoundOnly => false,
        }
    }
    pub open spec fn spec_prov_is_integrity(p: Pv) -> bool {
        match p {
            Pv::IntegrityBindingOnly => true,
            Pv::Admitted => false,
            Pv::CodeBoundOnly => false,
        }
    }
    pub open spec fn spec_prov_is_code_bound(p: Pv) -> bool {
        match p {
            Pv::CodeBoundOnly => true,
            Pv::Admitted => false,
            Pv::IntegrityBindingOnly => false,
        }
    }
    pub proof fn lemma_prov_admitted_excludes_integrity(p: Pv)
        requires
            spec_prov_is_admitted(p),
        ensures
            !spec_prov_is_integrity(p) && !spec_prov_is_code_bound(p),
    {
    }
    pub proof fn lemma_prov_integrity_excludes_admitted(p: Pv)
        requires
            spec_prov_is_integrity(p),
        ensures
            !spec_prov_is_admitted(p) && !spec_prov_is_code_bound(p),
    {
    }
    pub proof fn lemma_prov_code_bound_neither(p: Pv)
        requires
            spec_prov_is_code_bound(p),
        ensures
            !spec_prov_is_admitted(p) && !spec_prov_is_integrity(p),
    {
    }
    pub proof fn lemma_prov_partition(p: Pv)
        ensures
            spec_prov_is_admitted(p) || spec_prov_is_integrity(p) || spec_prov_is_code_bound(p),
    {
    }
    pub proof fn lemma_prov_pairwise_disjoint(p: Pv)
        ensures
            !(spec_prov_is_admitted(p) && spec_prov_is_integrity(p)),
            !(spec_prov_is_admitted(p) && spec_prov_is_code_bound(p)),
            !(spec_prov_is_integrity(p) && spec_prov_is_code_bound(p)),
    {
    }
    pub proof fn lemma_sem_cls_distinct()
        ensures
            SemCls::IsaRefinement != SemCls::IntegrityByteBindingOnly,
    {
    }
    pub proof fn lemma_sem_cls_exhaustive(c: SemCls)
        ensures
            c == SemCls::IsaRefinement || c == SemCls::IntegrityByteBindingOnly,
    {
    }
    pub proof fn lemma_admitted_neq_code_bound()
        ensures
            Pv::Admitted != Pv::CodeBoundOnly,
    {
    }
    pub proof fn lemma_admitted_neq_integrity()
        ensures
            Pv::Admitted != Pv::IntegrityBindingOnly,
    {
    }
    pub proof fn lemma_integrity_neq_code_bound()
        ensures
            Pv::IntegrityBindingOnly != Pv::CodeBoundOnly,
    {
    }
}
