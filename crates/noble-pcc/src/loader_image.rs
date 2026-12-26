use crate::pqc_lms::*;
pub use crate::pqc_lms::{UntrustedLmsDossierApproval, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND};
use noble_pcc_elf_core::elf64_loader::{parse_elf64_header, PtLoadEntry};
use noble_pcc_elf_core::tcb_parsers::toolchain_loader_core::{
    self as tlc, LoaderElfMode as M, ToolchainLoaderError as Tle,
};
use serde::Serialize;
use std::marker::PhantomData;
pub use tlc::loader_consts::*;
crate::define_string_error!(LoaderImageError);
type R<T = ()> = Result<T, E>;
ta!(
    S = String,
    B3 = [u8; 32],
    E = LoaderImageError,
    Vda = VerifiedLmsDossierApproval
);
impl From<Tle> for E {
    fn from(e: Tle) -> Self {
        Self::new(e.code(), e.code())
    }
}
impl From<LmsError> for E {
    fn from(e: LmsError) -> Self {
        Self::new(e.code, e.message)
    }
}
/// ```compile_fail,E0451
/// use noble_pcc::{loader_image::VerifiedLmsDossierApproval as V, pqc_lms::VerifiedLmsSignature};
/// fn f(lms_signature: VerifiedLmsSignature) -> V { let s = String::new; V { dossier_blake3: s(),
///     spec_id: s(), contract_id: s(), abi_id: s(), approved_by: s(), approved_at_utc: s(),
///     signature_kind: s(), lms_signature } }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedLmsDossierApproval {
    dossier_blake3: String,
    spec_id: S,
    contract_id: S,
    abi_id: S,
    approved_by: S,
    approved_at_utc: S,
    signature_kind: S,
    lms_signature: VerifiedLmsSignature,
}
impl Vda {
    getters!(
        str [dossier_blake3, spec_id, contract_id, abi_id, approved_by, approved_at_utc, signature_kind];
        ref lms_signature: VerifiedLmsSignature;
    );
}
pub fn verify_lms_signed_dossier_approval(
    a: &UntrustedLmsDossierApproval,
    pk: &LmsPublicKey,
    ed: B3,
    es: B3,
    ec: B3,
    ea: B3,
) -> R<Vda> {
    let UntrustedLmsDossierApproval {
        schema: sc,
        dossier_blake3: db,
        spec_id: si,
        contract_id: ci,
        abi_id: ai,
        approved_by: by,
        approved_at_utc: at,
        signature_kind: sk,
        lms_signature_hex: sh,
    } = a;
    let fs = [sc, sk, by, at, db, si, ci, ai].map(S::as_bytes);
    let w = tlc::verify_dossier_approval_policy(fs, &[ed, es, ec, ea])?;
    let [d, s, c, ab] = w.digests();
    let msg = canonical_approval_signing_message(d, s, c, ab, by, at)?;
    let lms_signature = verify_lms_signature(pk, &LmsSignature::from_hex(sh)?, &msg)?;
    let [dossier_blake3, spec_id, contract_id, abi_id] = [d, s, c, ab].map(|x| encode_hex(x));
    Ok(Vda {
        dossier_blake3,
        spec_id,
        contract_id,
        abi_id,
        approved_by: by.into(),
        approved_at_utc: at.into(),
        signature_kind: sk.into(),
        lms_signature,
    })
}
macro_rules! mode {
    ($n:ident) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct $n;
        impl LoaderImage<$n> {
            pub fn from_bytes(b: Vec<u8>, g: u64) -> R<Self> {
                Self::load(b, g, M::$n)
            }
        }
    };
}
mode!(StaticPvh);
mode!(DynamicCarrier);
/// ```compile_fail,E0451
/// use noble_pcc::loader_image::{LoaderImage as L, StaticPvh}; fn f() -> L<StaticPvh> {
///     L { bytes: vec![], image_blake3: [0; 32], image_generation: 0, pt_loads: vec![],
///         _mode: std::marker::PhantomData } }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoaderImage<Mode> {
    bytes: Vec<u8>,
    image_blake3: [u8; 32],
    image_generation: u64,
    pt_loads: Vec<PtLoadEntry>,
    _mode: PhantomData<Mode>,
}
/// ```compile_fail,E0451
/// use noble_pcc::loader_image::RxRange as R; fn f() -> R { R { image_blake3: [0; 32],
///     image_generation: 0, vaddr: 0, file_offset: 0, len: 0, range_blake3: [0; 32] } }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RxRange {
    image_blake3: [u8; 32],
    image_generation: u64,
    vaddr: u64,
    file_offset: u64,
    len: u64,
    range_blake3: [u8; 32],
}
impl RxRange {
    getters!(copy [image_blake3, range_blake3]: B3; copy [image_generation, vaddr, file_offset, len]: u64;);
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}
impl<Mode> LoaderImage<Mode> {
    fn load(bytes: Vec<u8>, image_generation: u64, mode: M) -> R<Self> {
        let h = parse_elf64_header(&bytes).map_err(tlc::map_loader_elf_core_error)?;
        let mut pt_loads = vec![tlc::ZERO_PT_LOAD; h.e_phnum as usize];
        let n = tlc::load_pt_loads(&bytes, mode, &mut pt_loads)?;
        pt_loads.truncate(n);
        Ok(Self {
            image_blake3: blake3::hash(&bytes).into(),
            bytes,
            image_generation,
            pt_loads,
            _mode: PhantomData,
        })
    }
    getters!(slice bytes: u8; copy image_blake3: B3; copy image_generation: u64; slice pt_loads: PtLoadEntry;);
    pub fn rx_slice(&self, r: &RxRange) -> R<&[u8]> {
        let g = self.image_generation;
        let m = (g, r.image_generation, r.file_offset, r.len);
        let (s, e) = tlc::check_rx_slice(&self.image_blake3, &r.image_blake3, m, self.bytes.len())?;
        Ok(&self.bytes[s..e])
    }
    pub fn rx_range(&self, vaddr: u64, len: u64) -> R<RxRange> {
        let w = tlc::verify_loader_rx_range(&self.pt_loads, self.bytes.len(), vaddr, len)?;
        Ok(RxRange {
            image_blake3: self.image_blake3,
            image_generation: self.image_generation,
            vaddr: w.vaddr(),
            file_offset: w.file_offset(),
            len: w.len(),
            range_blake3: blake3::hash(&self.bytes[w.slice_start()..w.slice_end()]).into(),
        })
    }
}
