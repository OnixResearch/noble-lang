use crate::pqc_lms::*;
pub use crate::pqc_lms::{UntrustedLmsDossierApproval, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND};
use alloc::{borrow::ToOwned, string::String, vec, vec::Vec};
use core::{fmt, marker::PhantomData};
use noble_pcc_elf_core::{
    blake3_core::blake3_hash_256,
    elf64_loader::{parse_elf64_header, PtLoadEntry},
    tcb_parsers::toolchain_loader_core::{
        self as tlc, LoaderElfMode as M, ToolchainLoaderError as Tle,
    },
};
use noble_verify_core::ports::JsonWriter;
pub use tlc::loader_consts::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type B3 = [u8; 32];

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoaderImageError {
    pub code: String,
    pub message: String,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl LoaderImageError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(code: &'static str, msg: impl Into<String>) -> Self {
        Self {
            code: code.to_owned(),
            message: msg.into(),
        }
    }
}

impl fmt::Display for LoaderImageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for LoaderImageError {}

type R<T = ()> = Result<T, LoaderImageError>;

#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<Tle> for LoaderImageError {
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(_v: Tle) -> Self { vstd::prelude::arbitrary() }
}
impl vstd::std_specs::convert::FromSpecImpl<LmsError> for LoaderImageError {
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(_v: LmsError) -> Self { vstd::prelude::arbitrary() }
}
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<Tle> for LoaderImageError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: Tle) -> Self {
        Self::new(e.code(), e.code().to_owned())
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<LmsError> for LoaderImageError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedLmsDossierApproval {
    dossier_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    approved_by: String,
    approved_at_utc: String,
    signature_kind: String,
    lms_signature: VerifiedLmsSignature,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedLmsDossierApproval {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn dossier_blake3(&self) -> &str {
        self.dossier_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn spec_id(&self) -> &str {
        self.spec_id.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn contract_id(&self) -> &str {
        self.contract_id.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn abi_id(&self) -> &str {
        self.abi_id.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn approved_by(&self) -> &str {
        self.approved_by.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn approved_at_utc(&self) -> &str {
        self.approved_at_utc.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn signature_kind(&self) -> &str {
        self.signature_kind.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lms_signature(&self) -> &VerifiedLmsSignature {
        &self.lms_signature
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json_fields(&self, w: &mut JsonWriter) {
        w.field_str("dossier_blake3", self.dossier_blake3.as_str());
        w.field_str("spec_id", self.spec_id.as_str());
        w.field_str("contract_id", self.contract_id.as_str());
        w.field_str("abi_id", self.abi_id.as_str());
        w.field_str("approved_by", self.approved_by.as_str());
        w.field_str("approved_at_utc", self.approved_at_utc.as_str());
        w.field_str("signature_kind", self.signature_kind.as_str());
        self.lms_signature.write_json_field("lms_signature", w);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json_field(&self, key: &str, w: &mut JsonWriter) {
        w.field_begin_obj(key);
        self.write_json_fields(w);
        w.end_obj();
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string(&self) -> String {
        let mut w = JsonWriter::new(false);
        w.begin_obj();
        self.write_json_fields(&mut w);
        w.end_obj();
        w.finish()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_lms_signed_dossier_approval(
    a: &UntrustedLmsDossierApproval,
    pk: &LmsPublicKey,
    ed: B3,
    es: B3,
    ec: B3,
    ea: B3,
) -> R<VerifiedLmsDossierApproval> {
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
    let fs: [&[u8]; 8] = [
        sc.as_str().as_bytes(),
        sk.as_str().as_bytes(),
        by.as_str().as_bytes(),
        at.as_str().as_bytes(),
        db.as_str().as_bytes(),
        si.as_str().as_bytes(),
        ci.as_str().as_bytes(),
        ai.as_str().as_bytes(),
    ];
    let exp = [ed, es, ec, ea];
    let w = tlc::verify_dossier_approval_policy(fs, &exp)?;
    let digs = w.digests();
    let msg = canonical_approval_signing_message(
        digs[0],
        digs[1],
        digs[2],
        digs[3],
        by.as_str(),
        at.as_str(),
    )?;
    let sig = LmsSignature::from_hex(sh.as_str())?;
    let lms_signature = verify_lms_signature(pk, &sig, msg.as_slice())?;
    Ok(VerifiedLmsDossierApproval {
        dossier_blake3: encode_hex(digs[0]),
        spec_id: encode_hex(digs[1]),
        contract_id: encode_hex(digs[2]),
        abi_id: encode_hex(digs[3]),
        approved_by: by.clone(),
        approved_at_utc: at.clone(),
        signature_kind: sk.clone(),
        lms_signature,
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StaticPvh;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl LoaderImage<StaticPvh> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_bytes(b: Vec<u8>, g: u64) -> R<Self> {
        Self::load(b, g, M::StaticPvh)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DynamicCarrier;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl LoaderImage<DynamicCarrier> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_bytes(b: Vec<u8>, g: u64) -> R<Self> {
        Self::load(b, g, M::DynamicCarrier)
    }
}

/// ```compile_fail,E0451
/// use noble_pcc::loader_image::{LoaderImage as L, StaticPvh}; fn f() -> L<StaticPvh> {
///     L { bytes: vec![], image_blake3: [0; 32], image_generation: 0, pt_loads: vec![],
///         _mode: std::marker::PhantomData } }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct LoaderImage<Mode> {
    bytes: Vec<u8>,
    image_blake3: [u8; 32],
    image_generation: u64,
    pt_loads: Vec<PtLoadEntry>,
    _mode: PhantomData<Mode>,
}

impl<Mode> Clone for LoaderImage<Mode> {
    fn clone(&self) -> Self {
        Self {
            bytes: self.bytes.clone(),
            image_blake3: self.image_blake3,
            image_generation: self.image_generation,
            pt_loads: self.pt_loads.clone(),
            _mode: PhantomData,
        }
    }
}

/// ```compile_fail,E0451
/// use noble_pcc::loader_image::RxRange as R; fn f() -> R { R { image_blake3: [0; 32],
///     image_generation: 0, vaddr: 0, file_offset: 0, len: 0, range_blake3: [0; 32] } }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RxRange {
    image_blake3: [u8; 32],
    image_generation: u64,
    vaddr: u64,
    file_offset: u64,
    len: u64,
    range_blake3: [u8; 32],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl RxRange {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn image_blake3(&self) -> B3 {
        self.image_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn range_blake3(&self) -> B3 {
        self.range_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn image_generation(&self) -> u64 {
        self.image_generation
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn vaddr(&self) -> u64 {
        self.vaddr
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn file_offset(&self) -> u64 {
        self.file_offset
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn len(&self) -> u64 {
        self.len
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<Mode> LoaderImage<Mode> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn load(bytes: Vec<u8>, image_generation: u64, mode: M) -> R<Self> {
        let h = match parse_elf64_header(bytes.as_slice()) {
            Ok(v) => v,
            Err(e) => return Err(tlc::map_loader_elf_core_error(e).into()),
        };
        let mut pt_loads = vec![tlc::ZERO_PT_LOAD; h.e_phnum as usize];
        let n = tlc::load_pt_loads(bytes.as_slice(), mode, pt_loads.as_mut_slice())?;
        pt_loads.truncate(n);
        let image_blake3 = blake3_hash_256(bytes.as_slice());
        Ok(Self {
            image_blake3,
            bytes,
            image_generation,
            pt_loads,
            _mode: PhantomData,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn image_blake3(&self) -> B3 {
        self.image_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn image_generation(&self) -> u64 {
        self.image_generation
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn pt_loads(&self) -> &[PtLoadEntry] {
        self.pt_loads.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn rx_slice(&self, r: &RxRange) -> R<&[u8]> {
        let m = (
            self.image_generation,
            r.image_generation,
            r.file_offset,
            r.len,
        );
        let (s, e) = tlc::check_rx_slice(&self.image_blake3, &r.image_blake3, m, self.bytes.len())?;
        if s > e || e > self.bytes.len() {
            return Err(LoaderImageError::new("E_LOADER_RANGE_OOB", "oob"));
        }
        Ok(&self.bytes.as_slice()[s..e])
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn rx_range(&self, vaddr: u64, len: u64) -> R<RxRange> {
        let w =
            tlc::verify_loader_rx_range(self.pt_loads.as_slice(), self.bytes.len(), vaddr, len)?;
        let s = w.slice_start();
        let e = w.slice_end();
        if s > e || e > self.bytes.len() {
            return Err(LoaderImageError::new("E_LOADER_RANGE_OOB", "oob"));
        }
        let range_blake3 = blake3_hash_256(&self.bytes.as_slice()[s..e]);
        Ok(RxRange {
            image_blake3: self.image_blake3,
            image_generation: self.image_generation,
            vaddr: w.vaddr(),
            file_offset: w.file_offset(),
            len: w.len(),
            range_blake3,
        })
    }
}
