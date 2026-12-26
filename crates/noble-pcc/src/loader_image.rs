pub use crate::pqc_lms::{UntrustedLmsDossierApproval, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND};
use crate::{pqc_lms::*, release::check::decode_hex_32};
use noble_pcc_elf_core::elf64_loader::*;
use serde::Serialize;
use std::marker::PhantomData;
macro_rules! lcodes { ($($a:ident = $c:ident),+) => { $(pub const $c: SS = stringify!($c); const $a: SS = $c;)+ }; }
lcodes!(
    EEH = E_LOADER_ELF_HEADER,
    EEX = E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC,
    EPH = E_LOADER_PHDR_PARSE,
    EGE = E_LOADER_PT_LOAD_GEOMETRY,
    EPV = E_LOADER_PVH_PHYSICAL_PLACEMENT,
    EDY = E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH,
    EEM = E_LOADER_EMPTY_RANGE,
    ENC = E_LOADER_RANGE_NOT_CONTAINED,
    EFM = E_LOADER_RANGE_FLAGS_MISMATCH,
    ENF = E_LOADER_NON_FILE_BACKED_RX,
    EIM = E_LOADER_IMAGE_MISMATCH,
    EPA = E_PROFILE_DOSSIER_APPROVAL_INVALID
);
pub const LMS_DOSSIER_APPROVAL_SCHEMA: SS = "noble-spec-dossier-lms-approval/v1";
crate::define_string_error!(LoaderImageError);
type S = String;
type SS = &'static str;
type B3 = [u8; 32];
type Le = LoaderImageError;
type LRes<T = ()> = Result<T, Le>;
type Ld = PtLoadEntry;
type Vda = VerifiedLmsDossierApproval;
fn le(c: SS, m: impl Into<S>) -> Le {
    Le::new(c, m)
}
fn ok_l(ok: bool, c: SS) -> LRes {
    ensure_err!(ok, le(c, c));
    Ok(())
}
fn req<T>(o: Option<T>, c: SS) -> LRes<T> {
    o.ok_or_else(|| le(c, c))
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::{loader_image::VerifiedLmsDossierApproval, pqc_lms::VerifiedLmsSignature}; fn forge(lms_signature: VerifiedLmsSignature) -> VerifiedLmsDossierApproval { VerifiedLmsDossierApproval { dossier_blake3: String::new(), spec_id: String::new(), contract_id: String::new(), abi_id: String::new(), approved_by: String::new(), approved_at_utc: String::new(), signature_kind: String::new(), lms_signature } }\n```"]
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
        str dossier_blake3: &str; str spec_id: &str; str contract_id: &str; str abi_id: &str;
        str approved_by: &str; str approved_at_utc: &str; str signature_kind: &str;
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
) -> LRes<Vda> {
    let UntrustedLmsDossierApproval {
        ref schema,
        ref dossier_blake3,
        ref spec_id,
        ref contract_id,
        ref abi_id,
        ref approved_by,
        ref approved_at_utc,
        ref signature_kind,
        ref lms_signature_hex,
    } = *a;
    let lmse = |e: LmsError| le(e.code, e.message);
    ok_l(
        schema == LMS_DOSSIER_APPROVAL_SCHEMA
            && signature_kind == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND
            && !approved_by.trim().is_empty()
            && !approved_at_utc.trim().is_empty(),
        EPA,
    )?;
    let pin = |raw: &str, exp: B3| -> LRes<B3> {
        let p = decode_hex_32(raw, "h").map_err(|e| le(EPA, e.message))?;
        ok_l(p == exp, EPA)?;
        Ok(p)
    };
    let (pd, ps, pc, pa) = (
        pin(dossier_blake3, ed)?,
        pin(spec_id, es)?,
        pin(contract_id, ec)?,
        pin(abi_id, ea)?,
    );
    let sig = LmsSignature::from_hex(lms_signature_hex).map_err(lmse)?;
    let msg = canonical_approval_signing_message(&pd, &ps, &pc, &pa, approved_by, approved_at_utc)
        .map_err(lmse)?;
    let lms_signature = verify_lms_signature(pk, &sig, &msg).map_err(lmse)?;
    let [dossier_blake3, spec_id, contract_id, abi_id] =
        [&pd, &ps, &pc, &pa].map(|x| encode_hex(x));
    Ok(Vda {
        dossier_blake3,
        spec_id,
        contract_id,
        abi_id,
        approved_by: approved_by.clone(),
        approved_at_utc: approved_at_utc.clone(),
        signature_kind: signature_kind.clone(),
        lms_signature,
    })
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StaticPvh;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DynamicCarrier;
#[derive(Clone, Debug, PartialEq, Eq)]
#[doc = "```compile_fail,E0451\nuse std::marker::PhantomData; use noble_pcc::loader_image::{LoaderImage, StaticPvh}; fn forge() -> LoaderImage<StaticPvh> { LoaderImage { bytes: Vec::new(), image_blake3: [0u8; 32], image_generation: 0, pt_loads: Vec::new(), _mode: PhantomData } }\n```"]
pub struct LoaderImage<Mode> {
    bytes: Vec<u8>,
    image_blake3: [u8; 32],
    image_generation: u64,
    pt_loads: Vec<PtLoadEntry>,
    _mode: PhantomData<Mode>,
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::loader_image::RxRange; fn forge() -> RxRange { RxRange { image_blake3: [0u8; 32], image_generation: 0, vaddr: 0, file_offset: 0, len: 0, range_blake3: [0u8; 32] } }\n```"]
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
    getters!(
        copy image_blake3: B3; copy image_generation: u64; copy vaddr: u64;
        copy file_offset: u64; copy len: u64; copy range_blake3: B3;
    );
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}
fn map_elf_err(e: ElfCoreError) -> Le {
    use ElfCoreError as E;
    le(
        match e {
            E::StaticPvhRequiresEtExec => EEX,
            E::ForbiddenDynamicPhdr | E::ForbiddenRelocOrDynamicShdr => EDY,
            E::PhdrTableOutOfBounds => EPH,
            E::TruncatedHeader
            | E::BadMagic
            | E::BadClass
            | E::BadEndian
            | E::BadVersion
            | E::BadMachine
            | E::BadEhsize
            | E::BadPhentsize
            | E::ExtendedPhnum
            | E::BadElfType
            | E::ShdrTableOutOfBounds => EEH,
            _ => EGE,
        },
        format!("{e:?}"),
    )
}
fn parse_phdrs(b: &[u8], sp: bool) -> LRes<Vec<Ld>> {
    let hdr = parse_elf64_header(b).map_err(|e| le(EEH, format!("{e:?}")))?;
    if sp {
        validate_static_pvh_phdr_and_shdr(b, &hdr).map_err(map_elf_err)?;
    }
    let mut pt = Vec::with_capacity(usize::from(hdr.e_phnum));
    for i in 0..usize::from(hdr.e_phnum) {
        let o = req(
            (hdr.e_phoff as usize).checked_add(i.saturating_mul(usize::from(ELF64_PHENTSIZE))),
            EPH,
        )?;
        let (t, f) = (
            req(read_u32_le(b, o), EPH)?,
            req(read_u32_le(b, o + 4), EPH)?,
        );
        if !sp && t == PT_GNU_STACK && (f & PF_X) != 0 {
            return Err(le(EGE, "PT_GNU_STACK"));
        }
        if t == PT_LOAD {
            let q = |d| req(read_u64_le(b, o + d), EPH);
            pt.push(Ld {
                p_flags: f,
                p_offset: q(8)?,
                p_vaddr: q(16)?,
                p_paddr: q(24)?,
                p_filesz: q(32)?,
                p_memsz: q(40)?,
            });
        }
    }
    if !sp {
        validate_dynamic_carrier_header_and_pt_loads(&hdr, &pt).map_err(map_elf_err)?;
    }
    validate_pt_load_geometry(&pt, b.len() as u64).map_err(|e| le(EGE, format!("{e:?}")))?;
    Ok(pt)
}
impl LoaderImage<StaticPvh> {
    pub fn from_bytes(bytes: Vec<u8>, gen: u64) -> LRes<Self> {
        let pt = parse_phdrs(&bytes, true)?;
        validate_pvh_physical_placement(&pt).map_err(|e| le(EPV, format!("{e:?}")))?;
        Ok(Self::finish(bytes, gen, pt))
    }
}
impl LoaderImage<DynamicCarrier> {
    pub fn from_bytes(bytes: Vec<u8>, gen: u64) -> LRes<Self> {
        let pt = parse_phdrs(&bytes, false)?;
        Ok(Self::finish(bytes, gen, pt))
    }
}
impl<Mode> LoaderImage<Mode> {
    fn finish(bytes: Vec<u8>, image_generation: u64, pt_loads: Vec<Ld>) -> Self {
        Self {
            image_blake3: *blake3::hash(&bytes).as_bytes(),
            bytes,
            image_generation,
            pt_loads,
            _mode: PhantomData,
        }
    }
    getters!(slice bytes: u8; copy image_blake3: B3; copy image_generation: u64; slice pt_loads: Ld;);
    fn slice(&self, off: u64, len: u64) -> LRes<&[u8]> {
        let (s, l) = (
            req(usize::try_from(off).ok(), ENF)?,
            req(usize::try_from(len).ok(), ENF)?,
        );
        req(self.bytes.get(s..req(s.checked_add(l), ENF)?), ENF)
    }
    pub fn rx_slice(&self, r: &RxRange) -> LRes<&[u8]> {
        ok_l(
            r.image_blake3 == self.image_blake3 && r.image_generation == self.image_generation,
            EIM,
        )?;
        self.slice(r.file_offset, r.len)
    }
    pub fn rx_range(&self, vaddr: u64, len: u64) -> LRes<RxRange> {
        ok_l(len != 0, EEM)?;
        let idx = find_containing_pt_load(&self.pt_loads, vaddr, len, PF_R | PF_X, PF_W).map_err(
            |e| {
                le(
                    if matches!(e, ElfCoreError::SegmentFlagsMismatch) {
                        EFM
                    } else {
                        ENC
                    },
                    format!("{e:?}"),
                )
            },
        )?;
        let seg = &self.pt_loads[idx];
        let d = vaddr.saturating_sub(seg.p_vaddr);
        ok_l(d.checked_add(len).is_some_and(|e| e <= seg.p_filesz), ENF)?;
        let file_offset = req(seg.p_offset.checked_add(d), ENF)?;
        Ok(RxRange {
            image_blake3: self.image_blake3,
            image_generation: self.image_generation,
            vaddr,
            file_offset,
            len,
            range_blake3: *blake3::hash(self.slice(file_offset, len)?).as_bytes(),
        })
    }
}
