#![forbid(unsafe_code)]
use crate::{pqc_lms::*, recipe::*};
use noble_pcc_elf_core::tcb_parsers::npkg_res_cli_core as nrc;
pub use nrc::npkg_api::*;
pub(crate) use nrc::RawNpkgBaseHeader;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl crate::recipe::ErrorKindCode for NpkgCoreErrorKind {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn kind_code(self) -> &'static str {
        self.code()
    }
}
pub type NpkgCoreError = crate::recipe::KindError<NpkgCoreErrorKind>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
trait _Ek<T>: crate::recipe::ToEk<T> + Sized {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn k(self, k: NpkgCoreErrorKind) -> Result<T, NpkgCoreError> {
        self.ek(k)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T, I: crate::recipe::ToEk<T>> _Ek<T> for I {}
use {
    HssPublicKey as Hpk, HssSignature as Hsg, LmsPublicKey as Pk, LmsSignature as Sg,
    NpkgAuthVerdict as Verd, NpkgContainerFormat as Fmt, NpkgContainerView as Cv,
    NpkgCoreError as Nce, NpkgCoreErrorKind as K, NpkgCoreIsaProfile as Isa, NpkgElfKind as Ek,
    NpkgFatLayoutMode as Lay, NpkgFatSliceRecord as Fat, NpkgFlatSymbolEntry as Sym,
    NpkgLmsSigningInputs as L1, NpkgLmsSigningInputsV2 as L2, NpkgStructuralView as Sv,
    RawNpkgBaseHeader as Hdr, VerifiedHssAudit as Vha, VerifiedLmsSignature as Vls,
};
type R<T> = Result<T, Nce>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CommonNpkgSlices<'a>(pub [&'a [u8]; 7]);
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgCoreAuth<'a> {
    KeylessBlake3Pin {
        expected_spec_id: B3,
        expected_exec_text_blake3: B3,
        expected_artifact_blake3: O<B3>,
    },
    PinnedLmsSignature {
        pubkey: &'a Pk,
        signature: &'a Sg,
    },
    PinnedHssSignature {
        pubkey: &'a Hpk,
        signature: &'a Hsg,
    },
    PinnedLmsSignatureV2 {
        pubkey: &'a Pk,
        signature: &'a Sg,
    },
    PinnedHssSignatureV2 {
        pubkey: &'a Hpk,
        signature: &'a Hsg,
    },
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgAuthVerdict {
    Unauthenticated,
    KeylessBlake3Pin,
    LmsVerified(Vls),
    HssVerified(Vha),
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgStructuralView<'a>(Fmt, Ek, Hdr, CommonNpkgSlices<'a>, V<Sym>, V<Fat<'a>>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn canonical_npkg_lms_signing_message(i: &L1) -> V<u8> {
    let m = nrc::encode_npkg_lms_signing_message_v1_core(i);
    bytes_to_vec(&m)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn canonical_npkg_lms_signing_message_v2(i: &L2) -> V<u8> {
    let m = nrc::encode_npkg_lms_signing_message_v2_core(i);
    bytes_to_vec(&m)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgFlatSymbolEntry(String, u32, u32, u32, String);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NpkgFlatSymbolEntry {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn name(&self) -> &str {
        &self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_offset(&self) -> u32 {
        self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn size_bytes(&self) -> u32 {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn stack_bound_bytes(&self) -> u32 {
        self.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn isa(&self) -> &str {
        &self.4
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgFatSliceRecord<'a>(Isa, u64, u64, B3, &'a [u8]);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgFatSliceRecord<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn isa_profile(&self) -> Isa {
        self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn payload_offset(&self) -> u64 {
        self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn payload_size_bytes(&self) -> u64 {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn artifact_blake3(&self) -> &B3 {
        &self.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn payload_slice(&self) -> &'a [u8] {
        self.4
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgContainerView<'a>(Sv<'a>, Verd);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> NpkgContainerView<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn structure(&self) -> &Sv<'a> {
        &self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn auth_verdict(&self) -> &Verd {
        &self.1
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Sv<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn format(&self) -> Fmt {
        self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn elf_kind(&self) -> Ek {
        self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn symbols(&self) -> &[Sym] {
        &self.4
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn fat_slices(&self) -> &[Fat<'a>] {
        &self.5
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Sv<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn version(&self) -> u32 {
        self.2.version
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn flags(&self) -> u32 {
        self.2.flags
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_text_off(&self) -> u64 {
        self.2.exec_text_off
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_text_len(&self) -> u64 {
        self.2.exec_text_len
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn payload_off(&self) -> u64 {
        self.2.payload_off
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn payload_len(&self) -> u64 {
        self.2.payload_len
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn total_file_len(&self) -> u64 {
        self.2.total_file_len
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Sv<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn spec_id(&self) -> &B3 {
        &self.2.spec_id
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn contract_id(&self) -> &B3 {
        &self.2.contract_id
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn abi_id(&self) -> &B3 {
        &self.2.abi_id
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn artifact_blake3(&self) -> &B3 {
        &self.2.artifact_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn header_blake3(&self) -> &B3 {
        &self.2.header_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_text_blake3(&self) -> &B3 {
        &self.2.exec_text_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn symtab_slice(&self) -> &'a [u8] {
        self.3 .0[0]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn metadata_slice(&self) -> &'a [u8] {
        self.3 .0[1]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_text_slice(&self) -> &'a [u8] {
        self.3 .0[2]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn payload_slice(&self) -> &'a [u8] {
        self.3 .0[3]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn witness_slice(&self) -> &'a [u8] {
        self.3 .0[4]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn approval_slice(&self) -> &'a [u8] {
        self.3 .0[5]
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Sv<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn symtab_off(&self) -> u64 {
        self.2.symtab_off
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn symtab_count(&self) -> u32 {
        self.2.symtab_count
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn metadata_off(&self) -> u64 {
        self.2.metadata_off
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn metadata_len(&self) -> u64 {
        self.2.metadata_len
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn witness_off(&self) -> u64 {
        self.2.witness_off
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn witness_len(&self) -> u64 {
        self.2.witness_len
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn approval_off(&self) -> u64 {
        self.2.approval_off
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn approval_len(&self) -> u64 {
        self.2.approval_len
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Sv<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn symtab_blake3(&self) -> &B3 {
        &self.2.symtab_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn metadata_blake3(&self) -> &B3 {
        &self.2.metadata_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn payload_blake3(&self) -> &B3 {
        &self.2.payload_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn witness_blake3(&self) -> &B3 {
        &self.2.witness_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn approval_blake3(&self) -> &B3 {
        &self.2.approval_blake3
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Sv<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_fat_multi_isa(&self) -> B {
        self.0.is_fat_multi_isa()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn canonical_lms_signing_message(&self) -> V<u8> {
        canonical_npkg_lms_signing_message(&self.lms_signing_inputs())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn canonical_lms_signing_message_v2(&self) -> V<u8> {
        canonical_npkg_lms_signing_message_v2(&self.lms_signing_inputs_v2())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lms_signing_inputs(&self) -> L1 {
        L1 {
            spec_id: self.2.spec_id,
            contract_id: self.2.contract_id,
            abi_id: self.2.abi_id,
            artifact_blake3: self.2.artifact_blake3,
            exec_text_blake3: self.2.exec_text_blake3,
            metadata_blake3: self.2.metadata_blake3,
            symtab_blake3: self.2.symtab_blake3,
            witness_blake3: self.2.witness_blake3,
            layout: self.0.layout_mode(),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lms_signing_inputs_v2(&self) -> L2 {
        L2 {
            spec_id: self.2.spec_id,
            contract_id: self.2.contract_id,
            abi_id: self.2.abi_id,
            artifact_blake3: self.2.artifact_blake3,
            exec_text_blake3: self.2.exec_text_blake3,
            metadata_blake3: self.2.metadata_blake3,
            symtab_blake3: self.2.symtab_blake3,
            witness_blake3: self.2.witness_blake3,
            approval_blake3: self.2.approval_blake3,
            layout: self.0.layout_mode(),
            elf_kind: self.1,
            version: self.2.version,
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Cv<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn version(&self) -> u32 {
        self.0.version()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn flags(&self) -> u32 {
        self.0.flags()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_text_off(&self) -> u64 {
        self.0.exec_text_off()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_text_len(&self) -> u64 {
        self.0.exec_text_len()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn payload_off(&self) -> u64 {
        self.0.payload_off()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn payload_len(&self) -> u64 {
        self.0.payload_len()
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
    pub const fn header_blake3(&self) -> &B3 {
        self.0.header_blake3()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_text_blake3(&self) -> &B3 {
        self.0.exec_text_blake3()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn symtab_slice(&self) -> &'a [u8] {
        self.0.symtab_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn metadata_slice(&self) -> &'a [u8] {
        self.0.metadata_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn exec_text_slice(&self) -> &'a [u8] {
        self.0.exec_text_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn payload_slice(&self) -> &'a [u8] {
        self.0.payload_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn witness_slice(&self) -> &'a [u8] {
        self.0.witness_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn approval_slice(&self) -> &'a [u8] {
        self.0.approval_slice()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Cv<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn format(&self) -> Fmt {
        self.0.format()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn elf_kind(&self) -> Ek {
        self.0.elf_kind()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_fat_multi_isa(&self) -> B {
        self.0.is_fat_multi_isa()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn symbols(&self) -> &[Sym] {
        self.0.symbols()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn fat_slices(&self) -> &[Fat<'a>] {
        self.0.fat_slices()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn parse_npkg_base_header(b: &[u8]) -> Result<Hdr, K> {
    nrc::parse_npkg_base_header_core(b)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn decode_npkg_symtab(
    st: &[u8],
    h: &Hdr,
    hlen: u64,
    lay: Lay,
    strict: B,
) -> Result<(V<Sym>, V<Isa>), u8> {
    let mut syms: V<Sym> = V::new();
    let mut ps: V<Isa> = V::new();
    let mut seen: S<(String, String)> = S::new();
    let count = h.symtab_count as U;
    let mut idx: U = 0;
    let mut off: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                idx <= count,
                off <= st@.len(),
            decreases count - idx,
        )
    )]
    while idx < count && st.len() - off >= NPKG_SYMTAB_ENTRY_SIZE {
        let end = off + NPKG_SYMTAB_ENTRY_SIZE;
        let e = &st[off..end];
        let (has_fp, fp) = if ps.len() > 0 {
            (true, ps[0])
        } else {
            (false, Isa::X86_64Baseline)
        };
        let p = nrc::verify_npkg_symtab_entry_core(
            e,
            h.total_file_len,
            hlen,
            h.exec_text_off,
            h.exec_text_len,
            lay,
            strict,
            has_fp,
            fp,
        )?;
        let name = astr(&e[0..p.name_len]);
        let isa = astr(&e[80..80 + p.isa_len]);
        let key_isa = match lay {
            Lay::FatMultiIsa => isa.clone(),
            Lay::SingleIsa => String::new(),
        };
        if !seen.insert((name.clone(), key_isa)) {
            return Err(4u8);
        }
        if let Some(ip) = p.isa_profile {
            ps.push(ip);
        }
        syms.push(Sym(
            name,
            p.exec_offset,
            p.size_bytes,
            p.stack_bound_bytes,
            isa,
        ));
        off = end;
        idx = idx + 1;
    }
    Ok((syms, ps))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn mat_nfat<'a>(pay: &'a [u8], buf: &[nrc::VerifiedNfatEntryCore], n: U) -> Result<V<Fat<'a>>, u8> {
    if n > buf.len() {
        return Err(0u8);
    }
    let mut out: V<Fat<'a>> = V::new();
    let mut i: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                0 <= i <= n <= buf@.len(),
            decreases n - i,
        )
    )]
    while i < n {
        let r = &buf[i];
        if r.slice_off > pay.len() || r.slice_len > pay.len() - r.slice_off {
            return Err(0u8);
        }
        let end = r.slice_off + r.slice_len;
        out.push(Fat(
            r.isa_profile,
            r.payload_offset,
            r.payload_size_bytes,
            r.artifact_blake3,
            &pay[r.slice_off..end],
        ));
        i = i + 1;
    }
    Ok(out)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn decode_nfat_entries_with_hdr<'a>(
    pay: &'a [u8],
    cnt: u32,
    dend: U,
) -> Result<V<Fat<'a>>, u8> {
    let mut buf = [nrc::VerifiedNfatEntryCore::empty(); NPKG_MAX_ISA_SLICES];
    let n = match nrc::verify_nfat_entries_core(pay, cnt, dend, false, &mut buf) {
        Ok(n) => n,
        Err(k) => {
            return Err(match k {
                K::SliceHashMismatch => 2u8,
                K::UnknownIsa => 1u8,
                _ => 0u8,
            });
        }
    };
    mat_nfat(pay, &buf, n)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_structural_bytes<'a>(b: &'a [u8]) -> R<Sv<'a>> {
    let mut nb = [nrc::VerifiedNfatEntryCore::empty(); NPKG_MAX_ISA_SLICES];
    let (w, h) = match nrc::verify_npkg_v1_v2_container_core(b, &mut nb) {
        Ok(x) => x,
        Err(k) => return Err(Nce::ke(k)),
    };
    if !(w.header_digest_verified() && w.zero_gaps_verified()) {
        return Err(crate::recipe::ErrKey::ke(K::HeaderHashMismatch));
    }
    let _blen = b.len();
    let sp = w.section_spans();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(sp@[0].off + sp@[0].len <= b@.len());
        assert(sp@[1].off + sp@[1].len <= b@.len());
        assert(sp@[2].off + sp@[2].len <= b@.len());
        assert(sp@[3].off + sp@[3].len <= b@.len());
        assert(sp@[4].off + sp@[4].len <= b@.len());
        assert(sp@[5].off + sp@[5].len <= b@.len());
        assert(sp@[6].off + sp@[6].len <= b@.len());
    }
    let sl = [
        &b[sp[0].off..sp[0].off + sp[0].len],
        &b[sp[1].off..sp[1].off + sp[1].len],
        &b[sp[2].off..sp[2].off + sp[2].len],
        &b[sp[3].off..sp[3].off + sp[3].len],
        &b[sp[4].off..sp[4].off + sp[4].len],
        &b[sp[5].off..sp[5].off + sp[5].len],
        &b[sp[6].off..sp[6].off + sp[6].len],
    ];
    let (syms, _) = match decode_npkg_symtab(sl[0], &h, NPKG_HEADER_SIZE as u64, w.layout(), false)
    {
        Ok(x) => x,
        Err(c) => return Err(Nce::ke(nrc::map_symtab_err_code(c))),
    };
    let fats = match mat_nfat(sl[3], &nb, w.nfat_slice_count()) {
        Ok(f) => f,
        Err(_) => return Err(Nce::ke(K::HeaderHashMismatch)),
    };
    Ok(Sv(
        w.format(),
        w.elf_kind(),
        h,
        CommonNpkgSlices(sl),
        syms,
        fats,
    ))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_container_bytes<'a>(b: &'a [u8], auth: &NpkgCoreAuth<'_>) -> R<Cv<'a>> {
    use NpkgCoreAuth::*;
    let st = verify_npkg_structural_bytes(b)?;
    let (sig, v2) = match auth {
        KeylessBlake3Pin {
            expected_spec_id: sp,
            expected_exec_text_blake3: ex,
            expected_artifact_blake3: ar,
        } => {
            let ks = [
                K::SpecIdMismatch,
                K::ExecTextHashMismatch,
                K::ArtifactHashMismatch,
            ];
            if let Err(c) = nrc::verify_npkg_keyless_pins_core(
                st.spec_id(),
                st.exec_text_blake3(),
                st.artifact_blake3(),
                Some(sp),
                Some(ex),
                ar.as_ref(),
            ) {
                return Err(Nce::ke(ks[c as U]));
            }
            return Ok(Cv(st, Verd::KeylessBlake3Pin));
        }
        PinnedLmsSignature { pubkey, signature } => (Ok((*pubkey, *signature)), false),
        PinnedLmsSignatureV2 { pubkey, signature } => (Ok((*pubkey, *signature)), true),
        PinnedHssSignature { pubkey, signature } => (Err((*pubkey, *signature)), false),
        PinnedHssSignatureV2 { pubkey, signature } => (Err((*pubkey, *signature)), true),
    };
    let msg = if v2 {
        st.canonical_lms_signing_message_v2()
    } else {
        st.canonical_lms_signing_message()
    };
    let v = match sig {
        Ok((pk, s)) => match verify_lms_signature(pk, s, msg.as_slice()) {
            Ok(vl) => Verd::LmsVerified(vl),
            Err(_) => return Err(Nce::ke(K::LmsSignatureInvalid)),
        },
        Err((pk, s)) => match verify_hss_signature(pk, msg.as_slice(), s) {
            Ok(vh) => Verd::HssVerified(vh),
            Err(_) => return Err(Nce::ke(K::LmsSignatureInvalid)),
        },
    };
    Ok(Cv(st, v))
}
