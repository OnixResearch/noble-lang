#![forbid(unsafe_code)]
use crate::{evidence::ConsumerAuthorityToken, recipe::*};
use noble_pcc_elf_core::elf64_loader::parse_elf64_header;
use noble_pcc_elf_core::pqc_lms_core::ct_root_eq;
use noble_pcc_elf_core::tcb_parsers::pilot_port_res_core::ops as p;
pub use noble_pcc_elf_core::tcb_parsers::pilot_port_res_core::pilot_api::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
pub type PilotBindingError = crate::recipe::CodedError<7>;
pub type HintFragment = p::HfCore<V<u8>, V<u64>>;
pub type LocationHints = p::LhCore<String, V<HintFragment>>;
use {
    ConsumerParsedNssa as Cpn, ConsumerPilotStatement as Cps, ElfBindingMode as Ebm,
    HintFragment as Hf, LocationHints as Lh, PilotBindingError as E, ValidatedImageBinding as Vib,
};
type R<T> = Result<T, E>;
use crate::recipe::map_ke;
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Fv<'a>(&'a [Hf]);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl p::FragV for Fv<'_> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn frag_count(&self) -> U {
        self.0.len()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn frag_offset(&self, i: U) -> u64 {
        if i < self.0.len() {
            self.0[i].offset
        } else {
            0
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn frag_len(&self, i: U) -> u64 {
        if i < self.0.len() {
            self.0[i].len
        } else {
            0
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn frag_bytes(&self, i: U) -> &[u8] {
        if i < self.0.len() {
            self.0[i].bytes.as_slice()
        } else {
            &[]
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn frag_jump_targets(&self, i: U) -> &[u64] {
        if i < self.0.len() {
            self.0[i].jump_targets.as_slice()
        } else {
            &[]
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerParsedNssa(String, B3, U, U);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ConsumerParsedNssa {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn fn_name(&self) -> &str {
        &self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn ssa_blake3(&self) -> B3 {
        self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn arity(&self) -> U {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn num_slots(&self) -> U {
        self.3
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Cpn {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(n: impl Into<String>, sb: B3, a: U, s: U) -> R<Self> {
        let n = n.into();
        map_ke(p::p_fn(n.as_str().as_bytes()))?;
        Ok(Self(n, sb, a, s))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait NssaSourceParserPort {
    fn parse_and_hash_nssa(&self, source_utf8: &str) -> R<Cpn>;
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedImageBinding(B3, u64, U, u64, V<u64>, B3);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ValidatedImageBinding {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn artifact_blake3(&self) -> B3 {
        self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn extent_len(&self) -> u64 {
        self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn fragment_count(&self) -> U {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn epilogue_offset(&self) -> u64 {
        self.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn fragment_starts(&self) -> &[u64] {
        &self.4
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn binding_blake3(&self) -> B3 {
        self.5
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Vib {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn fw(w: &p::PlW, s: V<u64>) -> Self {
        Self(
            w.artifact_blake3(),
            w.extent_len(),
            w.fragment_count(),
            w.epilogue_offset(),
            s,
            w.binding_blake3(),
        )
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn check(rx: &[u8], ext: u64, fs: &[Hf], epi: u64) -> R<Self> {
        let _u = to_u::<E>(ext, E_IMAGE_LOADER_BYTES_MISMATCH)?;
        let mut s: V<u64> = vec![0u64; fs.len()];
        let fv = Fv(fs);
        let w = map_ke(p::p_img(rx, ext, &fv, epi, false, s.as_mut_slice()))?;
        Ok(Self::fw(&w, s))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn check_from_elf64(elf: &[u8], v: u64, l: u64, fs: &[Hf], ep: u64) -> R<Self> {
        Self::check_from_elf64_with_mode(elf, v, l, fs, ep, Ebm::StaticPvhExec)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn check_from_elf64_with_mode(
        elf: &[u8],
        va: u64,
        len: u64,
        fs: &[Hf],
        epi: u64,
        m: Ebm,
    ) -> R<Self> {
        if parse_elf64_header(elf).is_err() {
            return Err(E::ke(E_IMAGE_LOADER_BYTES_MISMATCH));
        }
        let mut s: V<u64> = vec![0u64; fs.len()];
        let fv = Fv(fs);
        let w = map_ke(p::p_elf(elf, va, len, &fv, epi, m, s.as_mut_slice()))?;
        Ok(Self::fw(&w, s))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerPilotStatement(
    String,
    String,
    B3,
    O<B3>,
    u64,
    Vib,
    B3,
    ConsumerAuthorityToken,
);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ConsumerPilotStatement {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn fn_name(&self) -> &str {
        &self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lowering(&self) -> &str {
        &self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn ssa_blake3(&self) -> B3 {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn spec_id(&self) -> O<B3> {
        self.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn frame_bytes(&self) -> u64 {
        self.4
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn image_binding(&self) -> &Vib {
        &self.5
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn statement_blake3(&self) -> B3 {
        self.6
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn authority_token(&self) -> ConsumerAuthorityToken {
        self.7
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Cps {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn build<P: NssaSourceParserPort + ?Sized>(
        parser: &P,
        src: &str,
        hints: &Lh,
        rx: &[u8],
        ext: u64,
        sid: O<B3>,
    ) -> R<Self> {
        let pr = parser.parse_and_hash_nssa(src)?;
        let mut s: V<u64> = vec![0u64; hints.fragments.len()];
        let fv = Fv(hints.fragments.as_slice());
        let sw = map_ke(p::p_full(
            pr.0.as_str(),
            &pr.1,
            hints.lowering.as_str(),
            hints.claimed_fn_name.as_str(),
            hints,
            &fv,
            rx,
            ext,
            sid,
            s.as_mut_slice(),
        ))?;
        let (ib, sb) = (Vib::fw(&sw, s), sw.statement_blake3());
        let mut h = H::dom(PILOT_STATEMENT_DIGEST_DOMAIN);
        let parts = [pr.0.as_str(), hints.lowering.as_str()];
        h.lss(&parts)
            .u(&pr.1)
            .oh(sid.as_ref())
            .u64(hints.frame_bytes)
            .u(&ib.5);
        if !(ct_root_eq(&h.fin(), &sb)) {
            return Err(crate::recipe::ErrKey::ke(E_PILOT_SOURCE_AUTHORITY_MISMATCH));
        }
        let at = ConsumerAuthorityToken::mint_consumer_owned(sb)
            .ek(E_PILOT_SOURCE_AUTHORITY_MISMATCH)?;
        Ok(Self(
            pr.0,
            hints.lowering.clone(),
            pr.1,
            sid,
            hints.frame_bytes,
            ib,
            sb,
            at,
        ))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn artifact_blake3(&self) -> B3 {
        self.5 .0
    }
}
