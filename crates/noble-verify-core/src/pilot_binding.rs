#![forbid(unsafe_code)]
use crate::{evidence::ConsumerAuthorityToken, recipe::*};
use noble_pcc_elf_core::elf64_loader::parse_elf64_header;
use noble_pcc_elf_core::tcb_parsers::pilot_port_res_core::ops as p;
pub use noble_pcc_elf_core::tcb_parsers::pilot_port_res_core::pilot_api::*;
define_coded_error!(PilotBindingError);
pub type HintFragment = p::HfCore<V<u8>, V<u64>>;
pub type LocationHints = p::LhCore<String, V<HintFragment>>;
use {
    ConsumerParsedNssa as Cpn, ConsumerPilotStatement as Cps, ElfBindingMode as Ebm,
    HintFragment as Hf, LocationHints as Lh, PilotBindingError as E, ValidatedImageBinding as Vib,
};
type R<T> = Result<T, E>;
struct Fv<'a>(&'a [Hf]);
impl p::FragV for Fv<'_> {
    fn frag_count(&self) -> U {
        self.0.len()
    }
    fn frag_offset(&self, i: U) -> u64 {
        self.0[i].offset
    }
    fn frag_len(&self, i: U) -> u64 {
        self.0[i].len
    }
    fn frag_bytes(&self, i: U) -> &[u8] {
        &self.0[i].bytes
    }
    fn frag_jump_targets(&self, i: U) -> &[u64] {
        &self.0[i].jump_targets
    }
}
sealed_record! {
    pub struct ConsumerParsedNssa(
        0 ref fn_name: String => str,
        1 copy ssa_blake3: B3,
        2 copy arity: U,
        3 copy num_slots: U,
    )
}
impl Cpn {
    pub fn new(n: impl Into<String>, sb: B3, a: U, s: U) -> R<Self> {
        let n = n.into();
        p::p_fn(n.as_bytes()).map_err(E::ke)?;
        Ok(Self(n, sb, a, s))
    }
}
pub trait NssaSourceParserPort {
    fn parse_and_hash_nssa(&self, source_utf8: &str) -> R<Cpn>;
}
sealed_record! {
    pub struct ValidatedImageBinding(
        0 copy artifact_blake3: B3,
        1 copy extent_len: u64,
        2 copy fragment_count: U,
        3 copy epilogue_offset: u64,
        4 ref fragment_starts: V<u64> => [u64],
        5 copy binding_blake3: B3,
    )
}
impl Vib {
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
    pub fn check(rx: &[u8], ext: u64, fs: &[Hf], epi: u64) -> R<Self> {
        let _ = to_u(ext, E_IMAGE_LOADER_BYTES_MISMATCH)?;
        let mut s = vec![0; fs.len()];
        let w = p::p_img(rx, ext, &Fv(fs), epi, false, &mut s).map_err(E::ke)?;
        Ok(Self::fw(&w, s))
    }
    pub fn check_from_elf64(elf: &[u8], v: u64, l: u64, fs: &[Hf], ep: u64) -> R<Self> {
        Self::check_from_elf64_with_mode(elf, v, l, fs, ep, Ebm::StaticPvhExec)
    }
    pub fn check_from_elf64_with_mode(
        elf: &[u8],
        va: u64,
        len: u64,
        fs: &[Hf],
        epi: u64,
        m: Ebm,
    ) -> R<Self> {
        let _ = parse_elf64_header(elf).map_err(|_| E::ke(E_IMAGE_LOADER_BYTES_MISMATCH))?;
        let mut s = vec![0; fs.len()];
        let w = p::p_elf(elf, va, len, &Fv(fs), epi, m, &mut s).map_err(E::ke)?;
        Ok(Self::fw(&w, s))
    }
}
sealed_record! {
    pub struct ConsumerPilotStatement(
        0 ref fn_name: String => str,
        1 ref lowering: String => str,
        2 copy ssa_blake3: B3,
        3 copy spec_id: O<B3>,
        4 copy frame_bytes: u64,
        5 ref image_binding: Vib,
        6 copy statement_blake3: B3,
        7 copy authority_token: ConsumerAuthorityToken,
    )
}
impl Cps {
    pub fn build(
        parser: &dyn NssaSourceParserPort,
        src: &str,
        hints: &Lh,
        rx: &[u8],
        ext: u64,
        sid: O<B3>,
    ) -> R<Self> {
        let pr = parser.parse_and_hash_nssa(src)?;
        let mut s = vec![0; hints.fragments.len()];
        let sw = p::p_full(
            &pr.0,
            &pr.1,
            &hints.lowering,
            &hints.claimed_fn_name,
            hints,
            &Fv(&hints.fragments),
            rx,
            ext,
            sid,
            &mut s,
        )
        .map_err(E::ke)?;
        let (ib, sb) = (Vib::fw(&sw, s), sw.statement_blake3());
        ck!(
            H::dom(PILOT_STATEMENT_DIGEST_DOMAIN)
                .lss(&[&pr.0, &hints.lowering])
                .u(&pr.1)
                .oh(sid.as_ref())
                .u64(hints.frame_bytes)
                .u(&ib.5)
                .fin()
                == sb,
            E_PILOT_SOURCE_AUTHORITY_MISMATCH
        );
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
    cim!(s; pub artifact_blake3() -> B3 => s.5.0);
}
