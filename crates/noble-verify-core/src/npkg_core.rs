#![forbid(unsafe_code)]
use crate::{pqc_lms::*, recipe::*};
use noble_pcc_elf_core::nld1_nfat_core::NfatCoreError;
use noble_pcc_elf_core::tcb_parsers::npkg_res_cli_core as nrc;
pub use nrc::npkg_api::*;
pub(crate) use nrc::RawNpkgBaseHeader;
define_kind_error!(NpkgCoreError, NpkgCoreErrorKind);
use {
    HssPublicKey as Hpk, HssSignature as Hsg, LmsPublicKey as Pk, LmsSignature as Sg,
    NpkgAuthVerdict as Verd, NpkgContainerFormat as Fmt, NpkgContainerView as Cv,
    NpkgCoreError as Nce, NpkgCoreErrorKind as K, NpkgCoreIsaProfile as Isa, NpkgElfKind as Ek,
    NpkgFatLayoutMode as Lay, NpkgFatSliceRecord as Fat, NpkgFlatSymbolEntry as Sym,
    NpkgLmsSigningInputs as L1, NpkgLmsSigningInputsV2 as L2, NpkgStructuralView as Sv,
    RawNpkgBaseHeader as Hdr, VerifiedHssAudit as Vha, VerifiedLmsSignature as Vls,
};
type R<T> = Result<T, Nce>;
der_c! {
    pub(crate) struct CommonNpkgSlices<'a>(pub [&'a [u8]; 7]);
}
der_eq! {
    pub enum NpkgCoreAuth<'a> {
        KeylessBlake3Pin {
            expected_spec_id: B3,
            expected_exec_text_blake3: B3,
            expected_artifact_blake3: O<B3>,
        },
        PinnedLmsSignature { pubkey: &'a Pk, signature: &'a Sg },
        PinnedHssSignature { pubkey: &'a Hpk, signature: &'a Hsg },
        PinnedLmsSignatureV2 { pubkey: &'a Pk, signature: &'a Sg },
        PinnedHssSignatureV2 { pubkey: &'a Hpk, signature: &'a Hsg },
    }
    pub enum NpkgAuthVerdict {
        Unauthenticated,
        KeylessBlake3Pin,
        LmsVerified(Vls),
        HssVerified(Vha),
    }
    pub struct NpkgStructuralView<'a>(
        Fmt,
        Ek,
        Hdr,
        CommonNpkgSlices<'a>,
        V<Sym>,
        V<Fat<'a>>,
    );
}
macro_rules! lms_base {
    (@d [$($b:ident),+] $n:ident { $($f:ident : $t:ty),* $(,)? }) => {
        der_c! { pub struct $n { $(pub $b: B3,)+ $(pub $f: $t,)* } }
    };
    (@m [$($b:ident),+] $i:expr, $ty:ident, $dom:expr, [$($xd:ident),*], [$($xt:ident),*], $tail:expr) => {{
        let $ty { $($b,)+ $($xd,)* $($xt,)* } = $i;
        build_npkg_lms_msg($dom, &[$($b,)+ $($xd,)*], $tail)
    }};
    (@h [$($b:ident),+] $ty:ident, $h:expr, { $($f:ident : $v:expr),* $(,)? }) => {
        $ty { $($b: $h.$b,)+ $($f: $v,)* }
    };
    ($k:ident $($t:tt)*) => {
        $crate::npkg_core::lms_base! { @$k [
            spec_id, contract_id, abi_id, artifact_blake3,
            exec_text_blake3, metadata_blake3, symtab_blake3, witness_blake3
        ] $($t)* }
    };
}
pub(crate) use lms_base;
pub(crate) fn build_npkg_lms_msg(dom: &str, digs: &[&B3], tail: &[&[u8]]) -> V<u8> {
    let mut m = cat(&[dom.as_bytes(), &[0]]);
    for d in digs {
        m.extend_from_slice(*d);
        m.push(0);
    }
    tail.iter().for_each(|s| m.extend_from_slice(s));
    m
}
pub fn canonical_npkg_lms_signing_message(i: &L1) -> V<u8> {
    nrc::encode_npkg_lms_signing_message_v1_core(i).to_vec()
}
pub fn canonical_npkg_lms_signing_message_v2(i: &L2) -> V<u8> {
    nrc::encode_npkg_lms_signing_message_v2_core(i).to_vec()
}
sealed_record! {
    pub struct NpkgFlatSymbolEntry(
        0 ref name: String => str,
        1 copy exec_offset: u32,
        2 copy size_bytes: u32,
        3 copy stack_bound_bytes: u32,
        4 ref isa: String => str,
    )
}
sealed_record! {
    pub struct NpkgFatSliceRecord<'a>(
        0 copy isa_profile: Isa,
        1 copy payload_offset: u64,
        2 copy payload_size_bytes: u64,
        3 cref artifact_blake3: B3,
        4 copy payload_slice: &'a [u8],
    )
}
sealed_record! {
    pub struct NpkgContainerView<'a>(
        0 cref structure: Sv<'a>,
        1 cref auth_verdict: Verd,
    )
}
macro_rules! delegate_npkg_common {
    (@b $ty:ident <$lt:lifetime> $h:tt $s:tt [$($m:ident : $r:ty),+] [$($f:ident),+] [$($sn:ident => $si:literal),*]) => {
        delegate_getters!($ty<$lt> => $h { $(copy $m: $r,)+ });
        impl<$lt> $ty<$lt> {
            $(pub const fn $f(&self) -> &B3 { &self.$h.$f })+
            $(pub const fn $sn(&self) -> &$lt [u8] { self.$s.0[$si] })*
        }
    };
    (@f $ty:ident <$lt:lifetime> [$($m:ident : $r:ty),+] [$($f:ident),+] [$($sn:ident => $si:literal),*]) => {
        delegate_getters!($ty<$lt> => 0 { $(const $m: $r,)+ $(const $f: &B3,)+ $(const $sn: &$lt [u8],)* });
    };
    (@call $k:ident $ty:ident <$lt:lifetime> $($p:tt)*) => {
        $crate::npkg_core::delegate_npkg_common!(@$k $ty<$lt> $($p)*
            [version: u32, flags: u32, exec_text_off: u64, exec_text_len: u64, payload_off: u64, payload_len: u64]
            [spec_id, contract_id, abi_id, artifact_blake3, header_blake3, exec_text_blake3]
            [symtab_slice => 0, metadata_slice => 1, exec_text_slice => 2,
             payload_slice => 3, witness_slice => 4, approval_slice => 5]
        );
    };
    ($ty:ident <$lt:lifetime> $h:tt $s:tt) => {
        $crate::npkg_core::delegate_npkg_common!(@call b $ty<$lt> $h $s);
        delegate_getters!($ty<$lt> => $h { copy total_file_len: u64 });
    };
}
pub(crate) use delegate_npkg_common;
impl_getters!(Sv<'a> {
    copy format at 0: Fmt,
    copy elf_kind at 1: Ek,
    ref symbols at 4: [Sym],
    ref fat_slices at 5: [Fat<'a>],
});
delegate_npkg_common!(Sv<'a> 2 3);
delegate_npkg_common!(@b Sv<'a> 2 3
    [symtab_off: u64, symtab_count: u32, metadata_off: u64, metadata_len: u64, witness_off: u64, witness_len: u64, approval_off: u64, approval_len: u64]
    [symtab_blake3, metadata_blake3, payload_blake3, witness_blake3, approval_blake3]
    []
);
impl<'a> Sv<'a> {
    cim!(s; pub is_fat_multi_isa() -> B => s.0.is_fat_multi_isa());
    im! {
        s;
        pub canonical_lms_signing_message() -> V<u8> => canonical_npkg_lms_signing_message(&s.lms_signing_inputs());
        pub canonical_lms_signing_message_v2() -> V<u8> => canonical_npkg_lms_signing_message_v2(&s.lms_signing_inputs_v2());
        pub lms_signing_inputs() -> L1 => lms_base!(h L1, s.2, { layout: s.0.layout_mode() });
        pub lms_signing_inputs_v2() -> L2 => lms_base!(h L2, s.2, {
            approval_blake3: s.2.approval_blake3, layout: s.0.layout_mode(), elf_kind: s.1, version: s.2.version,
        });
    }
}
delegate_npkg_common!(@call f Cv<'a>);
delegate_getters!(Cv<'a> => 0 {
    const format: Fmt,
    const elf_kind: Ek,
    const is_fat_multi_isa: B,
    fn symbols: &[Sym],
    fn fat_slices: &[Fat<'a>],
});
pub(crate) fn parse_npkg_base_header<E>(b: &[u8], mk: impl Fn() -> E) -> Result<Hdr, E> {
    nrc::parse_npkg_base_header_core(b).map_err(|_| mk())
}
pub(crate) fn decode_npkg_symtab<E>(
    st: &[u8],
    h: &Hdr,
    hlen: u64,
    lay: Lay,
    strict: B,
    mk: impl Fn(u8) -> E,
) -> Result<(V<Sym>, V<Isa>), E> {
    let s8 = |sl| {
        core::str::from_utf8(sl)
            .map_err(|_| mk(0))
            .map(String::from)
    };
    let (mut syms, mut ps, mut seen) = (vec![], vec![], S::new());
    for e in st
        .chunks_exact(NPKG_SYMTAB_ENTRY_SIZE)
        .take(h.symtab_count as U)
    {
        let fp = ps.first().copied();
        let p = nrc::verify_npkg_symtab_entry_core(
            e,
            h.total_file_len,
            hlen,
            h.exec_text_off,
            h.exec_text_len,
            lay,
            strict,
            fp.is_some(),
            fp.unwrap_or(Isa::X86_64Baseline),
        )
        .map_err(&mk)?;
        let (name, isa) = (s8(&e[..p.name_len])?, s8(&e[80..80 + p.isa_len])?);
        let key_isa = if lay == Lay::FatMultiIsa {
            isa.clone()
        } else {
            String::new()
        };
        ensure!(seen.insert((name.clone(), key_isa)), mk(4));
        ps.extend(p.isa_profile);
        syms.push(Sym(
            name,
            p.exec_offset,
            p.size_bytes,
            p.stack_bound_bytes,
            isa,
        ));
    }
    Ok((syms, ps))
}
fn mat_nfat<'a>(pay: &'a [u8], buf: &[nrc::VerifiedNfatEntryCore], n: U) -> V<Fat<'a>> {
    buf[..n]
        .iter()
        .map(|r| {
            Fat(
                r.isa_profile,
                r.payload_offset,
                r.payload_size_bytes,
                r.artifact_blake3,
                &pay[r.slice_off..r.slice_off + r.slice_len],
            )
        })
        .collect()
}
pub(crate) fn decode_nfat_entries_with_hdr<'a, E>(
    pay: &'a [u8],
    cnt: u32,
    dend: U,
    _mn: impl Fn(NfatCoreError) -> E,
    me: impl Fn(u8) -> E,
) -> Result<V<Fat<'a>>, E> {
    let mut buf = [nrc::VerifiedNfatEntryCore::empty(); NPKG_MAX_ISA_SLICES];
    let n = nrc::verify_nfat_entries_core(pay, cnt, dend, false, &mut buf).map_err(|k| {
        me(match k {
            K::SliceHashMismatch => 2,
            K::UnknownIsa => 1,
            _ => 0,
        })
    })?;
    Ok(mat_nfat(pay, &buf, n))
}
pub fn verify_npkg_structural_bytes<'a>(b: &'a [u8]) -> R<Sv<'a>> {
    let mut nb = [nrc::VerifiedNfatEntryCore::empty(); NPKG_MAX_ISA_SLICES];
    let (w, h) = nrc::verify_npkg_v1_v2_container_core(b, &mut nb).map_err(Nce::ke)?;
    ck!(
        w.header_digest_verified() && w.zero_gaps_verified(),
        K::HeaderHashMismatch
    );
    let sl = w.section_spans().map(|sp| &b[sp.off..sp.off + sp.len]);
    let (syms, _) =
        decode_npkg_symtab(sl[0], &h, NPKG_HEADER_SIZE as u64, w.layout(), false, |c| {
            Nce::ke(nrc::map_symtab_err_code(c))
        })?;
    Ok(Sv(
        w.format(),
        w.elf_kind(),
        h,
        CommonNpkgSlices(sl),
        syms,
        mat_nfat(sl[3], &nb, w.nfat_slice_count()),
    ))
}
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
            nrc::verify_npkg_keyless_pins_core(
                st.spec_id(),
                st.exec_text_blake3(),
                st.artifact_blake3(),
                Some(sp),
                Some(ex),
                ar.as_ref(),
            )
            .map_err(|c| Nce::ke(ks[c as U]))?;
            return Ok(Cv(st, Verd::KeylessBlake3Pin));
        }
        PinnedLmsSignature { pubkey, signature } => (Ok((pubkey, signature)), false),
        PinnedLmsSignatureV2 { pubkey, signature } => (Ok((pubkey, signature)), true),
        PinnedHssSignature { pubkey, signature } => (Err((pubkey, signature)), false),
        PinnedHssSignatureV2 { pubkey, signature } => (Err((pubkey, signature)), true),
    };
    let msg = if v2 {
        st.canonical_lms_signing_message_v2()
    } else {
        st.canonical_lms_signing_message()
    };
    let v = match sig {
        Ok((pk, s)) => verify_lms_signature(pk, s, &msg).map(Verd::LmsVerified),
        Err((pk, s)) => verify_hss_signature(pk, &msg, s).map(Verd::HssVerified),
    }
    .k(K::LmsSignatureInvalid)?;
    Ok(Cv(st, v))
}
