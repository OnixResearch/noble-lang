#![forbid(unsafe_code)]
use crate::{
    option_b_dag::t::{der_c, der_eq, im, vec, String, B, B3, O, S as Set, U, V},
    pqc_lms::*,
    recipe::*,
};
use alloc::borrow::ToOwned;
use noble_pcc_elf_core::{
    elf64_loader::*, nld1_nfat_core::*, npkg_header_core::*,
    npkg_v3_seal_core::verify_npkg_v3_symbol_in_exec_bounds,
};
macro_rules! pub_consts {
    ($($t:ty: $($n:ident = $v:expr),+ $(,)?);+ $(;)?) => {
        $($(pub const $n: $t = $v;)+)+
    };
}
pub(crate) use pub_consts;
pub_consts! {
    [u8; 8]:
        NPKG_MAGIC = *b"NPKG\x01\x00\x00\x00",
        NPKG_MAGIC_V2 = *b"NPKG\x02\x00\x00\x00",
        NFAT_PAYLOAD_MAGIC = *b"NFAT\x01\x00\x00\x00";
    u32:
        NPKG_VERSION = 1,
        NPKG_VERSION_V2 = 2,
        NPKG_MAX_SYMBOLS = 4096,
        NPKG_FLAG_HAS_EXEC_TEXT = 1,
        NPKG_FLAG_HAS_WITNESS = 2,
        NPKG_FLAG_HAS_APPROVAL = 4,
        NPKG_FLAG_ELF_EXEC = 8,
        NPKG_FLAG_ELF_DYN = 16,
        NPKG_FLAG_FAT_MULTI_ISA = 32,
        NPKG_KNOWN_FLAGS_MASK = 0x3f;
    U:
        NPKG_HEADER_SIZE = 512,
        NPKG_HEADER_HASH_COVERED = 480,
        NPKG_SYMTAB_ENTRY_SIZE = 128,
        NPKG_SYM_NAME_MAX = 64,
        NPKG_SYM_ISA_MAX = 48,
        NPKG_MAX_ISA_SLICES = 16,
        NFAT_PAYLOAD_HEADER_SIZE = 16,
        NFAT_SLICE_RECORD_SIZE = 64;
    u64:
        NPKG_PAGE_SIZE = 4096,
        NPKG_MAX_METADATA_BYTES = 16 * 1024 * 1024,
        NPKG_MAX_FILE_BYTES = 256 * 1024 * 1024;
}
pub_strs!(
    NPKG_LMS_SIGNING_DOMAIN = "noble-lms-npkg/v1",
    NPKG_LMS_SIGNING_DOMAIN_V2 = "noble-lms-npkg/v2",
);
const _: () = assert!(
    NFAT_PAYLOAD_HEADER_SIZE == NFAT_HEADER_BYTES
        && NFAT_SLICE_RECORD_SIZE == NFAT_RECORD_BYTES
        && NPKG_MAX_ISA_SLICES == MAX_NFAT_SLICES as U
        && NFAT_PAYLOAD_MAGIC[0] == NFAT_MAGIC[0]
        && NFAT_PAYLOAD_MAGIC[7] == NFAT_MAGIC[7]
);
macro_rules! core_errs {
    ($($v:ident => $c:ident),* $(,)?) => {
        define_kind_enum!(NpkgCoreErrorKind { $($v => concat!("E_NPKG_CORE_", stringify!($c))),* });
    };
}
core_errs!(
    TooShort => TOO_SHORT,
    TooLarge => TOO_LARGE,
    BadMagic => BAD_MAGIC,
    BadVersion => BAD_VERSION,
    UnknownFlags => UNKNOWN_FLAGS,
    NonZeroReserved => NONZERO_RESERVED,
    FlagMismatch => FLAG_MISMATCH,
    LengthMismatch => LENGTH_MISMATCH,
    HeaderHashMismatch => HEADER_HASH_MISMATCH,
    BadSymtab => BAD_SYMTAB,
    SectionOob => SECTION_OOB,
    Unaligned => UNALIGNED,
    Overlap => OVERLAP,
    PaddingTamper => PADDING_TAMPER,
    SectionHashMismatch => SECTION_HASH_MISMATCH,
    ArtifactHashMismatch => ARTIFACT_HASH_MISMATCH,
    BadSymbol => BAD_SYMBOL,
    SymbolForged => SYMBOL_FORGED,
    DuplicateSymbol => DUPLICATE_SYMBOL,
    UnknownIsa => UNKNOWN_ISA,
    InvalidFat => INVALID_FAT,
    DuplicateIsaProfile => DUPLICATE_ISA_PROFILE,
    SliceHashMismatch => SLICE_HASH_MISMATCH,
    SpecIdMismatch => SPEC_ID_MISMATCH,
    ExecTextHashMismatch => EXEC_TEXT_HASH_MISMATCH,
    LmsSignatureInvalid => LMS_SIGNATURE_INVALID,
);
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
const HSZ: U = NPKG_HEADER_SIZE;
der_c! {
    pub enum NpkgContainerFormat { SingleIsaV1, FatMultiIsaV1, FatMultiIsaV2 }
    #[repr(u8)]
    pub enum NpkgFatLayoutMode { SingleIsa = 0, FatMultiIsa = 1 }
    #[repr(u8)]
    pub enum NpkgElfKind { Exec = 0, Dyn = 1 }
    pub(crate) struct CommonNpkgSlices<'a> {
        pub symtab: &'a [u8],
        pub metadata: &'a [u8],
        pub exec_text: &'a [u8],
        pub payload: &'a [u8],
        pub witness: &'a [u8],
        pub approval: &'a [u8],
        pub extra: &'a [u8],
    }
}
macro_rules! isa_profiles {
    ($($v:ident = $id:literal => $s:literal),+ $(,)?) => {
        der_c! {
            #[repr(u32)]
            #[derive(PartialOrd, Ord, Hash)]
            pub enum NpkgCoreIsaProfile { $($v = $id),+ }
        }
        impl_str_enum!(NpkgCoreIsaProfile, as_str, parse_opt parse_strict { $($v => $s),+ });
        impl Isa {
            cim!(val s; pub wire_id() -> u32 => s as u32);
            pub const fn from_wire_id(id: u32) -> O<Self> {
                match id { $($id => Some(Self::$v),)+ _ => None }
            }
        }
    };
}
isa_profiles!(
    X86_64Avx512Vl = 1 => "x86_64-avx512vl",
    X86_64Avx2 = 2 => "x86_64-avx2",
    X86_64Baseline = 3 => "x86_64-baseline",
    Aarch64Neon = 4 => "aarch64-neon",
    Wasm32 = 5 => "wasm32",
    Riscv64 = 6 => "riscv64",
);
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
    pub struct NpkgStructuralView<'a> {
        format: Fmt,
        elf_kind: Ek,
        h: Hdr,
        s: CommonNpkgSlices<'a>,
        symbols: V<Sym>,
        fat_slices: V<Fat<'a>>,
    }
}
impl Fmt {
    cim! {
        val f;
        pub layout_mode() -> Lay => match f { Self::SingleIsaV1 => Lay::SingleIsa, _ => Lay::FatMultiIsa };
        pub is_fat_multi_isa() -> B => !matches!(f, Self::SingleIsaV1);
    }
}
impl Lay {
    cim!(val s; pub wire_byte() -> u8 => s as u8);
    pub const fn from_is_fat_flag(f: u32) -> Self {
        if (f & NPKG_FLAG_FAT_MULTI_ISA) != 0 {
            Self::FatMultiIsa
        } else {
            Self::SingleIsa
        }
    }
}
impl Ek {
    cim!(val s; pub wire_byte() -> u8 => s as u8);
}
impl Isa {
    pub(crate) fn parse_relaxed(r: &str) -> O<Self> {
        use Isa::*;
        Self::parse_strict(r).or_else(|| {
            let pre = |p: &str| r == p || r.strip_prefix(p).is_some_and(|t| t.starts_with('+'));
            if pre("x86_64") {
                Some(if r.contains("avx512") {
                    X86_64Avx512Vl
                } else if r.contains("avx2") {
                    X86_64Avx2
                } else {
                    X86_64Baseline
                })
            } else if pre("aarch64") {
                Some(Aarch64Neon)
            } else {
                (pre("riscv64") || r.starts_with("riscv64-")).then_some(Riscv64)
            }
        })
    }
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
macro_rules! def_lms_inputs {
    ($($t:tt)*) => { $crate::npkg_core::lms_base! { d $($t)* } };
}
macro_rules! npkg_lms_msg {
    ($($t:tt)*) => { $crate::npkg_core::lms_base!(m $($t)*) };
}
macro_rules! lms_inputs_from_hdr {
    ($($t:tt)*) => { $crate::npkg_core::lms_base!(h $($t)*) };
}
pub(crate) use {def_lms_inputs, lms_base, lms_inputs_from_hdr, npkg_lms_msg};
def_lms_inputs!(NpkgLmsSigningInputs { layout: Lay });
def_lms_inputs!(NpkgLmsSigningInputsV2 {
    approval_blake3: B3,
    layout: Lay,
    elf_kind: Ek,
    version: u32
});
pub(crate) fn build_npkg_lms_msg(dom: &str, digs: &[&B3], tail: &[&[u8]]) -> V<u8> {
    let mut m =
        V::with_capacity(dom.len() + 1 + digs.len() * 33 + tail.iter().map(|s| s.len()).sum::<U>());
    m.extend_from_slice(dom.as_bytes());
    m.push(0);
    for d in digs {
        m.extend_from_slice(*d);
        m.push(0);
    }
    tail.iter().for_each(|s| m.extend_from_slice(s));
    m
}
pub fn canonical_npkg_lms_signing_message(i: &L1) -> V<u8> {
    npkg_lms_msg!(
        i,
        L1,
        NPKG_LMS_SIGNING_DOMAIN,
        [],
        [layout],
        &[&[layout.wire_byte()]]
    )
}
pub fn canonical_npkg_lms_signing_message_v2(i: &L2) -> V<u8> {
    npkg_lms_msg!(
        i,
        L2,
        NPKG_LMS_SIGNING_DOMAIN_V2,
        [approval_blake3],
        [layout, elf_kind, version],
        &[
            &[layout.wire_byte(), elf_kind.wire_byte()],
            &version.to_le_bytes()
        ]
    )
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
    (@b $ty:ident <$lt:lifetime> [$($m:ident : $r:ty),+] [$($f:ident),+] [$($s:ident => $sf:ident),*]) => {
        impl<$lt> $ty<$lt> {
            $(pub const fn $m(&self) -> $r { self.h.$m })+
            $(pub const fn $f(&self) -> &B3 { &self.h.$f })+
            $(pub const fn $s(&self) -> &$lt [u8] { self.s.$sf })*
        }
    };
    (@f $ty:ident <$lt:lifetime> [$($m:ident : $r:ty),+] [$($f:ident),+] [$($s:ident => $sf:ident),*]) => {
        impl<$lt> $ty<$lt> {
            $(pub const fn $m(&self) -> $r { self.0.$m() })+
            $(pub const fn $f(&self) -> &B3 { self.0.$f() })+
            $(pub const fn $s(&self) -> &$lt [u8] { self.0.$s() })*
        }
    };
    (@call $k:ident $ty:ident <$lt:lifetime>) => {
        $crate::npkg_core::delegate_npkg_common!(@$k $ty<$lt>
            [version: u32, flags: u32, exec_text_off: u64, exec_text_len: u64, payload_off: u64, payload_len: u64]
            [spec_id, contract_id, abi_id, artifact_blake3, header_blake3, exec_text_blake3]
            [symtab_slice => symtab, metadata_slice => metadata, payload_slice => payload,
             exec_text_slice => exec_text, witness_slice => witness, approval_slice => approval]
        );
    };
    ($ty:ident <$lt:lifetime>) => {
        $crate::npkg_core::delegate_npkg_common!(@call b $ty<$lt>);
        delegate_getters!($ty<$lt> => h { copy total_file_len: u64 });
    };
}
pub(crate) use delegate_npkg_common;
impl_getters!(Sv<'a> {
    copy format: Fmt,
    copy elf_kind: Ek,
    ref symbols: [Sym],
    ref fat_slices: [Fat<'a>],
});
delegate_npkg_common!(Sv<'a>);
delegate_npkg_common!(@b Sv<'a>
    [symtab_off: u64, symtab_count: u32, metadata_off: u64, metadata_len: u64, witness_off: u64, witness_len: u64, approval_off: u64, approval_len: u64]
    [symtab_blake3, metadata_blake3, payload_blake3, witness_blake3, approval_blake3]
    []
);
impl<'a> Sv<'a> {
    cim!(s; pub is_fat_multi_isa() -> B => s.format.is_fat_multi_isa());
    im! {
        s;
        pub canonical_lms_signing_message() -> V<u8> => canonical_npkg_lms_signing_message(&s.lms_signing_inputs());
        pub canonical_lms_signing_message_v2() -> V<u8> => canonical_npkg_lms_signing_message_v2(&s.lms_signing_inputs_v2());
        pub lms_signing_inputs() -> L1 => lms_inputs_from_hdr!(L1, s.h, { layout: s.format.layout_mode() });
        pub lms_signing_inputs_v2() -> L2 => lms_inputs_from_hdr!(L2, s.h, {
            approval_blake3: s.h.approval_blake3, layout: s.format.layout_mode(), elf_kind: s.elf_kind, version: s.h.version,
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
pub(crate) fn read_arr_with<const N: U, E>(
    b: &[u8],
    o: U,
    mk: impl FnOnce() -> E,
) -> Result<[u8; N], E> {
    let mut out = [0u8; N];
    out.copy_from_slice(o.checked_add(N).and_then(|e| b.get(o..e)).ok_or_else(mk)?);
    Ok(out)
}
macro_rules! define_raw_hdr {
    (@t m) => { [u8; 8] };
    (@t h) => { B3 };
    (@t d) => { u32 };
    (@t q) => { u64 };
    (@r d $b:expr, $o:literal, $mk:expr) => { read_u32_le($b, $o).ok_or_else(&$mk)? };
    (@r q $b:expr, $o:literal, $mk:expr) => { read_u64_le($b, $o).ok_or_else(&$mk)? };
    (@r $a:ident $b:expr, $o:literal, $mk:expr) => { read_arr_with($b, $o, &$mk)? };
    ($($f:ident : $k:ident @ $off:literal),* $(,)?) => {
        der_eq! { pub(crate) struct RawNpkgBaseHeader { $(pub $f: define_raw_hdr!(@t $k),)* } }
        pub(crate) fn parse_npkg_base_header<E>(b: &[u8], mk: impl Fn() -> E) -> Result<Hdr, E> {
            Ok(Hdr { $($f: define_raw_hdr!(@r $k b, $off, mk),)* })
        }
    };
}
define_raw_hdr!(
    magic: m @ 0, version: d @ 8, flags: d @ 12,
    spec_id: h @ 16, contract_id: h @ 48, abi_id: h @ 80, artifact_blake3: h @ 112,
    symtab_off: q @ 144, symtab_count: d @ 152, symtab_entry_size: d @ 156,
    metadata_off: q @ 160, metadata_len: q @ 168,
    payload_off: q @ 176, payload_len: q @ 184,
    exec_text_off: q @ 192, exec_text_len: q @ 200,
    witness_off: q @ 208, witness_len: q @ 216,
    approval_off: q @ 224, approval_len: q @ 232,
    total_file_len: q @ 240, reserved_zero: q @ 248,
    symtab_blake3: h @ 256, metadata_blake3: h @ 288, payload_blake3: h @ 320,
    exec_text_blake3: h @ 352, witness_blake3: h @ 384, approval_blake3: h @ 416,
    slot_448: h @ 448, header_blake3: h @ 480,
);
pub(crate) fn checked_slice_with<'a, E>(
    b: &'a [u8],
    off: u64,
    len: u64,
    nm: &'static str,
    mk: impl Fn(String) -> E,
) -> Result<&'a [u8], E> {
    let e = || mk(nm.into());
    if len == 0 {
        return if off != 0 { Err(e()) } else { Ok(&[]) };
    }
    let s = U::try_from(off).map_err(|_| e())?;
    b.get(
        s..U::try_from(len)
            .ok()
            .and_then(|n| s.checked_add(n))
            .ok_or_else(e)?,
    )
    .ok_or_else(e)
}
pub(crate) fn decode_nul_padded_with<E>(
    sl: &[u8],
    f: &'static str,
    mk: impl Fn(String) -> E,
) -> Result<String, E> {
    let e = || mk(f.into());
    let nul = sl.iter().position(|&b| b == 0).ok_or_else(e)?;
    ensure!(nul != 0 && sl[nul..].iter().all(|&b| b == 0), e());
    core::str::from_utf8(&sl[..nul])
        .map(ToOwned::to_owned)
        .map_err(|_| e())
}
pub(crate) fn decode_elf_kind_from_flags<E>(f: u32, mk: impl FnOnce() -> E) -> Result<Ek, E> {
    match ((f & NPKG_FLAG_ELF_EXEC) != 0, (f & NPKG_FLAG_ELF_DYN) != 0) {
        (true, false) => Ok(Ek::Exec),
        (false, true) => Ok(Ek::Dyn),
        _ => Err(mk()),
    }
}
impl Hdr {
    im! {
        h;
        pub(crate) check_section_flags_and_sizes(nz: B) -> Result<(), u8> => {
            let (pg, fl) = (|o, l| l != 0 && o % NPKG_PAGE_SIZE == 0, |b, l| ((h.flags & b) != 0) == (l > 0));
            ensure!(h.symtab_entry_size as U == NPKG_SYMTAB_ENTRY_SIZE && h.symtab_count <= NPKG_MAX_SYMBOLS && (!nz || h.symtab_count != 0), 0);
            ensure!(h.metadata_len != 0 && h.metadata_len <= NPKG_MAX_METADATA_BYTES, 1);
            ensure!(pg(h.payload_off, h.payload_len) && pg(h.exec_text_off, h.exec_text_len), 2);
            ensure!(fl(NPKG_FLAG_HAS_EXEC_TEXT, h.exec_text_len) && fl(NPKG_FLAG_HAS_WITNESS, h.witness_len) && fl(NPKG_FLAG_HAS_APPROVAL, h.approval_len), 3);
            Ok(())
        };
    }
}
pub(crate) fn verify_common_npkg_sections<'a, E>(
    b: &'a [u8],
    h: &Hdr,
    hsz: U,
    extra: O<(u64, u64, B3, &'static str)>,
    mk: impl Fn(u8, String) -> E,
) -> Result<CommonNpkgSlices<'a>, E> {
    let e = |k| mk(k, String::new());
    let slen = (h.symtab_count as u64)
        .checked_mul(h.symtab_entry_size as u64)
        .ok_or_else(|| e(0))?;
    let sp = [
        (h.symtab_off, slen, h.symtab_blake3),
        (h.metadata_off, h.metadata_len, h.metadata_blake3),
        (h.exec_text_off, h.exec_text_len, h.exec_text_blake3),
        (h.payload_off, h.payload_len, h.payload_blake3),
        (h.witness_off, h.witness_len, h.witness_blake3),
        (h.approval_off, h.approval_len, h.approval_blake3),
    ];
    let (mut regs, mut sl) = (vec![(0usize, hsz)], [&b""[..]; 7]);
    for (i, (o, l, _, nm)) in sp
        .iter()
        .map(|&(o, l, d)| (o, l, d, ""))
        .chain(extra)
        .enumerate()
    {
        sl[i] = checked_slice_with(b, o, l, nm, |m| mk(0, m))?;
        if l > 0 {
            regs.push((o as U, o as U + l as U));
        }
    }
    regs.sort_unstable();
    let mut cur = 0;
    for &(s, end) in regs.iter().chain([&(b.len(), b.len())]) {
        ensure!(s >= cur, e(1));
        ensure!(b[cur..s].iter().all(|&x| x == 0), e(2));
        cur = end;
    }
    for (i, exp) in sp.iter().map(|x| x.2).chain(extra.map(|x| x.2)).enumerate() {
        ensure!(ct_root_eq(&blake3_bytes(sl[i]), &exp), e(3));
    }
    ensure!(ct_root_eq(&h.artifact_blake3, &h.payload_blake3), e(4));
    let [symtab, metadata, exec_text, payload, witness, approval, extra] = sl;
    Ok(CommonNpkgSlices {
        symtab,
        metadata,
        exec_text,
        payload,
        witness,
        approval,
        extra,
    })
}
pub(crate) fn decode_npkg_symtab<E>(
    st: &[u8],
    h: &Hdr,
    hlen: u64,
    lay: Lay,
    strict: B,
    mk: impl Fn(u8, String) -> E,
) -> Result<(V<Sym>, V<Isa>), E> {
    let me = |k| mk(k, String::new());
    let u = |v: u64| U::try_from(v).map_err(|_| me(1));
    let dn = |sl| decode_nul_padded_with(sl, "", |m| mk(0, m));
    let (n, elen) = (h.symtab_count as U, u(h.exec_text_len)?);
    let (mut syms, mut ps, mut seen) = (vec![], vec![], Set::new());
    for e in st.chunks_exact(NPKG_SYMTAB_ENTRY_SIZE).take(n) {
        let name = dn(&e[0..NPKG_SYM_NAME_MAX])?;
        let [off, sz, stk, res] =
            [64, 68, 72, 76].map(|o| read_u32_le(e, o).unwrap_or(u32::from(o == 76)));
        ensure!(res == 0 && sz != 0, me(0));
        validate_npkg_header_geometry(
            h.total_file_len,
            hlen,
            h.exec_text_off,
            h.exec_text_len,
            off as u64,
            sz as u64,
        )
        .map_err(|_| me(1))?;
        verify_npkg_v3_symbol_in_exec_bounds(u(off as u64)?, u(sz as u64)?, elen)
            .map_err(|_| me(1))?;
        let isa = dn(&e[80..80 + NPKG_SYM_ISA_MAX])?;
        let prof = Isa::parse_relaxed(&isa);
        ensure!(!strict || prof.is_some(), me(3));
        if let Some(ti) = match prof {
            Some(Isa::Riscv64) => Some(TargetIsa::Riscv64),
            Some(Isa::Aarch64Neon) if strict => Some(TargetIsa::Aarch64),
            _ => None,
        } {
            validate_isa_code_slice(ti, off as u64, sz as u64, h.exec_text_len)
                .map_err(|_| me(2))?;
        }
        let fat = lay == Lay::FatMultiIsa;
        ensure!(
            if fat {
                Isa::parse_strict(&isa).is_some()
            } else {
                !strict || ps.first().is_none_or(|&fp| Some(fp) == prof)
            },
            me(3)
        );
        ensure!(
            seen.insert((name.clone(), if fat { isa.clone() } else { String::new() })),
            me(4)
        );
        ps.extend(prof);
        syms.push(Sym(name, off, sz, stk, isa));
    }
    Ok((syms, ps))
}
pub(crate) fn decode_nfat_entries_with_hdr<'a, E>(
    pay: &'a [u8],
    cnt: u32,
    dend: U,
    mn: impl Fn(NfatCoreError, &'static str) -> E,
    me: impl Fn(u8, String) -> E,
) -> Result<V<Fat<'a>>, E> {
    let err = |k| me(k, String::new());
    let (n, mut es, mut mt) = (U::try_from(cnt).map_err(|_| err(0))?, vec![], vec![]);
    for i in 0..n {
        let e = parse_nfat_slice_record(pay, i, cnt).map_err(|x| mn(x, ""))?;
        mt.push((
            Isa::from_wire_id(e.isa_wire_id).ok_or_else(|| err(1))?,
            read_arr_with(pay, NFAT_HEADER_BYTES + i * NFAT_RECORD_BYTES + 32, || {
                err(0)
            })?,
        ));
        es.push(e);
    }
    verify_nfat_slice_table_and_zero_gaps(pay, dend, &es, NFAT_SLICE_ALIGN_8, pay.len() as u64)
        .map_err(|x| mn(x, ""))?;
    es.into_iter()
        .zip(mt)
        .map(|(e, (ip, ab))| {
            let ps = checked_slice_with(pay, e.offset, e.len, "", |m| me(0, m))?;
            ensure!(ct_root_eq(&blake3_bytes(ps), &ab), err(2));
            Ok(Fat(ip, e.offset, e.len, ab, ps))
        })
        .collect()
}
fn map_nfat_err(e: NfatCoreError, _: &'static str) -> Nce {
    use NfatCoreError::*;
    Nce::ke(match e {
        EmptySlice | SliceOverflow | SliceExceedsPayload => K::SectionOob,
        SliceOverlapsDirectory | SliceOrderOrOverlap => K::Overlap,
        SliceMisaligned => K::Unaligned,
        DuplicateIsaWireId => K::DuplicateIsaProfile,
        NonZeroPaddingByte => K::PaddingTamper,
        _ => K::InvalidFat,
    })
}
pub fn verify_npkg_structural_bytes<'a>(b: &'a [u8]) -> R<Sv<'a>> {
    use K::*;
    let km = |ks: &'static [K]| move |c: u8, _| Nce::ke(ks[c as U]);
    ck!(b.len() >= HSZ, TooShort);
    let flen = u64::try_from(b.len()).ek(TooLarge)?;
    ck!(flen <= NPKG_MAX_FILE_BYTES, TooLarge);
    let h = parse_npkg_base_header(b, || Nce::ke(TooShort))?;
    let lay = Lay::from_is_fat_flag(h.flags);
    let format = match (h.magic, h.version, lay) {
        (NPKG_MAGIC, 1, Lay::SingleIsa) => Fmt::SingleIsaV1,
        (NPKG_MAGIC, 1, Lay::FatMultiIsa) => Fmt::FatMultiIsaV1,
        (NPKG_MAGIC_V2, 2, Lay::FatMultiIsa) => Fmt::FatMultiIsaV2,
        (NPKG_MAGIC_V2, 2, Lay::SingleIsa) => return Err(Nce::ke(FlagMismatch)),
        (NPKG_MAGIC | NPKG_MAGIC_V2, _, _) => return Err(Nce::ke(BadVersion)),
        _ => return Err(Nce::ke(BadMagic)),
    };
    ck!((h.flags & !NPKG_KNOWN_FLAGS_MASK) == 0, UnknownFlags);
    ck!(h.reserved_zero == 0 && !nz32(&h.slot_448), NonZeroReserved);
    let elf_kind = decode_elf_kind_from_flags(h.flags, || Nce::ke(FlagMismatch))?;
    ck!(h.total_file_len == flen, LengthMismatch);
    ck!(
        ct_root_eq(
            &blake3_bytes(&b[..NPKG_HEADER_HASH_COVERED]),
            &h.header_blake3
        ),
        HeaderHashMismatch
    );
    h.check_section_flags_and_sizes(false)
        .map_err(|c| Nce::ke([BadSymtab, SectionOob, Unaligned, FlagMismatch][c as U]))?;
    validate_npkg_file_sections_disjoint(
        flen,
        HSZ as u64,
        h.payload_off,
        h.payload_len,
        h.exec_text_off,
        h.exec_text_len,
    )
    .map_err(|e| {
        use NpkgHeaderCoreError::*;
        Nce::ke(match e {
            InvalidHeaderLen | HeaderExceedsFile => TooShort,
            PayloadOverlapsHeader | ExecTextOverlapsHeader | PayloadExecTextOverlap => Overlap,
            _ => SectionOob,
        })
    })?;
    let s = verify_common_npkg_sections(
        b,
        &h,
        HSZ,
        None,
        km(&[
            SectionOob,
            Overlap,
            PaddingTamper,
            SectionHashMismatch,
            ArtifactHashMismatch,
        ]),
    )?;
    let (symbols, _) = decode_npkg_symtab(
        s.symtab,
        &h,
        HSZ as u64,
        lay,
        false,
        km(&[
            BadSymbol,
            SymbolForged,
            Unaligned,
            UnknownIsa,
            DuplicateSymbol,
        ]),
    )?;
    let fat_slices = if lay == Lay::SingleIsa {
        vec![]
    } else {
        let hdr = parse_nfat_header(s.payload).map_err(|e| map_nfat_err(e, ""))?;
        let rs = decode_nfat_entries_with_hdr(
            s.payload,
            hdr.slice_count,
            hdr.dir_end,
            map_nfat_err,
            km(&[SectionOob, UnknownIsa, SliceHashMismatch]),
        )?;
        for r in &rs {
            if r.0 == Isa::Riscv64 && r.4.starts_with(&ELF_MAGIC) {
                parse_elf64_header_for_isa(r.4, TargetIsa::Riscv64).ek(UnknownIsa)?;
            }
        }
        rs
    };
    Ok(Sv {
        format,
        elf_kind,
        h,
        s,
        symbols,
        fat_slices,
    })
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
            for (a, e, k) in [
                (st.spec_id(), Some(sp), K::SpecIdMismatch),
                (st.exec_text_blake3(), Some(ex), K::ExecTextHashMismatch),
                (st.artifact_blake3(), ar.as_ref(), K::ArtifactHashMismatch),
            ] {
                ck!(e.is_none_or(|x| ct_root_eq(a, x)), k);
            }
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
    .ek(K::LmsSignatureInvalid)?;
    Ok(Cv(st, v))
}
