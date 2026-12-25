#![forbid(unsafe_code)]
use crate::{pqc_lms::*, recipe::*};
use alloc::{borrow::ToOwned, collections::BTreeSet as Set, format, string::String, vec, vec::Vec};
use noble_pcc_elf_core::{
    elf64_loader::*, nld1_nfat_core::*, npkg_header_core::*,
    npkg_v3_seal_core::verify_npkg_v3_symbol_in_exec_bounds,
};
macro_rules! pub_consts {
    ($($t:ty: $($n:ident = $v:expr),+ $(,)?);+ $(;)?) => {
        $($(pub const $n: $t = $v;)+)+
    };
}
pub_consts! {
    [u8; 8]:
        NPKG_MAGIC = *b"NPKG\x01\x00\x00\x00",
        NPKG_MAGIC_V2 = *b"NPKG\x02\x00\x00\x00",
        NFAT_PAYLOAD_MAGIC = *b"NFAT\x01\x00\x00\x00";
    u32:
        NPKG_VERSION = 1,
        NPKG_VERSION_V2 = 2,
        NPKG_MAX_SYMBOLS = 4096,
        NPKG_FLAG_HAS_EXEC_TEXT = 1 << 0,
        NPKG_FLAG_HAS_WITNESS = 1 << 1,
        NPKG_FLAG_HAS_APPROVAL = 1 << 2,
        NPKG_FLAG_ELF_EXEC = 1 << 3,
        NPKG_FLAG_ELF_DYN = 1 << 4,
        NPKG_FLAG_FAT_MULTI_ISA = 1 << 5,
        NPKG_KNOWN_FLAGS_MASK = 0x3f;
    usize:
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
        && NPKG_MAX_ISA_SLICES == MAX_NFAT_SLICES as usize
        && NFAT_PAYLOAD_MAGIC[0] == NFAT_MAGIC[0]
        && NFAT_PAYLOAD_MAGIC[7] == NFAT_MAGIC[7]
        && NPKG_KNOWN_FLAGS_MASK
            == (NPKG_FLAG_HAS_EXEC_TEXT
                | NPKG_FLAG_HAS_WITNESS
                | NPKG_FLAG_HAS_APPROVAL
                | NPKG_FLAG_ELF_EXEC
                | NPKG_FLAG_ELF_DYN
                | NPKG_FLAG_FAT_MULTI_ISA)
);
macro_rules! core_errs {
    ($($v:ident => $c:ident),* $(,)?) => {
        define_kind_enum!(NpkgCoreErrorKind {
            $($v => concat!("E_NPKG_CORE_", stringify!($c))),*
        });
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
type CoreRes<T> = Result<T, NpkgCoreError>;
type B3 = [u8; 32];
type Fmt = NpkgContainerFormat;
type Ek = NpkgElfKind;
type Verd = NpkgAuthVerdict;
type Sym = NpkgFlatSymbolEntry;
type Fat<'a> = NpkgFatSliceRecord<'a>;
type Hdr = RawNpkgBaseHeader;
use NpkgCoreErrorKind as K;
use NpkgCoreIsaProfile as Isa;
use NpkgFatLayoutMode as Lay;
macro_rules! cerr {
    ($k:expr, $m:expr) => {
        NpkgCoreError::new($k, $m)
    };
}
macro_rules! req_c {
    ($c:expr, $k:expr, $m:expr) => {
        ensure!($c, cerr!($k, $m))
    };
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgContainerFormat {
    SingleIsaV1,
    FatMultiIsaV1,
    FatMultiIsaV2,
}
impl Fmt {
    pub const fn layout_mode(self) -> Lay {
        match self {
            Self::SingleIsaV1 => Lay::SingleIsa,
            Self::FatMultiIsaV1 | Self::FatMultiIsaV2 => Lay::FatMultiIsa,
        }
    }
    pub const fn is_fat_multi_isa(self) -> bool {
        !matches!(self, Self::SingleIsaV1)
    }
}
macro_rules! u8_wire_enum {
    ($(pub enum $ty:ident { $($v:ident = $n:literal),+ $(,)? })+) => {
        $(
            #[repr(u8)]
            #[derive(Clone, Copy, Debug, PartialEq, Eq)]
            pub enum $ty { $($v = $n),+ }
            impl $ty {
                pub const fn wire_byte(self) -> u8 {
                    self as u8
                }
            }
        )+
    };
}
u8_wire_enum! {
    pub enum NpkgFatLayoutMode { SingleIsa = 0, FatMultiIsa = 1 }
    pub enum NpkgElfKind { Exec = 0, Dyn = 1 }
}
impl Lay {
    pub const fn from_is_fat_flag(f: u32) -> Self {
        if (f & NPKG_FLAG_FAT_MULTI_ISA) != 0 {
            Self::FatMultiIsa
        } else {
            Self::SingleIsa
        }
    }
}
#[repr(u32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NpkgCoreIsaProfile {
    X86_64Avx512Vl = 1,
    X86_64Avx2 = 2,
    X86_64Baseline = 3,
    Aarch64Neon = 4,
    Wasm32 = 5,
    Riscv64 = 6,
}
impl_str_enum!(NpkgCoreIsaProfile, as_str, parse_opt parse_strict {
    X86_64Avx512Vl => "x86_64-avx512vl",
    X86_64Avx2 => "x86_64-avx2",
    X86_64Baseline => "x86_64-baseline",
    Aarch64Neon => "aarch64-neon",
    Wasm32 => "wasm32",
    Riscv64 => "riscv64",
});
impl Isa {
    pub const fn wire_id(self) -> u32 {
        self as u32
    }
    pub const fn from_wire_id(id: u32) -> Option<Self> {
        const ALL: [Isa; 6] = [
            Isa::X86_64Avx512Vl,
            Isa::X86_64Avx2,
            Isa::X86_64Baseline,
            Isa::Aarch64Neon,
            Isa::Wasm32,
            Isa::Riscv64,
        ];
        if id >= 1 && id <= 6 {
            Some(ALL[(id - 1) as usize])
        } else {
            None
        }
    }
    pub(crate) fn parse_relaxed(r: &str) -> Option<Self> {
        Self::parse_strict(r).or_else(|| {
            let pre = |p: &str| r == p || r.strip_prefix(p).is_some_and(|t| t.starts_with('+'));
            if pre("x86_64") {
                Some(if r.contains("avx512") {
                    Self::X86_64Avx512Vl
                } else if r.contains("avx2") {
                    Self::X86_64Avx2
                } else {
                    Self::X86_64Baseline
                })
            } else if pre("aarch64") {
                Some(Self::Aarch64Neon)
            } else {
                (pre("riscv64") || r.starts_with("riscv64-")).then_some(Self::Riscv64)
            }
        })
    }
}
macro_rules! lms_base {
    (@d [$($b:ident),+] $n:ident { $($f:ident : $t:ty),* $(,)? }) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct $n { $(pub $b: [u8; 32],)+ $(pub $f: $t,)* }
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
macro_rules! def_lms_inputs {
    ($($t:tt)*) => { $crate::npkg_core::lms_base!{d $($t)*} };
}
macro_rules! npkg_lms_msg {
    ($($t:tt)*) => { $crate::npkg_core::lms_base!(m $($t)*) };
}
macro_rules! lms_inputs_from_hdr {
    ($($t:tt)*) => { $crate::npkg_core::lms_base!(h $($t)*) };
}
pub(crate) use {def_lms_inputs, lms_inputs_from_hdr, npkg_lms_msg};
def_lms_inputs!(NpkgLmsSigningInputs { layout: Lay });
def_lms_inputs!(NpkgLmsSigningInputsV2 {
    approval_blake3: B3,
    layout: Lay,
    elf_kind: Ek,
    version: u32,
});
pub(crate) fn build_npkg_lms_msg(dom: &str, digs: &[&B3], tail: &[&[u8]]) -> Vec<u8> {
    let tlen: usize = tail.iter().map(|s| s.len()).sum();
    let mut m = Vec::with_capacity(dom.len() + 1 + digs.len() * 33 + tlen);
    m.extend_from_slice(dom.as_bytes());
    m.push(0);
    for d in digs {
        m.extend_from_slice(*d);
        m.push(0);
    }
    for s in tail {
        m.extend_from_slice(s);
    }
    m
}
pub fn canonical_npkg_lms_signing_message(i: &NpkgLmsSigningInputs) -> Vec<u8> {
    npkg_lms_msg!(
        i,
        NpkgLmsSigningInputs,
        NPKG_LMS_SIGNING_DOMAIN,
        [],
        [layout],
        &[&[layout.wire_byte()]]
    )
}
pub fn canonical_npkg_lms_signing_message_v2(i: &NpkgLmsSigningInputsV2) -> Vec<u8> {
    npkg_lms_msg!(
        i,
        NpkgLmsSigningInputsV2,
        NPKG_LMS_SIGNING_DOMAIN_V2,
        [approval_blake3],
        [layout, elf_kind, version],
        &[
            &[layout.wire_byte(), elf_kind.wire_byte()],
            &version.to_le_bytes()
        ]
    )
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgCoreAuth<'a> {
    KeylessBlake3Pin {
        expected_spec_id: B3,
        expected_exec_text_blake3: B3,
        expected_artifact_blake3: Option<B3>,
    },
    PinnedLmsSignature {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
    },
    PinnedHssSignature {
        pubkey: &'a HssPublicKey,
        signature: &'a HssSignature,
    },
    PinnedLmsSignatureV2 {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
    },
    PinnedHssSignatureV2 {
        pubkey: &'a HssPublicKey,
        signature: &'a HssSignature,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgAuthVerdict {
    Unauthenticated,
    KeylessBlake3Pin,
    LmsVerified(VerifiedLmsSignature),
    HssVerified(VerifiedHssAudit),
}
sealed_record! {
    pub struct NpkgFlatSymbolEntry {
        ref name: String => str,
        copy exec_offset: u32,
        copy size_bytes: u32,
        copy stack_bound_bytes: u32,
        ref isa: String => str,
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgFatSliceRecord<'a> {
    pub(crate) isa_profile: Isa,
    pub(crate) payload_offset: u64,
    pub(crate) payload_size_bytes: u64,
    pub(crate) artifact_blake3: B3,
    pub(crate) payload_slice: &'a [u8],
}
impl_getters!(NpkgFatSliceRecord<'a> {
    copy isa_profile: Isa,
    copy payload_offset: u64,
    copy payload_size_bytes: u64,
    cref artifact_blake3: B3,
    copy payload_slice: &'a [u8],
});
macro_rules! delegate_npkg_common {
    (@body $k:ident $ty:ident <$lt:lifetime> $h:ident $s:ident) => {
        delegate_npkg_common!(@emit $k $ty<$lt> $h [
            copy version: u32, copy flags: u32,
            cref spec_id: [u8; 32], cref contract_id: [u8; 32], cref abi_id: [u8; 32],
            cref artifact_blake3: [u8; 32], cref header_blake3: [u8; 32], cref exec_text_blake3: [u8; 32],
            copy exec_text_off: u64, copy exec_text_len: u64, copy payload_off: u64, copy payload_len: u64,
        ]);
        delegate_npkg_common!(@emit $k $ty<$lt> $s [
            copy symtab_slice => symtab: &$lt [u8],
            copy metadata_slice => metadata: &$lt [u8],
            copy payload_slice => payload: &$lt [u8],
            copy exec_text_slice => exec_text: &$lt [u8],
            copy witness_slice => witness: &$lt [u8],
            copy approval_slice => approval: &$lt [u8],
        ]);
    };
    (@emit fld $ty:ident <$lt:lifetime> $sub:ident [$($t:tt)*]) => {
        delegate_getters!($ty<$lt> => $sub { $($t)* });
    };
    (@emit fwd $ty:ident <$lt:lifetime> $sub:ident [$($k:ident $m:ident $(=> $f:ident)? : $r:ty),* $(,)?]) => {
        impl<$lt> $ty<$lt> {
            $(delegate_npkg_common!(@m $k $sub $m : $r);)*
        }
    };
    (@m copy $s:ident $m:ident : $r:ty) => { pub const fn $m(&self) -> $r { self.$s.$m() } };
    (@m cref $s:ident $m:ident : $r:ty) => { pub const fn $m(&self) -> &$r { self.$s.$m() } };
    ($ty:ident <$lt:lifetime>) => {
        $crate::npkg_core::delegate_npkg_common!(@body fld $ty<$lt> h s);
        delegate_getters!($ty<$lt> => h { copy total_file_len: u64 });
    };
    (@fwd $ty:ident <$lt:lifetime> => $sub:ident) => {
        $crate::npkg_core::delegate_npkg_common!(@body fwd $ty<$lt> $sub $sub);
    };
}
pub(crate) use delegate_npkg_common;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgStructuralView<'a> {
    format: Fmt,
    elf_kind: Ek,
    h: Hdr,
    s: CommonNpkgSlices<'a>,
    symbols: Vec<Sym>,
    fat_slices: Vec<Fat<'a>>,
}
impl_getters!(NpkgStructuralView<'a> {
    copy format: Fmt,
    copy elf_kind: Ek,
    ref symbols: [Sym],
    ref fat_slices: [Fat<'a>],
});
delegate_npkg_common!(NpkgStructuralView<'a>);
delegate_getters!(NpkgStructuralView<'a> => h {
    cref symtab_blake3: B3,
    cref metadata_blake3: B3,
    cref payload_blake3: B3,
    cref witness_blake3: B3,
    cref approval_blake3: B3,
    copy symtab_off: u64,
    copy symtab_count: u32,
    copy metadata_off: u64,
    copy metadata_len: u64,
    copy witness_off: u64,
    copy witness_len: u64,
    copy approval_off: u64,
    copy approval_len: u64,
});
impl<'a> NpkgStructuralView<'a> {
    pub const fn is_fat_multi_isa(&self) -> bool {
        self.format.is_fat_multi_isa()
    }
    pub fn canonical_lms_signing_message(&self) -> Vec<u8> {
        canonical_npkg_lms_signing_message(&self.lms_signing_inputs())
    }
    pub fn canonical_lms_signing_message_v2(&self) -> Vec<u8> {
        canonical_npkg_lms_signing_message_v2(&self.lms_signing_inputs_v2())
    }
    pub fn lms_signing_inputs(&self) -> NpkgLmsSigningInputs {
        lms_inputs_from_hdr!(NpkgLmsSigningInputs, self.h, { layout: self.format.layout_mode() })
    }
    pub fn lms_signing_inputs_v2(&self) -> NpkgLmsSigningInputsV2 {
        lms_inputs_from_hdr!(NpkgLmsSigningInputsV2, self.h, {
            approval_blake3: self.h.approval_blake3,
            layout: self.format.layout_mode(),
            elf_kind: self.elf_kind,
            version: self.h.version,
        })
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgContainerView<'a> {
    structure: NpkgStructuralView<'a>,
    auth_verdict: Verd,
}
impl_getters!(NpkgContainerView<'a> {
    cref structure: NpkgStructuralView<'a>,
    cref auth_verdict: Verd,
});
delegate_npkg_common!(@fwd NpkgContainerView<'a> => structure);
delegate_getters!(NpkgContainerView<'a> => structure {
    const format: Fmt,
    const elf_kind: Ek,
    const is_fat_multi_isa: bool,
    fn symbols: &[Sym],
    fn fat_slices: &[Fat<'a>],
});
pub(crate) fn read_arr_with<const N: usize, E>(
    b: &[u8],
    o: usize,
    mk: impl FnOnce() -> E,
) -> Result<[u8; N], E> {
    let mut out = [0u8; N];
    out.copy_from_slice(o.checked_add(N).and_then(|e| b.get(o..e)).ok_or_else(mk)?);
    Ok(out)
}
macro_rules! define_raw_hdr {
    (@t a8) => { [u8; 8] };
    (@t a32) => { B3 };
    (@t $t:ty) => { $t };
    (@r a8 $b:expr, $o:literal, $mk:expr) => { read_arr_with::<8, _>($b, $o, &$mk)? };
    (@r a32 $b:expr, $o:literal, $mk:expr) => { read_arr_with::<32, _>($b, $o, &$mk)? };
    (@r u32 $b:expr, $o:literal, $mk:expr) => { read_u32_le($b, $o).ok_or_else(&$mk)? };
    (@r u64 $b:expr, $o:literal, $mk:expr) => { read_u64_le($b, $o).ok_or_else(&$mk)? };
    ($($f:ident : $k:ident @ $off:literal),* $(,)?) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub(crate) struct RawNpkgBaseHeader { $(pub $f: define_raw_hdr!(@t $k),)* }
        pub(crate) fn parse_npkg_base_header<E>(b: &[u8], mk: impl Fn() -> E) -> Result<Hdr, E> {
            Ok(Hdr { $($f: define_raw_hdr!(@r $k b, $off, mk),)* })
        }
    };
}
define_raw_hdr!(
    magic: a8 @ 0, version: u32 @ 8, flags: u32 @ 12,
    spec_id: a32 @ 16, contract_id: a32 @ 48, abi_id: a32 @ 80, artifact_blake3: a32 @ 112,
    symtab_off: u64 @ 144, symtab_count: u32 @ 152, symtab_entry_size: u32 @ 156,
    metadata_off: u64 @ 160, metadata_len: u64 @ 168,
    payload_off: u64 @ 176, payload_len: u64 @ 184,
    exec_text_off: u64 @ 192, exec_text_len: u64 @ 200,
    witness_off: u64 @ 208, witness_len: u64 @ 216,
    approval_off: u64 @ 224, approval_len: u64 @ 232,
    total_file_len: u64 @ 240, reserved_zero: u64 @ 248,
    symtab_blake3: a32 @ 256, metadata_blake3: a32 @ 288, payload_blake3: a32 @ 320,
    exec_text_blake3: a32 @ 352, witness_blake3: a32 @ 384, approval_blake3: a32 @ 416,
    slot_448: a32 @ 448, header_blake3: a32 @ 480,
);
pub(crate) fn checked_slice_with<'a, E>(
    b: &'a [u8],
    off: u64,
    len: u64,
    nm: &'static str,
    mk: impl Fn(String) -> E,
) -> Result<&'a [u8], E> {
    if len == 0 {
        return if off != 0 {
            Err(mk(format!("{nm} off")))
        } else {
            Ok(&[])
        };
    }
    let s = usize::try_from(off).map_err(|_| mk(format!("{nm} off")))?;
    b.get(
        s..usize::try_from(len)
            .ok()
            .and_then(|n| s.checked_add(n))
            .ok_or_else(|| mk(format!("{nm} ovf")))?,
    )
    .ok_or_else(|| mk(format!("{nm} OOB")))
}
pub(crate) fn decode_nul_padded_with<E>(
    sl: &[u8],
    f: &'static str,
    mk: impl Fn(String) -> E,
) -> Result<String, E> {
    let nul = sl
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| mk(format!("{f} NUL")))?;
    ensure!(
        nul != 0 && sl[nul..].iter().all(|&b| b == 0),
        mk(format!("{f} pad"))
    );
    core::str::from_utf8(&sl[..nul])
        .map(ToOwned::to_owned)
        .map_err(|_| mk(format!("{f} UTF-8")))
}
pub(crate) fn decode_elf_kind_from_flags<E>(f: u32, mk: impl FnOnce() -> E) -> Result<Ek, E> {
    match ((f & NPKG_FLAG_ELF_EXEC) != 0, (f & NPKG_FLAG_ELF_DYN) != 0) {
        (true, false) => Ok(Ek::Exec),
        (false, true) => Ok(Ek::Dyn),
        _ => Err(mk()),
    }
}
impl Hdr {
    pub(crate) fn check_section_flags_and_sizes(&self, nz: bool) -> Result<(), u8> {
        ensure!(
            self.symtab_entry_size as usize == NPKG_SYMTAB_ENTRY_SIZE
                && self.symtab_count <= NPKG_MAX_SYMBOLS
                && (!nz || self.symtab_count != 0),
            0
        );
        ensure!(
            self.metadata_len != 0 && self.metadata_len <= NPKG_MAX_METADATA_BYTES,
            1
        );
        ensure!(
            self.payload_len != 0
                && self.payload_off % NPKG_PAGE_SIZE == 0
                && self.exec_text_len != 0
                && self.exec_text_off % NPKG_PAGE_SIZE == 0,
            2
        );
        ensure!(
            ((self.flags & NPKG_FLAG_HAS_EXEC_TEXT) != 0) == (self.exec_text_len > 0)
                && ((self.flags & NPKG_FLAG_HAS_WITNESS) != 0) == (self.witness_len > 0)
                && ((self.flags & NPKG_FLAG_HAS_APPROVAL) != 0) == (self.approval_len > 0),
            3
        );
        Ok(())
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct CommonNpkgSlices<'a> {
    pub symtab: &'a [u8],
    pub metadata: &'a [u8],
    pub exec_text: &'a [u8],
    pub payload: &'a [u8],
    pub witness: &'a [u8],
    pub approval: &'a [u8],
    pub extra: &'a [u8],
}
pub(crate) fn verify_common_npkg_sections<'a, E>(
    b: &'a [u8],
    h: &Hdr,
    hsz: usize,
    extra: Option<(u64, u64, B3, &'static str)>,
    mk: impl Fn(u8, String) -> E,
) -> Result<CommonNpkgSlices<'a>, E> {
    let slen = u64::from(h.symtab_count)
        .checked_mul(u64::from(h.symtab_entry_size))
        .ok_or_else(|| mk(0, "symtab ovf".into()))?;
    let sp = [
        (h.symtab_off, slen, h.symtab_blake3, "symtab"),
        (h.metadata_off, h.metadata_len, h.metadata_blake3, "meta"),
        (h.exec_text_off, h.exec_text_len, h.exec_text_blake3, "exec"),
        (h.payload_off, h.payload_len, h.payload_blake3, "pay"),
        (h.witness_off, h.witness_len, h.witness_blake3, "wit"),
        (h.approval_off, h.approval_len, h.approval_blake3, "appr"),
    ];
    let (mut regs, mut sl) = (vec![(0usize, hsz, "hdr")], [&b""[..]; 7]);
    for (i, &(o, l, _, nm)) in sp.iter().chain(&extra).enumerate() {
        sl[i] = checked_slice_with(b, o, l, nm, |m| mk(0, m))?;
        if l > 0 {
            regs.push((o as usize, o as usize + l as usize, nm));
        }
    }
    regs.sort_by_key(|&(s, e, _)| (s, e));
    let mut cur = 0usize;
    for &(s, e, nm) in regs.iter().chain([&(b.len(), b.len(), "end")]) {
        ensure!(s >= cur, mk(1, format!("{nm} overlap")));
        if let Some((rel, &by)) = b[cur..s].iter().enumerate().find(|&(_, &x)| x != 0) {
            return Err(mk(2, format!("pad {by:02x}@{}", cur + rel)));
        }
        cur = e;
    }
    for (i, &(_, _, exp, nm)) in sp.iter().chain(&extra).enumerate() {
        ensure!(
            ct_root_eq(&blake3_bytes(sl[i]), &exp),
            mk(3, format!("{nm} hash"))
        );
    }
    ensure!(
        ct_root_eq(&h.artifact_blake3, &h.payload_blake3),
        mk(4, "art!=pay".into())
    );
    Ok(CommonNpkgSlices {
        symtab: sl[0],
        metadata: sl[1],
        exec_text: sl[2],
        payload: sl[3],
        witness: sl[4],
        approval: sl[5],
        extra: sl[6],
    })
}
pub(crate) fn decode_npkg_symtab<E>(
    st: &[u8],
    h: &Hdr,
    hlen: u64,
    lay: Lay,
    strict: bool,
    mk: impl Fn(u8, String) -> E,
) -> Result<(Vec<Sym>, Vec<Isa>), E> {
    let (n, elen, ms) = (
        h.symtab_count as usize,
        usize::try_from(h.exec_text_len).map_err(|_| mk(1, "elen".into()))?,
        |k, s: &str| mk(k, s.into()),
    );
    let (mut syms, mut ps, mut s1, mut sf) = (vec![], vec![], Set::new(), Set::new());
    for e in st.chunks_exact(NPKG_SYMTAB_ENTRY_SIZE).take(n) {
        let name = decode_nul_padded_with(&e[0..NPKG_SYM_NAME_MAX], "name", |m| mk(0, m))?;
        let [off, sz, stk, res] =
            [64, 68, 72, 76].map(|o| read_u32_le(e, o).unwrap_or(u32::from(o == 76)));
        ensure!(res == 0 && sz != 0, ms(0, "symtab"));
        let oob = || mk(1, format!("`{name}` OOB"));
        validate_npkg_header_geometry(
            h.total_file_len,
            hlen,
            h.exec_text_off,
            h.exec_text_len,
            u64::from(off),
            u64::from(sz),
        )
        .map_err(|_| oob())?;
        verify_npkg_v3_symbol_in_exec_bounds(
            usize::try_from(off).map_err(|_| oob())?,
            usize::try_from(sz).map_err(|_| oob())?,
            elen,
        )
        .map_err(|_| oob())?;
        let isa = decode_nul_padded_with(&e[80..80 + NPKG_SYM_ISA_MAX], "isa", |m| mk(0, m))?;
        let prof = Isa::parse_relaxed(&isa);
        ensure!(!strict || prof.is_some(), mk(3, format!("ISA `{isa}`")));
        if let Some(ti) = match prof {
            Some(Isa::Riscv64) => Some(TargetIsa::Riscv64),
            Some(Isa::Aarch64Neon) if strict => Some(TargetIsa::Aarch64),
            _ => None,
        } {
            validate_isa_code_slice(ti, u64::from(off), u64::from(sz), h.exec_text_len)
                .map_err(|_| ms(2, "align"))?;
        }
        match lay {
            Lay::FatMultiIsa => {
                ensure!(Isa::parse_strict(&isa).is_some(), ms(3, "ISA"));
                ensure!(sf.insert((name.clone(), isa.clone())), ms(4, "dup"));
            }
            Lay::SingleIsa => {
                ensure!(
                    !strict || ps.first().is_none_or(|&fp| Some(fp) == prof),
                    ms(3, "ISA")
                );
                ensure!(s1.insert(name.clone()), ms(4, "dup"));
            }
        }
        ps.extend(prof);
        syms.push(Sym {
            name,
            exec_offset: off,
            size_bytes: sz,
            stack_bound_bytes: stk,
            isa,
        });
    }
    Ok((syms, ps))
}
pub(crate) fn decode_nfat_entries_with_hdr<'a, E>(
    pay: &'a [u8],
    cnt: u32,
    dend: usize,
    mn: impl Fn(NfatCoreError, &'static str) -> E,
    me: impl Fn(u8, String) -> E,
) -> Result<Vec<Fat<'a>>, E> {
    let n = usize::try_from(cnt).map_err(|_| me(0, "cnt".into()))?;
    let (mut es, mut mt) = (vec![], vec![]);
    for i in 0..n {
        let e = parse_nfat_slice_record(pay, i, cnt).map_err(|x| mn(x, "rec"))?;
        mt.push((
            Isa::from_wire_id(e.isa_wire_id)
                .ok_or_else(|| me(1, format!("id={}", e.isa_wire_id)))?,
            read_arr_with::<32, _>(pay, NFAT_HEADER_BYTES + i * NFAT_RECORD_BYTES + 32, || {
                me(0, "trunc".into())
            })?,
        ));
        es.push(e);
    }
    verify_nfat_slice_table_and_zero_gaps(pay, dend, &es, NFAT_SLICE_ALIGN_8, pay.len() as u64)
        .map_err(|x| mn(x, "gaps"))?;
    es.into_iter()
        .zip(mt)
        .map(|(e, (isa_profile, artifact_blake3))| {
            let payload_slice = checked_slice_with(pay, e.offset, e.len, "fat", |m| me(0, m))?;
            ensure!(
                ct_root_eq(&blake3_bytes(payload_slice), &artifact_blake3),
                me(2, "hash".into())
            );
            Ok(Fat {
                isa_profile,
                payload_offset: e.offset,
                payload_size_bytes: e.len,
                artifact_blake3,
                payload_slice,
            })
        })
        .collect()
}
fn map_nfat_err(e: NfatCoreError, ctx: &'static str) -> NpkgCoreError {
    use NfatCoreError as F;
    cerr!(
        match e {
            F::EmptySlice | F::SliceOverflow | F::SliceExceedsPayload => K::SectionOob,
            F::SliceOverlapsDirectory | F::SliceOrderOrOverlap => K::Overlap,
            F::SliceMisaligned => K::Unaligned,
            F::DuplicateIsaWireId => K::DuplicateIsaProfile,
            F::NonZeroPaddingByte => K::PaddingTamper,
            _ => K::InvalidFat,
        },
        format!("{ctx}:{e:?}")
    )
}
fn map_hdr_err(e: NpkgHeaderCoreError) -> NpkgCoreError {
    use NpkgHeaderCoreError as E;
    cerr!(
        match e {
            E::InvalidHeaderLen | E::HeaderExceedsFile => K::TooShort,
            E::PayloadOverlapsHeader | E::ExecTextOverlapsHeader | E::PayloadExecTextOverlap =>
                K::Overlap,
            _ => K::SectionOob,
        },
        format!("geom:{e:?}")
    )
}
pub fn verify_npkg_structural_bytes<'a>(b: &'a [u8]) -> CoreRes<NpkgStructuralView<'a>> {
    req_c!(b.len() >= NPKG_HEADER_SIZE, K::TooShort, "short");
    let flen = u64::try_from(b.len()).map_err(|_| cerr!(K::TooLarge, "ovf"))?;
    req_c!(flen <= NPKG_MAX_FILE_BYTES, K::TooLarge, "max");
    let h = parse_npkg_base_header(b, || cerr!(K::TooShort, "hdr"))?;
    let lay = Lay::from_is_fat_flag(h.flags);
    let format = match (
        h.magic == NPKG_MAGIC,
        h.magic == NPKG_MAGIC_V2,
        h.version,
        lay,
    ) {
        (true, _, 1, Lay::SingleIsa) => Fmt::SingleIsaV1,
        (true, _, 1, Lay::FatMultiIsa) => Fmt::FatMultiIsaV1,
        (_, true, 2, Lay::FatMultiIsa) => Fmt::FatMultiIsaV2,
        (_, true, 2, Lay::SingleIsa) => return Err(cerr!(K::FlagMismatch, "v2 FAT")),
        (true, _, _, _) | (_, true, _, _) => return Err(cerr!(K::BadVersion, "ver")),
        _ => return Err(cerr!(K::BadMagic, "magic")),
    };
    req_c!(
        (h.flags & !NPKG_KNOWN_FLAGS_MASK) == 0,
        K::UnknownFlags,
        "flags"
    );
    req_c!(
        h.reserved_zero == 0 && !nz32(&h.slot_448),
        K::NonZeroReserved,
        "res"
    );
    let elf_kind = decode_elf_kind_from_flags(h.flags, || cerr!(K::FlagMismatch, "ELF"))?;
    req_c!(h.total_file_len == flen, K::LengthMismatch, "len");
    req_c!(
        ct_root_eq(
            &blake3_bytes(&b[..NPKG_HEADER_HASH_COVERED]),
            &h.header_blake3
        ),
        K::HeaderHashMismatch,
        "hdr"
    );
    const HE: [K; 4] = [K::BadSymtab, K::SectionOob, K::Unaligned, K::FlagMismatch];
    const SE: [K; 5] = [
        K::SectionOob,
        K::Overlap,
        K::PaddingTamper,
        K::SectionHashMismatch,
        K::ArtifactHashMismatch,
    ];
    const SY: [K; 5] = [
        K::BadSymbol,
        K::SymbolForged,
        K::Unaligned,
        K::UnknownIsa,
        K::DuplicateSymbol,
    ];
    const FE: [K; 3] = [K::SectionOob, K::UnknownIsa, K::SliceHashMismatch];
    h.check_section_flags_and_sizes(false)
        .map_err(|c| cerr!(HE[c as usize], "sec"))?;
    validate_npkg_file_sections_disjoint(
        flen,
        NPKG_HEADER_SIZE as u64,
        h.payload_off,
        h.payload_len,
        h.exec_text_off,
        h.exec_text_len,
    )
    .map_err(map_hdr_err)?;
    let s = verify_common_npkg_sections(b, &h, NPKG_HEADER_SIZE, None, |c, m| {
        cerr!(SE[c as usize], m)
    })?;
    let (symbols, _) =
        decode_npkg_symtab(s.symtab, &h, NPKG_HEADER_SIZE as u64, lay, false, |c, m| {
            cerr!(SY[c as usize], m)
        })?;
    let fat_slices = match lay {
        Lay::SingleIsa => vec![],
        Lay::FatMultiIsa => {
            let hdr = parse_nfat_header(s.payload).map_err(|e| map_nfat_err(e, "hdr"))?;
            let rs = decode_nfat_entries_with_hdr(
                s.payload,
                hdr.slice_count,
                hdr.dir_end,
                map_nfat_err,
                |c, m| cerr!(FE[c as usize], m),
            )?;
            for r in &rs {
                if r.isa_profile == Isa::Riscv64 && r.payload_slice.starts_with(&ELF_MAGIC) {
                    parse_elf64_header_for_isa(r.payload_slice, TargetIsa::Riscv64)
                        .map_err(|_| cerr!(K::UnknownIsa, "rv64"))?;
                }
            }
            rs
        }
    };
    Ok(NpkgStructuralView {
        format,
        elf_kind,
        h,
        s,
        symbols,
        fat_slices,
    })
}
pub fn verify_npkg_container_bytes<'a>(
    b: &'a [u8],
    auth: &NpkgCoreAuth<'_>,
) -> CoreRes<NpkgContainerView<'a>> {
    use NpkgCoreAuth as A;
    let st = verify_npkg_structural_bytes(b)?;
    let msg = |v2| {
        if v2 {
            st.canonical_lms_signing_message_v2()
        } else {
            st.canonical_lms_signing_message()
        }
    };
    let ke = |e| cerr!(K::LmsSignatureInvalid, format!("sig:{e}"));
    let is_v2 = matches!(
        auth,
        A::PinnedLmsSignatureV2 {
            pubkey: _,
            signature: _
        } | A::PinnedHssSignatureV2 {
            pubkey: _,
            signature: _
        }
    );
    let auth_verdict = match auth {
        A::KeylessBlake3Pin {
            expected_spec_id,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        } => {
            for (a, e, k) in [
                (st.spec_id(), Some(expected_spec_id), K::SpecIdMismatch),
                (
                    st.exec_text_blake3(),
                    Some(expected_exec_text_blake3),
                    K::ExecTextHashMismatch,
                ),
                (
                    st.artifact_blake3(),
                    expected_artifact_blake3.as_ref(),
                    K::ArtifactHashMismatch,
                ),
            ] {
                req_c!(e.is_none_or(|x| ct_root_eq(a, x)), k, "pin");
            }
            Verd::KeylessBlake3Pin
        }
        A::PinnedLmsSignature { pubkey, signature }
        | A::PinnedLmsSignatureV2 { pubkey, signature } => {
            verify_lms_signature(pubkey, signature, &msg(is_v2))
                .map(Verd::LmsVerified)
                .map_err(ke)?
        }
        A::PinnedHssSignature { pubkey, signature }
        | A::PinnedHssSignatureV2 { pubkey, signature } => {
            verify_hss_signature(pubkey, &msg(is_v2), signature)
                .map(Verd::HssVerified)
                .map_err(ke)?
        }
    };
    Ok(NpkgContainerView {
        structure: st,
        auth_verdict,
    })
}
