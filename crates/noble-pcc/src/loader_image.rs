#![forbid(unsafe_code)]
//! One Executable-Image Authority: `LoaderImage<StaticPvh | DynamicCarrier>`,
//! `RxRange`, and `AdmittedEntry`.
//!
//! All executable byte ranges and admitted entrypoints are derived strictly from an
//! immutable, Verus-validated `LoaderImage` instance. Neither `LoaderImage`, `RxRange`,
//! nor `AdmittedEntry` implements `Deserialize`, making forged or detached image ranges
//! a compile-time impossibility.

use std::fmt;
use std::marker::PhantomData;

use noble_pcc_core::elf64_loader::{
    ELF64_PHENTSIZE, ElfCoreError, PF_R, PF_W, PF_X, PtLoadEntry, find_containing_pt_load,
    parse_elf64_header, read_u32_le, read_u64_le, validate_pt_load_geometry,
    validate_pvh_physical_placement,
};

const ELF_ET_EXEC: u16 = 2;
const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;

pub const E_LOADER_ELF_HEADER: &str = "E_LOADER_ELF_HEADER";
pub const E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC: &str = "E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC";
pub const E_LOADER_PHDR_PARSE: &str = "E_LOADER_PHDR_PARSE";
pub const E_LOADER_PT_LOAD_GEOMETRY: &str = "E_LOADER_PT_LOAD_GEOMETRY";
pub const E_LOADER_PVH_PHYSICAL_PLACEMENT: &str = "E_LOADER_PVH_PHYSICAL_PLACEMENT";
pub const E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH: &str =
    "E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH";
pub const E_LOADER_EMPTY_RANGE: &str = "E_LOADER_EMPTY_RANGE";
pub const E_LOADER_RANGE_NOT_CONTAINED: &str = "E_LOADER_RANGE_NOT_CONTAINED";
pub const E_LOADER_RANGE_FLAGS_MISMATCH: &str = "E_LOADER_RANGE_FLAGS_MISMATCH";
pub const E_LOADER_NON_FILE_BACKED_RX: &str = "E_LOADER_NON_FILE_BACKED_RX";
pub const E_LOADER_IMAGE_MISMATCH: &str = "E_LOADER_IMAGE_MISMATCH";
pub const E_LOADER_ENTRY_OUT_OF_RANGE: &str = "E_LOADER_ENTRY_OUT_OF_RANGE";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoaderImageError {
    pub code: String,
    pub message: String,
}

impl LoaderImageError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code: code.to_string(),
            message: message.into(),
        }
    }
}

impl fmt::Display for LoaderImageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for LoaderImageError {}

/// Phantom mode marker for a static bare-metal PVH ELF64 image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StaticPvh;

/// Phantom mode marker for a dynamic-carrier ELF64 image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DynamicCarrier;

/// Immutable, Verus-validated executable ELF64 image parameterized by loader mode.
///
/// Intentionally does NOT implement `Deserialize`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoaderImage<Mode> {
    bytes: Vec<u8>,
    image_blake3: [u8; 32],
    image_generation: u64,
    pt_loads: Vec<PtLoadEntry>,
    _mode: PhantomData<Mode>,
}

/// Private-constructor handle binding a verified, file-backed, W^X-compliant RX byte
/// range to a specific immutable [`LoaderImage`] instance and generation.
///
/// Intentionally does NOT implement `Deserialize`.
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
    pub fn image_blake3(&self) -> [u8; 32] {
        self.image_blake3
    }

    pub fn image_generation(&self) -> u64 {
        self.image_generation
    }

    pub fn vaddr(&self) -> u64 {
        self.vaddr
    }

    pub fn file_offset(&self) -> u64 {
        self.file_offset
    }

    pub fn len(&self) -> u64 {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn range_blake3(&self) -> [u8; 32] {
        self.range_blake3
    }
}

/// Private-constructor admitted entrypoint binding a verified [`RxRange`] to its
/// 4-layer content-addressed identity (`spec_id`, `contract_id`, `abi_id`, `impl_cert_blake3`).
///
/// Intentionally does NOT implement `Deserialize`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdmittedEntry {
    rx_range: RxRange,
    entry_vaddr: u64,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    impl_cert_blake3: [u8; 32],
}

impl AdmittedEntry {
    pub fn rx_range(&self) -> &RxRange {
        &self.rx_range
    }

    pub fn entry_vaddr(&self) -> u64 {
        self.entry_vaddr
    }

    pub fn spec_id(&self) -> [u8; 32] {
        self.spec_id
    }

    pub fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }

    pub fn abi_id(&self) -> [u8; 32] {
        self.abi_id
    }

    pub fn impl_cert_blake3(&self) -> [u8; 32] {
        self.impl_cert_blake3
    }
}

fn parse_phdrs(bytes: &[u8], forbid_dynamic: bool) -> Result<Vec<PtLoadEntry>, LoaderImageError> {
    let hdr = parse_elf64_header(bytes).map_err(|e| {
        LoaderImageError::new(
            E_LOADER_ELF_HEADER,
            format!("invalid ELF64 header: {e:?}"),
        )
    })?;

    if forbid_dynamic && hdr.e_type != ELF_ET_EXEC {
        return Err(LoaderImageError::new(
            E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC,
            format!(
                "StaticPvh image requires e_type=ET_EXEC (2), got e_type={}",
                hdr.e_type
            ),
        ));
    }

    let mut pt_loads = Vec::new();
    for i in 0..usize::from(hdr.e_phnum) {
        let ph_off = (hdr.e_phoff as usize)
            .checked_add(i * usize::from(ELF64_PHENTSIZE))
            .ok_or_else(|| {
                LoaderImageError::new(E_LOADER_PHDR_PARSE, "program header offset overflow")
            })?;
        let p_type = read_u32_le(bytes, ph_off).ok_or_else(|| {
            LoaderImageError::new(E_LOADER_PHDR_PARSE, "truncated p_type in PHDR")
        })?;
        if forbid_dynamic && (p_type == PT_DYNAMIC || p_type == PT_INTERP) {
            return Err(LoaderImageError::new(
                E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH,
                format!("PHDR[{i}] has forbidden dynamic p_type={p_type} in StaticPvh image"),
            ));
        }
        if p_type == PT_LOAD {
            let p_flags = read_u32_le(bytes, ph_off + 4).ok_or_else(|| {
                LoaderImageError::new(E_LOADER_PHDR_PARSE, "truncated p_flags in PHDR")
            })?;
            let p_offset = read_u64_le(bytes, ph_off + 8).ok_or_else(|| {
                LoaderImageError::new(E_LOADER_PHDR_PARSE, "truncated p_offset in PHDR")
            })?;
            let p_vaddr = read_u64_le(bytes, ph_off + 16).ok_or_else(|| {
                LoaderImageError::new(E_LOADER_PHDR_PARSE, "truncated p_vaddr in PHDR")
            })?;
            let p_paddr = read_u64_le(bytes, ph_off + 24).ok_or_else(|| {
                LoaderImageError::new(E_LOADER_PHDR_PARSE, "truncated p_paddr in PHDR")
            })?;
            let p_filesz = read_u64_le(bytes, ph_off + 32).ok_or_else(|| {
                LoaderImageError::new(E_LOADER_PHDR_PARSE, "truncated p_filesz in PHDR")
            })?;
            let p_memsz = read_u64_le(bytes, ph_off + 40).ok_or_else(|| {
                LoaderImageError::new(E_LOADER_PHDR_PARSE, "truncated p_memsz in PHDR")
            })?;
            pt_loads.push(PtLoadEntry {
                p_flags,
                p_offset,
                p_vaddr,
                p_paddr,
                p_filesz,
                p_memsz,
            });
        }
    }

    validate_pt_load_geometry(&pt_loads, bytes.len() as u64).map_err(|e| {
        LoaderImageError::new(
            E_LOADER_PT_LOAD_GEOMETRY,
            format!("PT_LOAD geometry validation failed: {e:?}"),
        )
    })?;

    Ok(pt_loads)
}

impl LoaderImage<StaticPvh> {
    /// Validate and construct an immutable static bare-metal PVH ELF64 image.
    ///
    /// Enforces `parse_elf64_header`, `validate_pt_load_geometry`,
    /// `validate_pvh_physical_placement`, and rejects `PT_DYNAMIC` / `PT_INTERP`.
    pub fn from_bytes(bytes: Vec<u8>, generation: u64) -> Result<Self, LoaderImageError> {
        let pt_loads = parse_phdrs(&bytes, true)?;
        validate_pvh_physical_placement(&pt_loads).map_err(|e| {
            LoaderImageError::new(
                E_LOADER_PVH_PHYSICAL_PLACEMENT,
                format!("PVH physical placement validation failed: {e:?}"),
            )
        })?;
        let image_blake3 = *blake3::hash(&bytes).as_bytes();
        Ok(Self {
            bytes,
            image_blake3,
            image_generation: generation,
            pt_loads,
            _mode: PhantomData,
        })
    }
}

impl LoaderImage<DynamicCarrier> {
    /// Validate and construct an immutable dynamic-carrier ELF64 image.
    ///
    /// Enforces `parse_elf64_header` and `validate_pt_load_geometry` (sorted,
    /// non-overlapping, 4 KiB page-disjoint, strict W^X, file bounds).
    pub fn from_bytes(bytes: Vec<u8>, generation: u64) -> Result<Self, LoaderImageError> {
        let pt_loads = parse_phdrs(&bytes, false)?;
        let image_blake3 = *blake3::hash(&bytes).as_bytes();
        Ok(Self {
            bytes,
            image_blake3,
            image_generation: generation,
            pt_loads,
            _mode: PhantomData,
        })
    }
}

impl<Mode> LoaderImage<Mode> {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn image_blake3(&self) -> [u8; 32] {
        self.image_blake3
    }

    pub fn image_generation(&self) -> u64 {
        self.image_generation
    }

    pub fn pt_loads(&self) -> &[PtLoadEntry] {
        &self.pt_loads
    }

    /// Resolve a non-empty, file-backed, W^X-compliant (`PF_R | PF_X`, `!PF_W`) byte range
    /// `[vaddr, vaddr + len)` inside this immutable image.
    pub fn rx_range(&self, vaddr: u64, len: u64) -> Result<RxRange, LoaderImageError> {
        if len == 0 {
            return Err(LoaderImageError::new(
                E_LOADER_EMPTY_RANGE,
                "RX range length must be non-zero",
            ));
        }

        let seg_idx = find_containing_pt_load(&self.pt_loads, vaddr, len, PF_R | PF_X, PF_W)
            .map_err(|e| match e {
                ElfCoreError::SegmentFlagsMismatch => LoaderImageError::new(
                    E_LOADER_RANGE_FLAGS_MISMATCH,
                    format!("range [0x{vaddr:x}..+0x{len:x}) violates RX (!W) segment flags"),
                ),
                other => LoaderImageError::new(
                    E_LOADER_RANGE_NOT_CONTAINED,
                    format!("range [0x{vaddr:x}..+0x{len:x}) not contained in PT_LOAD: {other:?}"),
                ),
            })?;

        let seg = &self.pt_loads[seg_idx];
        let delta = vaddr - seg.p_vaddr;
        let end_in_seg = delta.checked_add(len).ok_or_else(|| {
            LoaderImageError::new(
                E_LOADER_NON_FILE_BACKED_RX,
                "RX range delta + len overflowed u64",
            )
        })?;
        if end_in_seg > seg.p_filesz {
            return Err(LoaderImageError::new(
                E_LOADER_NON_FILE_BACKED_RX,
                format!(
                    "RX range [0x{vaddr:x}..+0x{len:x}) extends into non-file-backed BSS (end_in_seg=0x{end_in_seg:x} > p_filesz=0x{:x})",
                    seg.p_filesz
                ),
            ));
        }

        let file_offset = seg.p_offset.checked_add(delta).ok_or_else(|| {
            LoaderImageError::new(
                E_LOADER_NON_FILE_BACKED_RX,
                "RX range file_offset overflowed u64",
            )
        })?;
        let start = usize::try_from(file_offset).map_err(|_| {
            LoaderImageError::new(
                E_LOADER_NON_FILE_BACKED_RX,
                "RX range file_offset exceeds usize",
            )
        })?;
        let len_usize = usize::try_from(len).map_err(|_| {
            LoaderImageError::new(E_LOADER_NON_FILE_BACKED_RX, "RX range len exceeds usize")
        })?;
        let end = start.checked_add(len_usize).ok_or_else(|| {
            LoaderImageError::new(
                E_LOADER_NON_FILE_BACKED_RX,
                "RX range file slice end overflowed usize",
            )
        })?;
        let slice = self.bytes.get(start..end).ok_or_else(|| {
            LoaderImageError::new(
                E_LOADER_NON_FILE_BACKED_RX,
                format!(
                    "RX file slice [0x{start:x}..0x{end:x}) out of bounds for image len 0x{:x}",
                    self.bytes.len()
                ),
            )
        })?;

        let range_blake3 = *blake3::hash(slice).as_bytes();
        Ok(RxRange {
            image_blake3: self.image_blake3,
            image_generation: self.image_generation,
            vaddr,
            file_offset,
            len,
            range_blake3,
        })
    }

    /// Admit an executable entrypoint bound to a verified [`RxRange`] from this exact image.
    pub fn admit_entry(
        &self,
        rx_range: RxRange,
        entry_vaddr: u64,
        spec_id: [u8; 32],
        contract_id: [u8; 32],
        abi_id: [u8; 32],
        impl_cert_blake3: [u8; 32],
    ) -> Result<AdmittedEntry, LoaderImageError> {
        if rx_range.image_blake3() != self.image_blake3
            || rx_range.image_generation() != self.image_generation
        {
            return Err(LoaderImageError::new(
                E_LOADER_IMAGE_MISMATCH,
                "RxRange does not belong to this LoaderImage instance/generation",
            ));
        }

        let range_end = rx_range.vaddr().checked_add(rx_range.len()).ok_or_else(|| {
            LoaderImageError::new(
                E_LOADER_ENTRY_OUT_OF_RANGE,
                "RxRange vaddr + len overflowed u64",
            )
        })?;
        if entry_vaddr < rx_range.vaddr() || entry_vaddr >= range_end {
            return Err(LoaderImageError::new(
                E_LOADER_ENTRY_OUT_OF_RANGE,
                format!(
                    "entry_vaddr 0x{entry_vaddr:x} lies outside RxRange [0x{:x}..0x{range_end:x})",
                    rx_range.vaddr()
                ),
            ));
        }

        Ok(AdmittedEntry {
            rx_range,
            entry_vaddr,
            spec_id,
            contract_id,
            abi_id,
            impl_cert_blake3,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_pcc_core::elf64_loader::{
        ELF_MAGIC, ELF64_EHDR_SIZE, ELFCLASS64, ELFDATA2LSB, EM_X86_64, ET_DYN, ET_EXEC, EV_CURRENT,
    };

    struct TestPhdr {
        p_type: u32,
        p_flags: u32,
        p_offset: u64,
        p_vaddr: u64,
        p_paddr: u64,
        p_filesz: u64,
        p_memsz: u64,
    }

    fn build_test_elf(e_type: u16, phdrs: &[TestPhdr], total_len: usize) -> Vec<u8> {
        let mut buf = vec![0u8; total_len];
        buf[0..4].copy_from_slice(&ELF_MAGIC);
        buf[4] = ELFCLASS64;
        buf[5] = ELFDATA2LSB;
        buf[6] = EV_CURRENT;
        buf[16..18].copy_from_slice(&e_type.to_le_bytes());
        buf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        buf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
        buf[24..32].copy_from_slice(&0x10_0000u64.to_le_bytes());
        buf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
        buf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        buf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
        buf[56..58].copy_from_slice(&(phdrs.len() as u16).to_le_bytes());

        for (i, ph) in phdrs.iter().enumerate() {
            let off = ELF64_EHDR_SIZE + i * usize::from(ELF64_PHENTSIZE);
            buf[off..off + 4].copy_from_slice(&ph.p_type.to_le_bytes());
            buf[off + 4..off + 8].copy_from_slice(&ph.p_flags.to_le_bytes());
            buf[off + 8..off + 16].copy_from_slice(&ph.p_offset.to_le_bytes());
            buf[off + 16..off + 24].copy_from_slice(&ph.p_vaddr.to_le_bytes());
            buf[off + 24..off + 32].copy_from_slice(&ph.p_paddr.to_le_bytes());
            buf[off + 32..off + 40].copy_from_slice(&ph.p_filesz.to_le_bytes());
            buf[off + 40..off + 48].copy_from_slice(&ph.p_memsz.to_le_bytes());
            buf[off + 48..off + 56].copy_from_slice(&0x1000u64.to_le_bytes());
        }
        buf
    }

    #[test]
    fn valid_static_pvh_and_admit_entry() {
        let mut elf = build_test_elf(
            ET_EXEC,
            &[
                TestPhdr {
                    p_type: PT_LOAD,
                    p_flags: PF_R | PF_X,
                    p_offset: 0x1000,
                    p_vaddr: 0x10_0000,
                    p_paddr: 0x10_0000,
                    p_filesz: 0x100,
                    p_memsz: 0x100,
                },
                TestPhdr {
                    p_type: PT_LOAD,
                    p_flags: PF_R | PF_W,
                    p_offset: 0x2000,
                    p_vaddr: 0x10_2000,
                    p_paddr: 0x10_2000,
                    p_filesz: 0x40,
                    p_memsz: 0x200,
                },
            ],
            0x3000,
        );
        elf[0x1000..0x1004].copy_from_slice(&[0x48, 0x31, 0xC0, 0xC3]);

        let img = LoaderImage::<StaticPvh>::from_bytes(elf, 1).expect("valid StaticPvh");
        let rx = img.rx_range(0x10_0000, 4).expect("valid RX range");
        assert_eq!(rx.file_offset(), 0x1000);
        assert_eq!(rx.len(), 4);
        assert_eq!(
            rx.range_blake3(),
            *blake3::hash(&[0x48, 0x31, 0xC0, 0xC3]).as_bytes()
        );

        let entry = img
            .admit_entry(rx, 0x10_0000, [1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32])
            .expect("admit entry");
        assert_eq!(entry.entry_vaddr(), 0x10_0000);
        assert_eq!(entry.rx_range().range_blake3(), rx.range_blake3());
    }

    #[test]
    fn valid_dynamic_carrier_allows_pt_dynamic() {
        let elf = build_test_elf(
            ET_DYN,
            &[
                TestPhdr {
                    p_type: PT_LOAD,
                    p_flags: PF_R | PF_X,
                    p_offset: 0x1000,
                    p_vaddr: 0x1000,
                    p_paddr: 0x1000,
                    p_filesz: 0x80,
                    p_memsz: 0x80,
                },
                TestPhdr {
                    p_type: PT_DYNAMIC,
                    p_flags: PF_R | PF_W,
                    p_offset: 0x2000,
                    p_vaddr: 0x2000,
                    p_paddr: 0x2000,
                    p_filesz: 0x20,
                    p_memsz: 0x20,
                },
            ],
            0x3000,
        );

        let img = LoaderImage::<DynamicCarrier>::from_bytes(elf, 7).expect("valid DynamicCarrier");
        let rx = img.rx_range(0x1000, 16).expect("rx range");
        assert_eq!(rx.image_generation(), 7);
    }

    #[test]
    fn wx_segment_rejected() {
        let elf = build_test_elf(
            ET_EXEC,
            &[TestPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_W | PF_X,
                p_offset: 0x1000,
                p_vaddr: 0x10_0000,
                p_paddr: 0x10_0000,
                p_filesz: 0x80,
                p_memsz: 0x80,
            }],
            0x2000,
        );
        let err = LoaderImage::<StaticPvh>::from_bytes(elf, 1).unwrap_err();
        assert_eq!(err.code, E_LOADER_PT_LOAD_GEOMETRY);
    }

    #[test]
    fn pt_dynamic_rejected_in_static_pvh() {
        let elf = build_test_elf(
            ET_EXEC,
            &[
                TestPhdr {
                    p_type: PT_LOAD,
                    p_flags: PF_R | PF_X,
                    p_offset: 0x1000,
                    p_vaddr: 0x10_0000,
                    p_paddr: 0x10_0000,
                    p_filesz: 0x80,
                    p_memsz: 0x80,
                },
                TestPhdr {
                    p_type: PT_DYNAMIC,
                    p_flags: PF_R | PF_W,
                    p_offset: 0x1800,
                    p_vaddr: 0x10_2000,
                    p_paddr: 0x10_2000,
                    p_filesz: 0x20,
                    p_memsz: 0x20,
                },
            ],
            0x2000,
        );
        let err = LoaderImage::<StaticPvh>::from_bytes(elf, 1).unwrap_err();
        assert_eq!(err.code, E_LOADER_DYNAMIC_FORBIDDEN_IN_STATIC_PVH);
    }

    #[test]
    fn non_file_backed_rx_range_rejected() {
        let elf = build_test_elf(
            ET_EXEC,
            &[TestPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_X,
                p_offset: 0x1000,
                p_vaddr: 0x10_0000,
                p_paddr: 0x10_0000,
                p_filesz: 0x40,
                p_memsz: 0x100,
            }],
            0x2000,
        );
        let img = LoaderImage::<StaticPvh>::from_bytes(elf, 1).expect("valid image");
        // Strictly within p_filesz succeeds.
        assert!(img.rx_range(0x10_0000, 0x40).is_ok());
        // Extending 1 byte into zero-filled p_memsz beyond p_filesz MUST fail closed.
        let err = img.rx_range(0x10_0000, 0x41).unwrap_err();
        assert_eq!(err.code, E_LOADER_NON_FILE_BACKED_RX);
    }

    #[test]
    fn cross_image_rx_range_rejected_when_admitting_entry() {
        let mut elf_a = build_test_elf(
            ET_EXEC,
            &[TestPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_X,
                p_offset: 0x1000,
                p_vaddr: 0x10_0000,
                p_paddr: 0x10_0000,
                p_filesz: 0x40,
                p_memsz: 0x40,
            }],
            0x2000,
        );
        let mut elf_b = elf_a.clone();
        elf_a[0x1000] = 0xC3;
        elf_b[0x1000] = 0x90;

        let img_a = LoaderImage::<StaticPvh>::from_bytes(elf_a, 1).unwrap();
        let img_b = LoaderImage::<StaticPvh>::from_bytes(elf_b, 1).unwrap();
        let rx_a = img_a.rx_range(0x10_0000, 4).unwrap();

        let err = img_b
            .admit_entry(rx_a, 0x10_0000, [1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32])
            .unwrap_err();
        assert_eq!(err.code, E_LOADER_IMAGE_MISMATCH);
    }

    #[test]
    fn pvh_physical_mismatch_rejected() {
        let elf = build_test_elf(
            ET_EXEC,
            &[TestPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_X,
                p_offset: 0x1000,
                p_vaddr: 0x10_0000,
                p_paddr: 0x20_0000,
                p_filesz: 0x40,
                p_memsz: 0x40,
            }],
            0x2000,
        );
        let err = LoaderImage::<StaticPvh>::from_bytes(elf, 1).unwrap_err();
        assert_eq!(err.code, E_LOADER_PVH_PHYSICAL_PLACEMENT);
    }

    #[test]
    fn static_pvh_rejects_et_dyn_while_dynamic_carrier_accepts() {
        let elf = build_test_elf(
            ET_DYN,
            &[TestPhdr {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_X,
                p_offset: 0x1000,
                p_vaddr: 0x10_0000,
                p_paddr: 0x10_0000,
                p_filesz: 0x40,
                p_memsz: 0x40,
            }],
            0x2000,
        );
        let err = LoaderImage::<StaticPvh>::from_bytes(elf.clone(), 1).unwrap_err();
        assert_eq!(err.code, E_LOADER_STATIC_PVH_REQUIRES_ET_EXEC);

        let dyn_img = LoaderImage::<DynamicCarrier>::from_bytes(elf, 1)
            .expect("DynamicCarrier must accept ET_DYN");
        assert!(dyn_img.rx_range(0x10_0000, 0x40).is_ok());
    }
}
