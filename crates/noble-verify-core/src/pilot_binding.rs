#![forbid(unsafe_code)]
//! Consumer-Owned `NobleNativeRefine` Pilot Source & Image Binding
//! (`noble-verify-core::pilot_binding`).
//!
//! Enforces strict consumer authority over BOTH the `.nssa` source term and the decoded
//! loader-view machine-code image:
//! - The consumer parses the `.nssa` source itself through [`NssaSourceParserPort`] and binds
//!   `ssa_blake3` directly to the consumer-parsed AST. Compiler location reports ([`LocationHints`])
//!   are strictly untrusted hints; any source-hash or function-name disagreement fails closed with
//!   [`E_PILOT_SOURCE_AUTHORITY_MISMATCH`].
//! - [`ValidatedImageBinding::check`] (and [`ValidatedImageBinding::check_from_elf64`] backed by
//!   Verus-verified `noble-pcc-elf-core`) enforces exact contiguous fragment coverage over
//!   loader-view executable bytes, rejecting displaced/out-of-order fragments, duplicate offsets,
//!   omitted undecodable gaps, extra executable bytes outside the claimed extent, differing
//!   loader-view ELF bytes, and invalid jump targets.

use alloc::{
    collections::BTreeSet,
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

use noble_pcc_elf_core::elf64_loader::{
    find_containing_pt_load, parse_elf64_header, read_u32_le, read_u64_le,
    validate_pt_load_geometry, validate_pvh_physical_placement, PtLoadEntry, ELF64_PHENTSIZE,
    ET_DYN, ET_EXEC, PF_R, PF_W, PF_X,
};

use crate::evidence::ConsumerAuthorityToken;

/// Domain tag for canonical BLAKE3 digest of [`ValidatedImageBinding`].
pub const VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN: &str = "noble-validated-image-binding-digest/v1";
/// Domain tag for canonical BLAKE3 digest of [`ConsumerPilotStatement`].
pub const PILOT_STATEMENT_DIGEST_DOMAIN: &str = "noble-native-refine-pilot-stmt/v1";

const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const ELF64_SHENTSIZE: u16 = 64;
const SHT_RELA: u32 = 4;
const SHT_DYNAMIC: u32 = 6;
const SHT_REL: u32 = 9;
const SHT_RELR: u32 = 19;

/// Denial code: compiler location-hint source hash or function name disagrees with consumer-parsed NSSA.
pub const E_PILOT_SOURCE_AUTHORITY_MISMATCH: &str = "E_PILOT_SOURCE_AUTHORITY_MISMATCH";
/// Denial code: consumer `.nssa` parser rejected the submitted source text.
pub const E_PILOT_SOURCE_PARSE_FAILED: &str = "E_PILOT_SOURCE_PARSE_FAILED";
/// Denial code: displaced, out-of-order, or overlapping fragment offset in image layout.
pub const E_IMAGE_FRAGMENT_DISPLACED: &str = "E_IMAGE_FRAGMENT_DISPLACED";
/// Denial code: duplicate fragment offset in image layout.
pub const E_IMAGE_FRAGMENT_DUPLICATE: &str = "E_IMAGE_FRAGMENT_DUPLICATE";
/// Denial code: omitted undecodable bytes / uncovered gap inside claimed executable extent.
pub const E_IMAGE_UNDECODABLE_GAP: &str = "E_IMAGE_UNDECODABLE_GAP";
/// Denial code: extra executable bytes outside claimed extent.
pub const E_IMAGE_EXTRA_EXEC_BYTES: &str = "E_IMAGE_EXTRA_EXEC_BYTES";
/// Denial code: loader-view ELF bytes disagree with claimed fragment bytes or digest.
pub const E_IMAGE_LOADER_BYTES_MISMATCH: &str = "E_IMAGE_LOADER_BYTES_MISMATCH";
/// Denial code: jump target or epilogue offset does not land on a valid fragment start.
pub const E_IMAGE_INVALID_JUMP_TARGET: &str = "E_IMAGE_INVALID_JUMP_TARGET";
/// Denial code: fragment contains an invalid, unsupported, or truncated x86-64 instruction.
pub const E_IMAGE_UNDECODABLE_INSTRUCTION: &str = "E_IMAGE_UNDECODABLE_INSTRUCTION";
/// Denial code: decoded x86-64 branch target was omitted from the fragment's declared `jump_targets`.
pub const E_IMAGE_UNDECLARED_BRANCH_TARGET: &str = "E_IMAGE_UNDECLARED_BRANCH_TARGET";
/// Denial code: static PVH ELF64 binding requires `e_type == ET_EXEC`.
pub const E_ELF_NOT_ET_EXEC: &str = "E_ELF_NOT_ET_EXEC";
/// Denial code: static PVH ELF64 binding forbids `PT_DYNAMIC`, `PT_INTERP`, and relocation sections.
pub const E_ELF_DYNAMIC_FORBIDDEN: &str = "E_ELF_DYNAMIC_FORBIDDEN";
/// Denial code: static PVH ELF64 binding failed physical placement (`p_paddr == p_vaddr` / non-overlap).
pub const E_ELF_PVH_PHYSICAL_INVALID: &str = "E_ELF_PVH_PHYSICAL_INVALID";

/// Explicit closed mode selecting ELF64 binding admission rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ElfBindingMode {
    /// Strict static PVH executable (Invariant 8): `ET_EXEC`, zero `PT_DYNAMIC`/`PT_INTERP`/reloc
    /// sections, `p_paddr == p_vaddr` on ALL `PT_LOAD`s, and pairwise physical non-overlap.
    StaticPvhExec,
    /// Dynamic shared object (`ET_DYN`), still enforcing strict W^X `PT_LOAD` geometry.
    DynamicSharedObject,
}

/// Fail-closed error returned by pilot source or image binding verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PilotBindingError {
    pub code: &'static str,
    pub message: String,
}

impl PilotBindingError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for PilotBindingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// Authoritative consumer-parsed `.nssa` source identity (private fields, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerParsedNssa {
    fn_name: String,
    ssa_blake3: [u8; 32],
    arity: usize,
    num_slots: usize,
}

impl ConsumerParsedNssa {
    pub fn new(
        fn_name: impl Into<String>,
        ssa_blake3: [u8; 32],
        arity: usize,
        num_slots: usize,
    ) -> Result<Self, PilotBindingError> {
        let fn_name = fn_name.into();
        if fn_name.is_empty() {
            return Err(PilotBindingError::new(
                E_PILOT_SOURCE_PARSE_FAILED,
                "consumer-parsed NSSA function name must be non-empty",
            ));
        }
        Ok(Self {
            fn_name,
            ssa_blake3,
            arity,
            num_slots,
        })
    }

    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub const fn ssa_blake3(&self) -> [u8; 32] {
        self.ssa_blake3
    }

    pub const fn arity(&self) -> usize {
        self.arity
    }

    pub const fn num_slots(&self) -> usize {
        self.num_slots
    }
}

/// Hexagonal port implemented by the trusted consumer (`noble-pcc` via `noble-ssa-ast`) to parse
/// and deterministically hash `.nssa` source directly without trusting compiler reports.
pub trait NssaSourceParserPort {
    fn parse_and_hash_nssa(&self, source_utf8: &str) -> Result<ConsumerParsedNssa, PilotBindingError>;
}

/// One untrusted decoded fragment entry from the compiler's location report.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HintFragment {
    pub offset: u64,
    pub len: u64,
    pub bytes: Vec<u8>,
    pub jump_targets: Vec<u64>,
}

/// Untrusted compiler location hints for a `NobleNativeRefine` pilot image.
///
/// Strictly advisory: NEVER authoritative for which `.nssa` program was requested or which
/// loader-view executable bytes exist in the binary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocationHints {
    pub lowering: String,
    pub claimed_fn_name: String,
    pub claimed_ssa_blake3: [u8; 32],
    pub claimed_text_blake3: [u8; 32],
    pub claimed_text_bytes: u64,
    pub epilogue_offset: u64,
    pub frame_bytes: u64,
    pub fragments: Vec<HintFragment>,
}

/// Sealed, consumer-verified image layout binding (private fields, ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedImageBinding {
    artifact_blake3: [u8; 32],
    extent_len: u64,
    fragment_count: usize,
    epilogue_offset: u64,
    fragment_starts: Vec<u64>,
    binding_blake3: [u8; 32],
}

impl ValidatedImageBinding {
    /// Checks exact loader-view byte coverage, fragment ordering/uniqueness, absence of
    /// undecodable gaps or extra executable bytes, and jump-target / epilogue validity.
    pub fn check(
        loader_rx_bytes: &[u8],
        claimed_extent_len: u64,
        fragments: &[HintFragment],
        epilogue_offset: u64,
    ) -> Result<Self, PilotBindingError> {
        if claimed_extent_len == 0 {
            return Err(PilotBindingError::new(
                E_IMAGE_LOADER_BYTES_MISMATCH,
                "claimed executable extent length must be non-zero",
            ));
        }
        let loader_len = loader_rx_bytes.len() as u64;
        if loader_len > claimed_extent_len {
            return Err(PilotBindingError::new(
                E_IMAGE_EXTRA_EXEC_BYTES,
                format!(
                    "loader executable slice has {loader_len} bytes, exceeding claimed extent {claimed_extent_len}"
                ),
            ));
        }
        if loader_len < claimed_extent_len {
            return Err(PilotBindingError::new(
                E_IMAGE_LOADER_BYTES_MISMATCH,
                format!(
                    "loader executable slice has {loader_len} bytes, fewer than claimed extent {claimed_extent_len}"
                ),
            ));
        }
        if fragments.is_empty() {
            return Err(PilotBindingError::new(
                E_IMAGE_UNDECODABLE_GAP,
                "fragment table is empty for non-empty executable extent",
            ));
        }

        // Phase 1: check fragment length sanity, duplicate offsets, extent overflow, and
        // strict monotonic non-overlapping ordering before gap/byte checks so out-of-order
        // fragment tables (e.g. [@4, @0]) are always classified as E_IMAGE_FRAGMENT_DISPLACED.
        let mut seen_offsets: BTreeSet<u64> = BTreeSet::new();
        let mut fragment_starts: Vec<u64> = Vec::with_capacity(fragments.len());
        let mut order_prev_end: u64 = 0;

        for (idx, frag) in fragments.iter().enumerate() {
            let HintFragment {
                offset,
                len,
                bytes,
                jump_targets: _,
            } = frag;

            if *len == 0 || bytes.len() as u64 != *len {
                return Err(PilotBindingError::new(
                    E_IMAGE_LOADER_BYTES_MISMATCH,
                    format!(
                        "fragment[{idx}] at offset {offset} has inconsistent byte length ({} vs declared {len})",
                        bytes.len()
                    ),
                ));
            }
            if seen_offsets.contains(offset) {
                return Err(PilotBindingError::new(
                    E_IMAGE_FRAGMENT_DUPLICATE,
                    format!("duplicate fragment offset {offset} at fragment[{idx}]"),
                ));
            }
            let end = offset.checked_add(*len).ok_or_else(|| {
                PilotBindingError::new(
                    E_IMAGE_EXTRA_EXEC_BYTES,
                    format!("fragment[{idx}] offset {offset} + len {len} overflows u64"),
                )
            })?;
            if end > claimed_extent_len {
                return Err(PilotBindingError::new(
                    E_IMAGE_EXTRA_EXEC_BYTES,
                    format!(
                        "fragment[{idx}] [{offset}..{end}) extends past claimed extent {claimed_extent_len}"
                    ),
                ));
            }
            if idx > 0 && *offset < order_prev_end {
                return Err(PilotBindingError::new(
                    E_IMAGE_FRAGMENT_DISPLACED,
                    format!(
                        "fragment[{idx}] at offset {offset} is out of order or overlaps previous end {order_prev_end}"
                    ),
                ));
            }
            seen_offsets.insert(*offset);
            fragment_starts.push(*offset);
            order_prev_end = end;
        }

        // Phase 2: check exact contiguous coverage (zero omitted undecodable gaps) and exact
        // loader-view byte equality for every fragment.
        let mut prev_end: u64 = 0;
        for (idx, frag) in fragments.iter().enumerate() {
            let HintFragment {
                offset,
                len,
                bytes,
                jump_targets: _,
            } = frag;
            let end = offset.checked_add(*len).ok_or_else(|| {
                PilotBindingError::new(
                    E_IMAGE_EXTRA_EXEC_BYTES,
                    format!("fragment[{idx}] offset {offset} + len {len} overflows u64"),
                )
            })?;

            let start_usize = usize::try_from(*offset).map_err(|_| {
                PilotBindingError::new(
                    E_IMAGE_LOADER_BYTES_MISMATCH,
                    "fragment offset exceeds platform usize",
                )
            })?;
            let end_usize = usize::try_from(end).map_err(|_| {
                PilotBindingError::new(
                    E_IMAGE_LOADER_BYTES_MISMATCH,
                    "fragment end exceeds platform usize",
                )
            })?;
            let loader_slice = loader_rx_bytes.get(start_usize..end_usize).ok_or_else(|| {
                PilotBindingError::new(
                    E_IMAGE_LOADER_BYTES_MISMATCH,
                    format!("fragment[{idx}] [{offset}..{end}) out of loader slice bounds"),
                )
            })?;

            if *offset > prev_end {
                // Distinguish a fragment displaced forward (whose bytes actually sit at prev_end)
                // from genuinely omitted undecodable bytes in [prev_end..offset).
                let prev_start_u = usize::try_from(prev_end).unwrap_or(usize::MAX);
                let prev_check_end = prev_start_u.saturating_add(bytes.len());
                if loader_slice != bytes.as_slice()
                    && loader_rx_bytes
                        .get(prev_start_u..prev_check_end)
                        .map(|s| s == bytes.as_slice())
                        .unwrap_or(false)
                {
                    return Err(PilotBindingError::new(
                        E_IMAGE_FRAGMENT_DISPLACED,
                        format!(
                            "fragment[{idx}] displaced to offset {offset} (bytes match offset {prev_end})"
                        ),
                    ));
                }
                return Err(PilotBindingError::new(
                    E_IMAGE_UNDECODABLE_GAP,
                    format!(
                        "omitted undecodable gap [{prev_end}..{offset}) before fragment[{idx}]"
                    ),
                ));
            }

            if loader_slice != bytes.as_slice() {
                return Err(PilotBindingError::new(
                    E_IMAGE_LOADER_BYTES_MISMATCH,
                    format!(
                        "loader-view bytes at [{offset}..{end}) disagree with fragment[{idx}] bytes"
                    ),
                ));
            }

            prev_end = end;
        }

        if prev_end < claimed_extent_len {
            return Err(PilotBindingError::new(
                E_IMAGE_UNDECODABLE_GAP,
                format!(
                    "omitted trailing undecodable bytes [{prev_end}..{claimed_extent_len}) inside claimed extent"
                ),
            ));
        }

        if !seen_offsets.contains(&epilogue_offset) {
            return Err(PilotBindingError::new(
                E_IMAGE_INVALID_JUMP_TARGET,
                format!(
                    "epilogue offset {epilogue_offset} does not match any validated fragment start"
                ),
            ));
        }

        for (idx, frag) in fragments.iter().enumerate() {
            for target in &frag.jump_targets {
                if !seen_offsets.contains(target) {
                    return Err(PilotBindingError::new(
                        E_IMAGE_INVALID_JUMP_TARGET,
                        format!(
                            "fragment[{idx}] jump target {target} does not land on a validated fragment start"
                        ),
                    ));
                }
            }
            // Phase 3: decode EVERY x86-64 instruction in the fragment from offset 0..len,
            // verify exact boundary alignment, reject invalid/unknown/truncated encodings, and
            // verify EVERY decoded branch target lands on a validated fragment start AND is
            // declared in `frag.jump_targets`.
            let decoded_targets = decode_x86_64_fragment_and_targets(idx, frag.offset, &frag.bytes)?;
            for target in decoded_targets {
                if !seen_offsets.contains(&target) {
                    return Err(PilotBindingError::new(
                        E_IMAGE_INVALID_JUMP_TARGET,
                        format!(
                            "fragment[{idx}] decoded x86-64 branch target {target} does not land on a validated fragment start"
                        ),
                    ));
                }
                if !frag.jump_targets.contains(&target) {
                    return Err(PilotBindingError::new(
                        E_IMAGE_UNDECLARED_BRANCH_TARGET,
                        format!(
                            "fragment[{idx}] decoded x86-64 branch target {target} is missing from declared jump_targets"
                        ),
                    ));
                }
            }
        }

        let artifact_blake3 = *blake3::hash(loader_rx_bytes).as_bytes();
        let binding_blake3 = compute_image_binding_blake3(
            artifact_blake3,
            claimed_extent_len,
            epilogue_offset,
            &fragment_starts,
        );

        Ok(Self {
            artifact_blake3,
            extent_len: claimed_extent_len,
            fragment_count: fragments.len(),
            epilogue_offset,
            fragment_starts,
            binding_blake3,
        })
    }

    /// Extracts the loader-view `PF_R | PF_X` (non-`PF_W`) ELF64 slot at `slot_vaddr` in strict
    /// [`ElfBindingMode::StaticPvhExec`] mode (enforcing Invariant 8: `ET_EXEC`, zero
    /// `PT_DYNAMIC`/`PT_INTERP`/relocation sections, and Verus-verified
    /// `validate_pvh_physical_placement`) and checks [`ValidatedImageBinding::check`].
    pub fn check_from_elf64(
        elf_bytes: &[u8],
        slot_vaddr: u64,
        claimed_extent_len: u64,
        fragments: &[HintFragment],
        epilogue_offset: u64,
    ) -> Result<Self, PilotBindingError> {
        Self::check_from_elf64_with_mode(
            elf_bytes,
            slot_vaddr,
            claimed_extent_len,
            fragments,
            epilogue_offset,
            ElfBindingMode::StaticPvhExec,
        )
    }

    /// Extracts and validates an ELF64 `PF_R | PF_X` (non-`PF_W`) slot under an explicit
    /// [`ElfBindingMode`].
    pub fn check_from_elf64_with_mode(
        elf_bytes: &[u8],
        slot_vaddr: u64,
        claimed_extent_len: u64,
        fragments: &[HintFragment],
        epilogue_offset: u64,
        mode: ElfBindingMode,
    ) -> Result<Self, PilotBindingError> {
        let hdr = parse_elf64_header(elf_bytes).map_err(|e| {
            PilotBindingError::new(
                E_IMAGE_LOADER_BYTES_MISMATCH,
                format!("ELF64 header invalid: {e:?}"),
            )
        })?;
        match mode {
            ElfBindingMode::StaticPvhExec => {
                if hdr.e_type != ET_EXEC {
                    return Err(PilotBindingError::new(
                        E_ELF_NOT_ET_EXEC,
                        format!(
                            "StaticPvhExec requires e_type == ET_EXEC ({ET_EXEC}), got {}",
                            hdr.e_type
                        ),
                    ));
                }
            }
            ElfBindingMode::DynamicSharedObject => {
                if hdr.e_type != ET_DYN {
                    return Err(PilotBindingError::new(
                        E_IMAGE_LOADER_BYTES_MISMATCH,
                        format!(
                            "DynamicSharedObject requires e_type == ET_DYN ({ET_DYN}), got {}",
                            hdr.e_type
                        ),
                    ));
                }
            }
        }
        let mut pt_loads: Vec<PtLoadEntry> = Vec::new();
        for idx in 0..usize::from(hdr.e_phnum) {
            let ph_off = usize::try_from(hdr.e_phoff)
                .ok()
                .and_then(|base| base.checked_add(idx.checked_mul(usize::from(ELF64_PHENTSIZE))?))
                .ok_or_else(|| {
                    PilotBindingError::new(
                        E_IMAGE_LOADER_BYTES_MISMATCH,
                        "ELF64 phdr offset overflow",
                    )
                })?;
            let p_type = read_u32_le(elf_bytes, ph_off).ok_or_else(|| {
                PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "truncated ELF64 phdr")
            })?;
            if matches!(mode, ElfBindingMode::StaticPvhExec)
                && (p_type == PT_DYNAMIC || p_type == PT_INTERP)
            {
                return Err(PilotBindingError::new(
                    E_ELF_DYNAMIC_FORBIDDEN,
                    format!(
                        "StaticPvhExec forbids dynamic/interpreter program header p_type={p_type}"
                    ),
                ));
            }
            if p_type != PT_LOAD {
                continue;
            }
            let p_flags = read_u32_le(elf_bytes, ph_off + 4).ok_or_else(|| {
                PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "truncated PT_LOAD flags")
            })?;
            let p_offset = read_u64_le(elf_bytes, ph_off + 8).ok_or_else(|| {
                PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "truncated PT_LOAD offset")
            })?;
            let p_vaddr = read_u64_le(elf_bytes, ph_off + 16).ok_or_else(|| {
                PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "truncated PT_LOAD vaddr")
            })?;
            let p_paddr = read_u64_le(elf_bytes, ph_off + 24).ok_or_else(|| {
                PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "truncated PT_LOAD paddr")
            })?;
            let p_filesz = read_u64_le(elf_bytes, ph_off + 32).ok_or_else(|| {
                PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "truncated PT_LOAD filesz")
            })?;
            let p_memsz = read_u64_le(elf_bytes, ph_off + 40).ok_or_else(|| {
                PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "truncated PT_LOAD memsz")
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
        if matches!(mode, ElfBindingMode::StaticPvhExec) {
            check_static_pvh_no_reloc_sections(elf_bytes, hdr.e_shoff, hdr.e_shentsize, hdr.e_shnum)?;
        }
        validate_pt_load_geometry(&pt_loads, elf_bytes.len() as u64).map_err(|e| {
            PilotBindingError::new(
                E_IMAGE_LOADER_BYTES_MISMATCH,
                format!("ELF64 PT_LOAD geometry invalid: {e:?}"),
            )
        })?;
        if matches!(mode, ElfBindingMode::StaticPvhExec) {
            validate_pvh_physical_placement(&pt_loads).map_err(|e| {
                PilotBindingError::new(
                    E_ELF_PVH_PHYSICAL_INVALID,
                    format!("ELF64 PVH physical placement invalid: {e:?}"),
                )
            })?;
        }
        let seg_idx =
            find_containing_pt_load(&pt_loads, slot_vaddr, claimed_extent_len, PF_R | PF_X, PF_W)
                .map_err(|e| {
                    PilotBindingError::new(
                        E_IMAGE_LOADER_BYTES_MISMATCH,
                        format!("ELF64 RX slot containment failed: {e:?}"),
                    )
                })?;
        let seg = pt_loads[seg_idx];
        let seg_rel = slot_vaddr.checked_sub(seg.p_vaddr).ok_or_else(|| {
            PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "slot_vaddr underflow")
        })?;
        let rel_end = seg_rel.checked_add(claimed_extent_len).ok_or_else(|| {
            PilotBindingError::new(E_IMAGE_EXTRA_EXEC_BYTES, "slot extent overflow")
        })?;
        if rel_end > seg.p_filesz {
            return Err(PilotBindingError::new(
                E_IMAGE_LOADER_BYTES_MISMATCH,
                "RX slot extends into non-file-backed PT_LOAD tail",
            ));
        }
        let file_start = seg
            .p_offset
            .checked_add(seg_rel)
            .and_then(|v| usize::try_from(v).ok())
            .ok_or_else(|| {
                PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "ELF file offset overflow")
            })?;
        let file_len = usize::try_from(claimed_extent_len).map_err(|_| {
            PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "extent exceeds usize")
        })?;
        let file_end = file_start.checked_add(file_len).ok_or_else(|| {
            PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "ELF file end overflow")
        })?;
        let rx_slice = elf_bytes.get(file_start..file_end).ok_or_else(|| {
            PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "ELF file slice out of bounds")
        })?;
        Self::check(rx_slice, claimed_extent_len, fragments, epilogue_offset)
    }

    pub const fn artifact_blake3(&self) -> [u8; 32] {
        self.artifact_blake3
    }

    pub const fn extent_len(&self) -> u64 {
        self.extent_len
    }

    pub const fn fragment_count(&self) -> usize {
        self.fragment_count
    }

    pub const fn epilogue_offset(&self) -> u64 {
        self.epilogue_offset
    }

    pub fn fragment_starts(&self) -> &[u64] {
        &self.fragment_starts
    }

    pub const fn binding_blake3(&self) -> [u8; 32] {
        self.binding_blake3
    }
}

fn check_static_pvh_no_reloc_sections(
    elf_bytes: &[u8],
    e_shoff: u64,
    e_shentsize: u16,
    e_shnum: u16,
) -> Result<(), PilotBindingError> {
    if e_shnum == 0 {
        if e_shoff != 0 {
            return Err(PilotBindingError::new(
                E_ELF_DYNAMIC_FORBIDDEN,
                "StaticPvhExec rejects extended section header table (e_shnum == 0 with non-zero e_shoff)",
            ));
        }
        return Ok(());
    }
    if e_shoff == 0 || e_shentsize != ELF64_SHENTSIZE {
        return Err(PilotBindingError::new(
            E_IMAGE_LOADER_BYTES_MISMATCH,
            format!(
                "invalid ELF64 section header geometry: e_shoff={e_shoff}, e_shentsize={e_shentsize}, e_shnum={e_shnum}"
            ),
        ));
    }
    for idx in 0..usize::from(e_shnum) {
        let sh_off = usize::try_from(e_shoff)
            .ok()
            .and_then(|base| base.checked_add(idx.checked_mul(usize::from(ELF64_SHENTSIZE))?))
            .ok_or_else(|| {
                PilotBindingError::new(
                    E_IMAGE_LOADER_BYTES_MISMATCH,
                    "ELF64 section header offset overflow",
                )
            })?;
        let sh_end = sh_off
            .checked_add(usize::from(ELF64_SHENTSIZE))
            .ok_or_else(|| {
                PilotBindingError::new(
                    E_IMAGE_LOADER_BYTES_MISMATCH,
                    "ELF64 section header end overflow",
                )
            })?;
        if sh_end > elf_bytes.len() {
            return Err(PilotBindingError::new(
                E_IMAGE_LOADER_BYTES_MISMATCH,
                "truncated ELF64 section header table",
            ));
        }
        let sh_type = read_u32_le(elf_bytes, sh_off + 4).ok_or_else(|| {
            PilotBindingError::new(
                E_IMAGE_LOADER_BYTES_MISMATCH,
                "truncated ELF64 section header sh_type",
            )
        })?;
        if matches!(sh_type, SHT_REL | SHT_RELA | SHT_RELR | SHT_DYNAMIC) {
            return Err(PilotBindingError::new(
                E_ELF_DYNAMIC_FORBIDDEN,
                format!("StaticPvhExec forbids dynamic/relocation section sh_type={sh_type}"),
            ));
        }
    }
    Ok(())
}

struct DecodedX86Insn {
    len: usize,
    branch_target: Option<u64>,
}

fn decode_modrm(bytes: &[u8], pos: usize) -> Result<(u8, usize), &'static str> {
    let modrm = *bytes.get(pos).ok_or("truncated ModRM byte")?;
    let mod_bits = modrm >> 6;
    let rm = modrm & 0x07;
    let mut extra = 0usize;
    if mod_bits != 3 {
        if rm == 4 {
            let sib = *bytes.get(pos + 1).ok_or("truncated SIB byte")?;
            extra += 1;
            let base = sib & 0x07;
            if (mod_bits == 0 && base == 5) || mod_bits == 2 {
                extra += 4;
            } else if mod_bits == 1 {
                extra += 1;
            }
        } else if (mod_bits == 0 && rm == 5) || mod_bits == 2 {
            extra += 4;
        } else if mod_bits == 1 {
            extra += 1;
        }
    }
    let total = pos
        .checked_add(1)
        .and_then(|v| v.checked_add(extra))
        .ok_or("ModRM length overflow")?;
    if total > bytes.len() {
        return Err("truncated ModRM displacement");
    }
    Ok((modrm, 1 + extra))
}

fn resolve_rel_target(insn_end: u64, disp: i64) -> Result<u64, PilotBindingError> {
    let target = if disp >= 0 {
        insn_end.checked_add(disp as u64)
    } else {
        insn_end.checked_sub(disp.unsigned_abs())
    };
    target.ok_or_else(|| {
        PilotBindingError::new(
            E_IMAGE_INVALID_JUMP_TARGET,
            format!("decoded x86-64 branch target from {insn_end} + ({disp}) underflows/overflows"),
        )
    })
}

fn decode_x86_64_one(bytes: &[u8], pc: u64) -> Result<DecodedX86Insn, PilotBindingError> {
    let undec = |msg: &str| {
        PilotBindingError::new(
            E_IMAGE_UNDECODABLE_INSTRUCTION,
            format!("undecodable x86-64 instruction at offset {pc}: {msg}"),
        )
    };
    if bytes.is_empty() {
        return Err(undec("empty instruction slice"));
    }
    let mut pos = 0usize;
    let mut has_66 = false;
    if bytes[pos] == 0x66 {
        has_66 = true;
        pos += 1;
    }
    let mut rex: Option<u8> = None;
    if let Some(&b) = bytes.get(pos) {
        if (0x40..=0x4f).contains(&b) {
            rex = Some(b);
            pos += 1;
        }
    }
    let rex_w = rex.map(|r| (r & 0x08) != 0).unwrap_or(false);
    let op = *bytes.get(pos).ok_or_else(|| undec("truncated after prefix"))?;
    pos += 1;

    if has_66 {
        // Only canonical 16-bit mov (`66 [REX] 89/8b /r`, non-REX.W), `66 90` NOP, and
        // `66 [REX] b8..bf imm16` are admitted with operand-size override prefix 0x66.
        if rex_w {
            return Err(undec("0x66 prefix combined with REX.W is not admitted"));
        }
        return match op {
            0x90 if rex.is_none() => Ok(DecodedX86Insn {
                len: pos,
                branch_target: None,
            }),
            0x89 | 0x8b => {
                let (_, mlen) = decode_modrm(bytes, pos).map_err(undec)?;
                Ok(DecodedX86Insn {
                    len: pos + mlen,
                    branch_target: None,
                })
            }
            0xb8..=0xbf => {
                if pos + 2 > bytes.len() {
                    return Err(undec("truncated imm16"));
                }
                Ok(DecodedX86Insn {
                    len: pos + 2,
                    branch_target: None,
                })
            }
            _ => Err(undec("unsupported opcode with 0x66 prefix")),
        };
    }

    match op {
        // Single-byte control / stack / nop / sign-extend
        0x90 | 0xc3 | 0x50..=0x5f | 0x98 | 0x99 => Ok(DecodedX86Insn {
            len: pos,
            branch_target: None,
        }),
        0xcc => {
            if rex.is_some() {
                return Err(undec("int3 with REX prefix rejected"));
            }
            Ok(DecodedX86Insn {
                len: pos,
                branch_target: None,
            })
        }
        // Relative branches: jmp rel8, jcc rel8, jmp rel32, call rel32
        0xeb | 0x70..=0x7f => {
            if rex.is_some() {
                return Err(undec("rel8 branch with REX prefix rejected"));
            }
            let disp = *bytes.get(pos).ok_or_else(|| undec("truncated rel8"))? as i8;
            let len = pos + 1;
            let insn_end = pc
                .checked_add(len as u64)
                .ok_or_else(|| undec("pc overflow"))?;
            let target = resolve_rel_target(insn_end, i64::from(disp))?;
            Ok(DecodedX86Insn {
                len,
                branch_target: Some(target),
            })
        }
        0xe8 | 0xe9 => {
            if rex.is_some() {
                return Err(undec("rel32 call/jmp with REX prefix rejected"));
            }
            let raw = read_u32_le(bytes, pos).ok_or_else(|| undec("truncated rel32"))?;
            let disp = raw as i32;
            let len = pos + 4;
            let insn_end = pc
                .checked_add(len as u64)
                .ok_or_else(|| undec("pc overflow"))?;
            let target = resolve_rel_target(insn_end, i64::from(disp))?;
            Ok(DecodedX86Insn {
                len,
                branch_target: Some(target),
            })
        }
        // mov reg, imm32/imm64
        0xb8..=0xbf => {
            let imm_len = if rex_w { 8 } else { 4 };
            if pos + imm_len > bytes.len() {
                return Err(undec("truncated mov immediate"));
            }
            Ok(DecodedX86Insn {
                len: pos + imm_len,
                branch_target: None,
            })
        }
        // Accumulator imm8 / imm32 ALU & test
        0x04 | 0x0c | 0x14 | 0x1c | 0x24 | 0x2c | 0x34 | 0x3c | 0xa8 => {
            if pos + 1 > bytes.len() {
                return Err(undec("truncated imm8"));
            }
            Ok(DecodedX86Insn {
                len: pos + 1,
                branch_target: None,
            })
        }
        0x05 | 0x0d | 0x15 | 0x1d | 0x25 | 0x2d | 0x35 | 0x3d | 0xa9 => {
            if pos + 4 > bytes.len() {
                return Err(undec("truncated imm32"));
            }
            Ok(DecodedX86Insn {
                len: pos + 4,
                branch_target: None,
            })
        }
        // Standard ModRM ALU, test, mov
        0x00..=0x03
        | 0x08..=0x0b
        | 0x10..=0x13
        | 0x18..=0x1b
        | 0x20..=0x23
        | 0x28..=0x2b
        | 0x30..=0x33
        | 0x38..=0x3b
        | 0x84
        | 0x85
        | 0x88..=0x8b => {
            let (_, mlen) = decode_modrm(bytes, pos).map_err(undec)?;
            Ok(DecodedX86Insn {
                len: pos + mlen,
                branch_target: None,
            })
        }
        // movsxd r64, r/m32
        0x63 => {
            let (_, mlen) = decode_modrm(bytes, pos).map_err(undec)?;
            Ok(DecodedX86Insn {
                len: pos + mlen,
                branch_target: None,
            })
        }
        // lea r, m (register operand mod==3 is illegal in x86-64)
        0x8d => {
            let (modrm, mlen) = decode_modrm(bytes, pos).map_err(undec)?;
            if (modrm >> 6) == 3 {
                return Err(undec("lea with register operand (mod=3) is invalid"));
            }
            Ok(DecodedX86Insn {
                len: pos + mlen,
                branch_target: None,
            })
        }
        // ALU r/m, imm8 / imm32 and imul r, r/m, imm8 / imm32
        0x80 | 0x83 | 0x6b => {
            let (_, mlen) = decode_modrm(bytes, pos).map_err(undec)?;
            let end = pos + mlen + 1;
            if end > bytes.len() {
                return Err(undec("truncated imm8"));
            }
            Ok(DecodedX86Insn {
                len: end,
                branch_target: None,
            })
        }
        0x81 | 0x69 => {
            let (_, mlen) = decode_modrm(bytes, pos).map_err(undec)?;
            let end = pos + mlen + 4;
            if end > bytes.len() {
                return Err(undec("truncated imm32"));
            }
            Ok(DecodedX86Insn {
                len: end,
                branch_target: None,
            })
        }
        // mov r/m, imm (/0 only)
        0xc6 | 0xc7 => {
            let (modrm, mlen) = decode_modrm(bytes, pos).map_err(undec)?;
            let reg = (modrm >> 3) & 0x07;
            if reg != 0 {
                return Err(undec("invalid ModRM reg extension for mov r/m, imm"));
            }
            let imm_len = if op == 0xc6 { 1 } else { 4 };
            let end = pos + mlen + imm_len;
            if end > bytes.len() {
                return Err(undec("truncated mov r/m immediate"));
            }
            Ok(DecodedX86Insn {
                len: end,
                branch_target: None,
            })
        }
        // Shift/rotate group (rol=/0, ror=/1, shl=/4, shr=/5, sar=/7; /2, /3, /6 rejected)
        0xc0 | 0xc1 | 0xd0..=0xd3 => {
            let (modrm, mlen) = decode_modrm(bytes, pos).map_err(undec)?;
            let reg = (modrm >> 3) & 0x07;
            if !matches!(reg, 0 | 1 | 4 | 5 | 7) {
                return Err(undec("invalid shift/rotate ModRM reg extension"));
            }
            let imm_len = if matches!(op, 0xc0 | 0xc1) { 1 } else { 0 };
            let end = pos + mlen + imm_len;
            if end > bytes.len() {
                return Err(undec("truncated shift/rotate immediate"));
            }
            Ok(DecodedX86Insn {
                len: end,
                branch_target: None,
            })
        }
        // Group 3: test (/0 + imm), not (/2), neg (/3), mul (/4), imul (/5), div (/6), idiv (/7)
        0xf6 | 0xf7 => {
            let (modrm, mlen) = decode_modrm(bytes, pos).map_err(undec)?;
            let reg = (modrm >> 3) & 0x07;
            if reg == 1 {
                return Err(undec("invalid Group 3 /1 encoding"));
            }
            let imm_len = if reg == 0 {
                if op == 0xf6 {
                    1
                } else {
                    4
                }
            } else {
                0
            };
            let end = pos + mlen + imm_len;
            if end > bytes.len() {
                return Err(undec("truncated Group 3 test immediate"));
            }
            Ok(DecodedX86Insn {
                len: end,
                branch_target: None,
            })
        }
        // Group 5: inc (/0) and dec (/1) ONLY (explicitly rejects /2 indirect call, /4 indirect jmp, /7 invalid!)
        0xff => {
            let (modrm, mlen) = decode_modrm(bytes, pos).map_err(undec)?;
            let reg = (modrm >> 3) & 0x07;
            if !matches!(reg, 0 | 1) {
                return Err(undec("unsupported or invalid 0xFF ModRM reg extension"));
            }
            Ok(DecodedX86Insn {
                len: pos + mlen,
                branch_target: None,
            })
        }
        // Two-byte 0x0F escape
        0x0f => {
            let op2 = *bytes
                .get(pos)
                .ok_or_else(|| undec("truncated 0x0F escape"))?;
            pos += 1;
            match op2 {
                // jcc rel32
                0x80..=0x8f => {
                    if rex.is_some() {
                        return Err(undec("0x0F jcc rel32 with REX prefix rejected"));
                    }
                    let raw = read_u32_le(bytes, pos).ok_or_else(|| undec("truncated jcc rel32"))?;
                    let disp = raw as i32;
                    let len = pos + 4;
                    let insn_end = pc
                        .checked_add(len as u64)
                        .ok_or_else(|| undec("pc overflow"))?;
                    let target = resolve_rel_target(insn_end, i64::from(disp))?;
                    Ok(DecodedX86Insn {
                        len,
                        branch_target: Some(target),
                    })
                }
                // cmovcc, setcc, imul r,r/m, movzx, movsx
                0x40..=0x4f | 0x90..=0x9f | 0xaf | 0xb6 | 0xb7 | 0xbe | 0xbf => {
                    let (_, mlen) = decode_modrm(bytes, pos).map_err(undec)?;
                    Ok(DecodedX86Insn {
                        len: pos + mlen,
                        branch_target: None,
                    })
                }
                // bswap r32/r64
                0xc8..=0xcf => Ok(DecodedX86Insn {
                    len: pos,
                    branch_target: None,
                }),
                // multi-byte NOP (`0f 1f /0`)
                0x1f => {
                    let (modrm, mlen) = decode_modrm(bytes, pos).map_err(undec)?;
                    if ((modrm >> 3) & 0x07) != 0 {
                        return Err(undec("invalid 0x0F 0x1F ModRM reg extension"));
                    }
                    Ok(DecodedX86Insn {
                        len: pos + mlen,
                        branch_target: None,
                    })
                }
                _ => Err(undec("unsupported or invalid 0x0F escape opcode")),
            }
        }
        _ => Err(undec("unsupported or invalid x86-64 opcode")),
    }
}

fn decode_x86_64_fragment_and_targets(
    frag_idx: usize,
    frag_offset: u64,
    bytes: &[u8],
) -> Result<Vec<u64>, PilotBindingError> {
    let mut rel = 0usize;
    let mut targets = Vec::new();
    while rel < bytes.len() {
        let pc = frag_offset.checked_add(rel as u64).ok_or_else(|| {
            PilotBindingError::new(
                E_IMAGE_UNDECODABLE_INSTRUCTION,
                format!("fragment[{frag_idx}] pc overflow at rel {rel}"),
            )
        })?;
        let insn = decode_x86_64_one(&bytes[rel..], pc)?;
        if insn.len == 0 || rel + insn.len > bytes.len() {
            return Err(PilotBindingError::new(
                E_IMAGE_UNDECODABLE_INSTRUCTION,
                format!("fragment[{frag_idx}] instruction at offset {pc} crosses fragment boundary"),
            ));
        }
        if let Some(target) = insn.branch_target {
            targets.push(target);
        }
        rel += insn.len;
    }
    Ok(targets)
}

fn compute_image_binding_blake3(
    artifact_blake3: [u8; 32],
    extent_len: u64,
    epilogue_offset: u64,
    fragment_starts: &[u64],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(&artifact_blake3);
    h.update(&extent_len.to_le_bytes());
    h.update(&epilogue_offset.to_le_bytes());
    h.update(&(fragment_starts.len() as u64).to_le_bytes());
    for off in fragment_starts {
        h.update(&off.to_le_bytes());
    }
    *h.finalize().as_bytes()
}

/// Sealed consumer-owned `NobleNativeRefine` pilot statement (private fields, ZERO `Deserialize`).
///
/// Binds the consumer-parsed `.nssa` source hash (`ssa_blake3`), the validated loader-view
/// image binding (`ValidatedImageBinding`), optional pinned `spec_id`, and lowering metadata
/// under a single deterministic `statement_blake3`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerPilotStatement {
    fn_name: String,
    lowering: String,
    ssa_blake3: [u8; 32],
    spec_id: Option<[u8; 32]>,
    frame_bytes: u64,
    image_binding: ValidatedImageBinding,
    statement_blake3: [u8; 32],
    authority_token: ConsumerAuthorityToken,
}

impl ConsumerPilotStatement {
    /// Builds a consumer-owned `NobleNativeRefine` pilot statement directly from `.nssa` source,
    /// untrusted [`LocationHints`], and authoritative `loader_rx_bytes`.
    pub fn build(
        parser: &dyn NssaSourceParserPort,
        nssa_source: &str,
        hints: &LocationHints,
        loader_rx_bytes: &[u8],
        claimed_extent_len: u64,
        spec_id: Option<[u8; 32]>,
    ) -> Result<Self, PilotBindingError> {
        let parsed = parser.parse_and_hash_nssa(nssa_source)?;
        let LocationHints {
            lowering,
            claimed_fn_name,
            claimed_ssa_blake3,
            claimed_text_blake3,
            claimed_text_bytes,
            epilogue_offset,
            frame_bytes,
            fragments,
        } = hints;

        if *claimed_ssa_blake3 != parsed.ssa_blake3() {
            return Err(PilotBindingError::new(
                E_PILOT_SOURCE_AUTHORITY_MISMATCH,
                "compiler location-hint ssa_blake3 disagrees with consumer-parsed .nssa source",
            ));
        }
        if claimed_fn_name != parsed.fn_name() {
            return Err(PilotBindingError::new(
                E_PILOT_SOURCE_AUTHORITY_MISMATCH,
                format!(
                    "compiler location-hint fn_name `{claimed_fn_name}` disagrees with consumer-parsed `{}`",
                    parsed.fn_name()
                ),
            ));
        }

        let image_binding = ValidatedImageBinding::check(
            loader_rx_bytes,
            claimed_extent_len,
            fragments,
            *epilogue_offset,
        )?;

        if *claimed_text_bytes != image_binding.extent_len() {
            return Err(PilotBindingError::new(
                E_IMAGE_LOADER_BYTES_MISMATCH,
                format!(
                    "location-hint claimed_text_bytes ({claimed_text_bytes}) disagrees with validated extent ({})",
                    image_binding.extent_len()
                ),
            ));
        }
        if *claimed_text_blake3 != image_binding.artifact_blake3() {
            return Err(PilotBindingError::new(
                E_IMAGE_LOADER_BYTES_MISMATCH,
                "location-hint claimed_text_blake3 disagrees with validated loader-view bytes",
            ));
        }

        let statement_blake3 = compute_pilot_statement_blake3(
            parsed.fn_name(),
            lowering,
            parsed.ssa_blake3(),
            spec_id,
            *frame_bytes,
            &image_binding,
        );
        let authority_token =
            ConsumerAuthorityToken::mint_consumer_owned(statement_blake3).map_err(|e| {
                PilotBindingError::new(E_PILOT_SOURCE_AUTHORITY_MISMATCH, e.message)
            })?;

        Ok(Self {
            fn_name: parsed.fn_name().to_string(),
            lowering: lowering.clone(),
            ssa_blake3: parsed.ssa_blake3(),
            spec_id,
            frame_bytes: *frame_bytes,
            image_binding,
            statement_blake3,
            authority_token,
        })
    }

    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub fn lowering(&self) -> &str {
        &self.lowering
    }

    pub const fn ssa_blake3(&self) -> [u8; 32] {
        self.ssa_blake3
    }

    pub const fn artifact_blake3(&self) -> [u8; 32] {
        self.image_binding.artifact_blake3()
    }

    pub const fn spec_id(&self) -> Option<[u8; 32]> {
        self.spec_id
    }

    pub const fn frame_bytes(&self) -> u64 {
        self.frame_bytes
    }

    pub fn image_binding(&self) -> &ValidatedImageBinding {
        &self.image_binding
    }

    pub const fn statement_blake3(&self) -> [u8; 32] {
        self.statement_blake3
    }

    /// Returns the unforgeable consumer-owned [`ConsumerAuthorityToken`] minted when this
    /// statement was constructed directly from consumer-parsed `.nssa` and validated loader bytes.
    pub const fn authority_token(&self) -> ConsumerAuthorityToken {
        self.authority_token
    }
}

fn compute_pilot_statement_blake3(
    fn_name: &str,
    lowering: &str,
    ssa_blake3: [u8; 32],
    spec_id: Option<[u8; 32]>,
    frame_bytes: u64,
    image_binding: &ValidatedImageBinding,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(PILOT_STATEMENT_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(&(fn_name.len() as u64).to_le_bytes());
    h.update(fn_name.as_bytes());
    h.update(&(lowering.len() as u64).to_le_bytes());
    h.update(lowering.as_bytes());
    h.update(&ssa_blake3);
    match spec_id {
        None => {
            h.update(&[0u8]);
        }
        Some(id) => {
            h.update(&[1u8]);
            h.update(&id);
        }
    }
    h.update(&frame_bytes.to_le_bytes());
    h.update(&image_binding.binding_blake3());
    *h.finalize().as_bytes()
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    struct StubParser;
    impl NssaSourceParserPort for StubParser {
        fn parse_and_hash_nssa(
            &self,
            source_utf8: &str,
        ) -> Result<ConsumerParsedNssa, PilotBindingError> {
            let hash = *blake3::hash(source_utf8.as_bytes()).as_bytes();
            ConsumerParsedNssa::new("demo_fn", hash, 4, 8)
        }
    }

    #[test]
    fn image_binding_checks_all_six_failure_classes() {
        let rx = vec![0x55u8, 0x48, 0x89, 0xe5, 0x31, 0xc0, 0x5d, 0xc3];
        let good_frags = vec![
            HintFragment {
                offset: 0,
                len: 4,
                bytes: rx[0..4].to_vec(),
                jump_targets: vec![4],
            },
            HintFragment {
                offset: 4,
                len: 4,
                bytes: rx[4..8].to_vec(),
                jump_targets: vec![],
            },
        ];
        let ok = ValidatedImageBinding::check(&rx, 8, &good_frags, 4).expect("valid image");
        assert_eq!(ok.extent_len(), 8);
        assert_eq!(ok.fragment_count(), 2);

        // 1. Displaced / out-of-order
        let swapped = vec![good_frags[1].clone(), good_frags[0].clone()];
        assert_eq!(
            ValidatedImageBinding::check(&rx, 8, &swapped, 4)
                .expect_err("swapped")
                .code,
            E_IMAGE_FRAGMENT_DISPLACED
        );

        // 2. Duplicate offset
        let dup = vec![good_frags[0].clone(), good_frags[0].clone()];
        assert_eq!(
            ValidatedImageBinding::check(&rx, 8, &dup, 0)
                .expect_err("duplicate")
                .code,
            E_IMAGE_FRAGMENT_DUPLICATE
        );

        // 3. Omitted undecodable gap
        let mut rx_gap = rx[0..4].to_vec();
        rx_gap.extend_from_slice(&[0x0f, 0x0b]); // omitted ud2 gap
        rx_gap.extend_from_slice(&rx[4..8]);
        let gapped = vec![
            good_frags[0].clone(),
            HintFragment {
                offset: 6,
                len: 4,
                bytes: rx[4..8].to_vec(),
                jump_targets: vec![],
            },
        ];
        assert_eq!(
            ValidatedImageBinding::check(&rx_gap, 10, &gapped, 6)
                .expect_err("gap")
                .code,
            E_IMAGE_UNDECODABLE_GAP
        );

        // 4. Extra executable bytes
        let mut rx_extra = rx.clone();
        rx_extra.extend_from_slice(&[0x90, 0xc3]);
        assert_eq!(
            ValidatedImageBinding::check(&rx_extra, 8, &good_frags, 4)
                .expect_err("extra exec")
                .code,
            E_IMAGE_EXTRA_EXEC_BYTES
        );

        // 5. Differing loader bytes
        let mut rx_tampered = rx.clone();
        rx_tampered[5] ^= 0x01;
        assert_eq!(
            ValidatedImageBinding::check(&rx_tampered, 8, &good_frags, 4)
                .expect_err("loader mismatch")
                .code,
            E_IMAGE_LOADER_BYTES_MISMATCH
        );

        // 6. Invalid jump target
        let mut bad_jmp = good_frags.clone();
        bad_jmp[0].jump_targets = vec![5]; // mid-fragment!
        assert_eq!(
            ValidatedImageBinding::check(&rx, 8, &bad_jmp, 4)
                .expect_err("bad jump")
                .code,
            E_IMAGE_INVALID_JUMP_TARGET
        );
    }

    #[test]
    fn pilot_statement_rejects_tampered_compiler_source_hint() {
        let src = "fn demo_fn() -> i64 { ret 0 }";
        let rx = vec![0x31u8, 0xc0, 0xc3];
        let hints = LocationHints {
            lowering: "regalloc".to_string(),
            claimed_fn_name: "demo_fn".to_string(),
            claimed_ssa_blake3: [0xEEu8; 32], // tampered!
            claimed_text_blake3: *blake3::hash(&rx).as_bytes(),
            claimed_text_bytes: 3,
            epilogue_offset: 0,
            frame_bytes: 0,
            fragments: vec![HintFragment {
                offset: 0,
                len: 3,
                bytes: rx.clone(),
                jump_targets: vec![],
            }],
        };
        let err = ConsumerPilotStatement::build(&StubParser, src, &hints, &rx, 3, None)
            .expect_err("must reject tampered source hint");
        assert_eq!(err.code, E_PILOT_SOURCE_AUTHORITY_MISMATCH);
    }

    #[test]
    fn x86_64_decoder_accepts_mem_fill_and_rejects_invalid_opcodes_and_undeclared_jumps() {
        // Real 47-byte mem_fill image from NobleMemFillBytes.lean
        let b000 = vec![
            0x49u8, 0x89, 0xf3, 0x49, 0x89, 0xd1, 0x49, 0x89, 0xc8, 0x4d, 0x89, 0xc2, 0x49, 0x81,
            0xe2, 0xff, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc0,
        ];
        let b016 = vec![0x4du8, 0x39, 0xc8, 0x0f, 0x83, 0x0c, 0x00, 0x00, 0x00];
        let b01f = vec![0x47u8, 0x88, 0x14, 0x03];
        let b023 = vec![0x49u8, 0xff, 0xc0, 0xe9, 0xeb, 0xff, 0xff, 0xff];
        let b02b = vec![0x4cu8, 0x89, 0xc8, 0xc3];
        let mut mem_fill_rx = Vec::new();
        mem_fill_rx.extend_from_slice(&b000);
        mem_fill_rx.extend_from_slice(&b016);
        mem_fill_rx.extend_from_slice(&b01f);
        mem_fill_rx.extend_from_slice(&b023);
        mem_fill_rx.extend_from_slice(&b02b);
        assert_eq!(mem_fill_rx.len(), 47);

        let frags = vec![
            HintFragment {
                offset: 0x0,
                len: b000.len() as u64,
                bytes: b000,
                jump_targets: vec![],
            },
            HintFragment {
                offset: 0x16,
                len: b016.len() as u64,
                bytes: b016,
                jump_targets: vec![0x2b],
            },
            HintFragment {
                offset: 0x1f,
                len: b01f.len() as u64,
                bytes: b01f,
                jump_targets: vec![],
            },
            HintFragment {
                offset: 0x23,
                len: b023.len() as u64,
                bytes: b023,
                jump_targets: vec![0x16],
            },
            HintFragment {
                offset: 0x2b,
                len: b02b.len() as u64,
                bytes: b02b,
                jump_targets: vec![],
            },
        ];
        let binding = ValidatedImageBinding::check(&mem_fill_rx, 47, &frags, 0x2b)
            .expect("real mem_fill image must decode and bind cleanly");
        assert_eq!(binding.extent_len(), 47);

        // Omitting a real decoded branch target from jump_targets fails with E_IMAGE_UNDECLARED_BRANCH_TARGET!
        let mut missing_target = frags.clone();
        missing_target[1].jump_targets.clear();
        assert_eq!(
            ValidatedImageBinding::check(&mem_fill_rx, 47, &missing_target, 0x2b)
                .expect_err("undeclared branch target")
                .code,
            E_IMAGE_UNDECLARED_BRANCH_TARGET
        );

        // Invalid x86-64 opcode 0x06 (PUSH ES, invalid in 64-bit mode) rejected!
        let bad_06 = vec![0x06u8, 0xc3];
        let bad_06_frags = vec![HintFragment {
            offset: 0,
            len: 2,
            bytes: bad_06.clone(),
            jump_targets: vec![],
        }];
        assert_eq!(
            ValidatedImageBinding::check(&bad_06, 2, &bad_06_frags, 0)
                .expect_err("0x06 invalid in x86-64")
                .code,
            E_IMAGE_UNDECODABLE_INSTRUCTION
        );

        // Invalid 0xFF /7 encoding rejected!
        let bad_ff7 = vec![0xffu8, 0xff, 0xc3];
        let bad_ff7_frags = vec![HintFragment {
            offset: 0,
            len: 3,
            bytes: bad_ff7.clone(),
            jump_targets: vec![],
        }];
        assert_eq!(
            ValidatedImageBinding::check(&bad_ff7, 3, &bad_ff7_frags, 0)
                .expect_err("0xFF /7 invalid")
                .code,
            E_IMAGE_UNDECODABLE_INSTRUCTION
        );

        // Truncated instruction rejected!
        let trunc = vec![0x48u8, 0x89];
        let trunc_frags = vec![HintFragment {
            offset: 0,
            len: 2,
            bytes: trunc.clone(),
            jump_targets: vec![],
        }];
        assert_eq!(
            ValidatedImageBinding::check(&trunc, 2, &trunc_frags, 0)
                .expect_err("truncated mov")
                .code,
            E_IMAGE_UNDECODABLE_INSTRUCTION
        );

        // Undeclared mid-fragment jmp (`eb 01` jumping to offset 3 inside [2..5)) rejected!
        let mid_jmp = vec![0xeb, 0x01, 0x90, 0x90, 0xc3];
        let mid_jmp_frags = vec![
            HintFragment {
                offset: 0,
                len: 2,
                bytes: mid_jmp[0..2].to_vec(),
                jump_targets: vec![],
            },
            HintFragment {
                offset: 2,
                len: 3,
                bytes: mid_jmp[2..5].to_vec(),
                jump_targets: vec![],
            },
        ];
        assert_eq!(
            ValidatedImageBinding::check(&mid_jmp, 5, &mid_jmp_frags, 2)
                .expect_err("mid-fragment jmp")
                .code,
            E_IMAGE_INVALID_JUMP_TARGET
        );
    }
}
