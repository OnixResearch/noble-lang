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
    validate_pt_load_geometry, PtLoadEntry, ELF64_PHENTSIZE, PF_R, PF_W, PF_X,
};

/// Domain tag for canonical BLAKE3 digest of [`ValidatedImageBinding`].
pub const VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN: &str = "noble-validated-image-binding-digest/v1";
/// Domain tag for canonical BLAKE3 digest of [`ConsumerPilotStatement`].
pub const PILOT_STATEMENT_DIGEST_DOMAIN: &str = "noble-native-refine-pilot-stmt/v1";

const PT_LOAD: u32 = 1;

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

    /// Extracts the loader-view `PF_R | PF_X` (non-`PF_W`) ELF64 slot at `slot_vaddr` via
    /// Verus-verified `noble-pcc-elf-core` and checks [`ValidatedImageBinding::check`] directly
    /// against the loader-view segment bytes.
    pub fn check_from_elf64(
        elf_bytes: &[u8],
        slot_vaddr: u64,
        claimed_extent_len: u64,
        fragments: &[HintFragment],
        epilogue_offset: u64,
    ) -> Result<Self, PilotBindingError> {
        let hdr = parse_elf64_header(elf_bytes).map_err(|e| {
            PilotBindingError::new(
                E_IMAGE_LOADER_BYTES_MISMATCH,
                format!("ELF64 header invalid: {e:?}"),
            )
        })?;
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
        validate_pt_load_geometry(&pt_loads, elf_bytes.len() as u64).map_err(|e| {
            PilotBindingError::new(
                E_IMAGE_LOADER_BYTES_MISMATCH,
                format!("ELF64 PT_LOAD geometry invalid: {e:?}"),
            )
        })?;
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

        Ok(Self {
            fn_name: parsed.fn_name().to_string(),
            lowering: lowering.clone(),
            ssa_blake3: parsed.ssa_blake3(),
            spec_id,
            frame_bytes: *frame_bytes,
            image_binding,
            statement_blake3,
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
}
