#![forbid(unsafe_code)]
//! Consumer-Owned `NobleNativeRefine` Pilot Source & Image Binding (`noble-verify-core::pilot_binding`).

use alloc::{collections::BTreeSet, format, string::{String, ToString}, vec::Vec};

use noble_pcc_elf_core::elf64_loader::{
    find_containing_pt_load, parse_elf64_header, read_u32_le, read_u64_le,
    validate_pt_load_geometry, validate_pvh_physical_placement, PtLoadEntry, ELF64_PHENTSIZE,
    ET_DYN, ET_EXEC, PF_R, PF_W, PF_X,
};

use crate::evidence::ConsumerAuthorityToken;
use crate::recipe::{define_coded_error, hash_domain, hash_len_str, hash_opt_32, impl_getters};

pub const VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN: &str = "noble-validated-image-binding-digest/v1";
pub const PILOT_STATEMENT_DIGEST_DOMAIN: &str = "noble-native-refine-pilot-stmt/v1";

const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const ELF64_SHENTSIZE: u16 = 64;
const SHT_RELA: u32 = 4;
const SHT_DYNAMIC: u32 = 6;
const SHT_REL: u32 = 9;
const SHT_RELR: u32 = 19;

pub const E_PILOT_SOURCE_AUTHORITY_MISMATCH: &str = "E_PILOT_SOURCE_AUTHORITY_MISMATCH";
pub const E_PILOT_SOURCE_PARSE_FAILED: &str = "E_PILOT_SOURCE_PARSE_FAILED";
pub const E_IMAGE_FRAGMENT_DISPLACED: &str = "E_IMAGE_FRAGMENT_DISPLACED";
pub const E_IMAGE_FRAGMENT_DUPLICATE: &str = "E_IMAGE_FRAGMENT_DUPLICATE";
pub const E_IMAGE_UNDECODABLE_GAP: &str = "E_IMAGE_UNDECODABLE_GAP";
pub const E_IMAGE_EXTRA_EXEC_BYTES: &str = "E_IMAGE_EXTRA_EXEC_BYTES";
pub const E_IMAGE_LOADER_BYTES_MISMATCH: &str = "E_IMAGE_LOADER_BYTES_MISMATCH";
pub const E_IMAGE_INVALID_JUMP_TARGET: &str = "E_IMAGE_INVALID_JUMP_TARGET";
pub const E_IMAGE_UNDECODABLE_INSTRUCTION: &str = "E_IMAGE_UNDECODABLE_INSTRUCTION";
pub const E_IMAGE_UNDECLARED_BRANCH_TARGET: &str = "E_IMAGE_UNDECLARED_BRANCH_TARGET";
pub const E_ELF_NOT_ET_EXEC: &str = "E_ELF_NOT_ET_EXEC";
pub const E_ELF_DYNAMIC_FORBIDDEN: &str = "E_ELF_DYNAMIC_FORBIDDEN";
pub const E_ELF_PVH_PHYSICAL_INVALID: &str = "E_ELF_PVH_PHYSICAL_INVALID";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ElfBindingMode { StaticPvhExec, DynamicSharedObject }

define_coded_error!(PilotBindingError);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerParsedNssa {
    fn_name: String,
    ssa_blake3: [u8; 32],
    arity: usize,
    num_slots: usize,
}

impl_getters!(ConsumerParsedNssa { ref fn_name: str, copy ssa_blake3: [u8; 32], copy arity: usize, copy num_slots: usize });

impl ConsumerParsedNssa {
    pub fn new(fn_name: impl Into<String>, ssa_blake3: [u8; 32], arity: usize, num_slots: usize) -> Result<Self, PilotBindingError> {
        let fn_name = fn_name.into();
        if fn_name.is_empty() {
            return Err(PilotBindingError::new(E_PILOT_SOURCE_PARSE_FAILED, "consumer-parsed NSSA function name must be non-empty"));
        }
        Ok(Self { fn_name, ssa_blake3, arity, num_slots })
    }
}

pub trait NssaSourceParserPort {
    fn parse_and_hash_nssa(&self, source_utf8: &str) -> Result<ConsumerParsedNssa, PilotBindingError>;
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HintFragment { pub offset: u64, pub len: u64, pub bytes: Vec<u8>, pub jump_targets: Vec<u64> }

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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedImageBinding {
    artifact_blake3: [u8; 32],
    extent_len: u64,
    fragment_count: usize,
    epilogue_offset: u64,
    fragment_starts: Vec<u64>,
    binding_blake3: [u8; 32],
}

impl_getters!(ValidatedImageBinding {
    copy artifact_blake3: [u8; 32], copy extent_len: u64, copy fragment_count: usize,
    copy epilogue_offset: u64, ref fragment_starts: [u64], copy binding_blake3: [u8; 32],
});

impl ValidatedImageBinding {
    pub fn check(
        loader_rx_bytes: &[u8], claimed_extent_len: u64, fragments: &[HintFragment], epilogue_offset: u64,
    ) -> Result<Self, PilotBindingError> {
        if claimed_extent_len == 0 {
            return Err(PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "claimed executable extent length must be non-zero"));
        }
        let loader_len = loader_rx_bytes.len() as u64;
        if loader_len > claimed_extent_len {
            return Err(PilotBindingError::new(E_IMAGE_EXTRA_EXEC_BYTES, format!("loader executable slice has {loader_len} bytes, exceeding claimed extent {claimed_extent_len}")));
        }
        if loader_len < claimed_extent_len {
            return Err(PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, format!("loader executable slice has {loader_len} bytes, fewer than claimed extent {claimed_extent_len}")));
        }
        if fragments.is_empty() {
            return Err(PilotBindingError::new(E_IMAGE_UNDECODABLE_GAP, "fragment table is empty for non-empty executable extent"));
        }

        let (mut seen_offsets, mut fragment_starts, mut order_prev_end) = (BTreeSet::new(), Vec::with_capacity(fragments.len()), 0u64);
        for (idx, HintFragment { offset, len, bytes, jump_targets: _ }) in fragments.iter().enumerate() {
            if *len == 0 || bytes.len() as u64 != *len {
                return Err(PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, format!("fragment[{idx}] at offset {offset} has inconsistent byte length ({} vs declared {len})", bytes.len())));
            }
            if seen_offsets.contains(offset) {
                return Err(PilotBindingError::new(E_IMAGE_FRAGMENT_DUPLICATE, format!("duplicate fragment offset {offset} at fragment[{idx}]")));
            }
            let end = offset.checked_add(*len).ok_or_else(|| PilotBindingError::new(E_IMAGE_EXTRA_EXEC_BYTES, format!("fragment[{idx}] offset {offset} + len {len} overflows u64")))?;
            if end > claimed_extent_len {
                return Err(PilotBindingError::new(E_IMAGE_EXTRA_EXEC_BYTES, format!("fragment[{idx}] [{offset}..{end}) extends past claimed extent {claimed_extent_len}")));
            }
            if idx > 0 && *offset < order_prev_end {
                return Err(PilotBindingError::new(E_IMAGE_FRAGMENT_DISPLACED, format!("fragment[{idx}] at offset {offset} is out of order or overlaps previous end {order_prev_end}")));
            }
            seen_offsets.insert(*offset);
            fragment_starts.push(*offset);
            order_prev_end = end;
        }

        let mut prev_end = 0u64;
        for (idx, HintFragment { offset, len, bytes, jump_targets: _ }) in fragments.iter().enumerate() {
            let end = offset.checked_add(*len).ok_or_else(|| PilotBindingError::new(E_IMAGE_EXTRA_EXEC_BYTES, "fragment offset overflow"))?;
            let start_u = usize::try_from(*offset).map_err(|_| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "fragment offset exceeds platform usize"))?;
            let end_u = usize::try_from(end).map_err(|_| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "fragment end exceeds platform usize"))?;
            let loader_slice = loader_rx_bytes.get(start_u..end_u).ok_or_else(|| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, format!("fragment[{idx}] [{offset}..{end}) out of loader slice bounds")))?;
            if *offset > prev_end {
                let prev_u = usize::try_from(prev_end).unwrap_or(usize::MAX);
                if loader_slice != bytes.as_slice()
                    && loader_rx_bytes.get(prev_u..prev_u.saturating_add(bytes.len())) == Some(bytes.as_slice())
                {
                    return Err(PilotBindingError::new(E_IMAGE_FRAGMENT_DISPLACED, format!("fragment[{idx}] displaced to offset {offset} (bytes match offset {prev_end})")));
                }
                return Err(PilotBindingError::new(E_IMAGE_UNDECODABLE_GAP, format!("omitted undecodable gap [{prev_end}..{offset}) before fragment[{idx}]")));
            }
            if loader_slice != bytes.as_slice() {
                return Err(PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, format!("loader-view bytes at [{offset}..{end}) disagree with fragment[{idx}] bytes")));
            }
            prev_end = end;
        }
        if prev_end < claimed_extent_len {
            return Err(PilotBindingError::new(E_IMAGE_UNDECODABLE_GAP, format!("omitted trailing undecodable bytes [{prev_end}..{claimed_extent_len}) inside claimed extent")));
        }
        if !seen_offsets.contains(&epilogue_offset) {
            return Err(PilotBindingError::new(E_IMAGE_INVALID_JUMP_TARGET, format!("epilogue offset {epilogue_offset} does not match any validated fragment start")));
        }
        for (idx, frag) in fragments.iter().enumerate() {
            for target in &frag.jump_targets {
                if !seen_offsets.contains(target) {
                    return Err(PilotBindingError::new(E_IMAGE_INVALID_JUMP_TARGET, format!("fragment[{idx}] jump target {target} does not land on a validated fragment start")));
                }
            }
            for target in decode_x86_64_fragment_and_targets(idx, frag.offset, &frag.bytes)? {
                if !seen_offsets.contains(&target) {
                    return Err(PilotBindingError::new(E_IMAGE_INVALID_JUMP_TARGET, format!("fragment[{idx}] decoded x86-64 branch target {target} does not land on a validated fragment start")));
                }
                if !frag.jump_targets.contains(&target) {
                    return Err(PilotBindingError::new(E_IMAGE_UNDECLARED_BRANCH_TARGET, format!("fragment[{idx}] decoded x86-64 branch target {target} is missing from declared jump_targets")));
                }
            }
        }

        let artifact_blake3 = *blake3::hash(loader_rx_bytes).as_bytes();
        let mut h = hash_domain(VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN);
        h.update(&artifact_blake3);
        h.update(&claimed_extent_len.to_le_bytes());
        h.update(&epilogue_offset.to_le_bytes());
        h.update(&(fragment_starts.len() as u64).to_le_bytes());
        for off in &fragment_starts { h.update(&off.to_le_bytes()); }
        Ok(Self {
            artifact_blake3,
            extent_len: claimed_extent_len,
            fragment_count: fragments.len(),
            epilogue_offset,
            fragment_starts,
            binding_blake3: *h.finalize().as_bytes(),
        })
    }

    pub fn check_from_elf64(
        elf_bytes: &[u8], slot_vaddr: u64, claimed_extent_len: u64, fragments: &[HintFragment], epilogue_offset: u64,
    ) -> Result<Self, PilotBindingError> {
        Self::check_from_elf64_with_mode(elf_bytes, slot_vaddr, claimed_extent_len, fragments, epilogue_offset, ElfBindingMode::StaticPvhExec)
    }

    pub fn check_from_elf64_with_mode(
        elf_bytes: &[u8], slot_vaddr: u64, claimed_extent_len: u64, fragments: &[HintFragment], epilogue_offset: u64, mode: ElfBindingMode,
    ) -> Result<Self, PilotBindingError> {
        let mismatch = |msg: &str| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, msg);
        let hdr = parse_elf64_header(elf_bytes).map_err(|e| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, format!("ELF64 header invalid: {e:?}")))?;
        let (expected_type, type_err_code, mode_name) = match mode {
            ElfBindingMode::StaticPvhExec => (ET_EXEC, E_ELF_NOT_ET_EXEC, "StaticPvhExec"),
            ElfBindingMode::DynamicSharedObject => (ET_DYN, E_IMAGE_LOADER_BYTES_MISMATCH, "DynamicSharedObject"),
        };
        if hdr.e_type != expected_type {
            return Err(PilotBindingError::new(type_err_code, format!("{mode_name} requires e_type == {expected_type}, got {}", hdr.e_type)));
        }

        let mut pt_loads = Vec::new();
        for idx in 0..usize::from(hdr.e_phnum) {
            let ph_off = usize::try_from(hdr.e_phoff).ok()
                .and_then(|b| b.checked_add(idx.checked_mul(usize::from(ELF64_PHENTSIZE))?))
                .ok_or_else(|| mismatch("ELF64 phdr offset overflow"))?;
            let p_type = read_u32_le(elf_bytes, ph_off).ok_or_else(|| mismatch("truncated ELF64 phdr"))?;
            if matches!(mode, ElfBindingMode::StaticPvhExec) && (p_type == PT_DYNAMIC || p_type == PT_INTERP) {
                return Err(PilotBindingError::new(E_ELF_DYNAMIC_FORBIDDEN, format!("StaticPvhExec forbids dynamic/interpreter program header p_type={p_type}")));
            }
            if p_type != PT_LOAD { continue; }
            pt_loads.push(PtLoadEntry {
                p_flags: read_u32_le(elf_bytes, ph_off + 4).ok_or_else(|| mismatch("truncated PT_LOAD flags"))?,
                p_offset: read_u64_le(elf_bytes, ph_off + 8).ok_or_else(|| mismatch("truncated PT_LOAD offset"))?,
                p_vaddr: read_u64_le(elf_bytes, ph_off + 16).ok_or_else(|| mismatch("truncated PT_LOAD vaddr"))?,
                p_paddr: read_u64_le(elf_bytes, ph_off + 24).ok_or_else(|| mismatch("truncated PT_LOAD paddr"))?,
                p_filesz: read_u64_le(elf_bytes, ph_off + 32).ok_or_else(|| mismatch("truncated PT_LOAD filesz"))?,
                p_memsz: read_u64_le(elf_bytes, ph_off + 40).ok_or_else(|| mismatch("truncated PT_LOAD memsz"))?,
            });
        }
        if matches!(mode, ElfBindingMode::StaticPvhExec) {
            check_static_pvh_no_reloc_sections(elf_bytes, hdr.e_shoff, hdr.e_shentsize, hdr.e_shnum)?;
        }
        validate_pt_load_geometry(&pt_loads, elf_bytes.len() as u64)
            .map_err(|e| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, format!("ELF64 PT_LOAD geometry invalid: {e:?}")))?;
        if matches!(mode, ElfBindingMode::StaticPvhExec) {
            validate_pvh_physical_placement(&pt_loads)
                .map_err(|e| PilotBindingError::new(E_ELF_PVH_PHYSICAL_INVALID, format!("ELF64 PVH physical placement invalid: {e:?}")))?;
        }
        let seg_idx = find_containing_pt_load(&pt_loads, slot_vaddr, claimed_extent_len, PF_R | PF_X, PF_W)
            .map_err(|e| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, format!("ELF64 RX slot containment failed: {e:?}")))?;
        let seg = pt_loads[seg_idx];
        let seg_rel = slot_vaddr.checked_sub(seg.p_vaddr).ok_or_else(|| mismatch("slot_vaddr underflow"))?;
        let rel_end = seg_rel.checked_add(claimed_extent_len).ok_or_else(|| PilotBindingError::new(E_IMAGE_EXTRA_EXEC_BYTES, "slot extent overflow"))?;
        if rel_end > seg.p_filesz {
            return Err(mismatch("RX slot extends into non-file-backed PT_LOAD tail"));
        }
        let file_start = seg.p_offset.checked_add(seg_rel).and_then(|v| usize::try_from(v).ok()).ok_or_else(|| mismatch("ELF file offset overflow"))?;
        let file_len = usize::try_from(claimed_extent_len).map_err(|_| mismatch("extent exceeds usize"))?;
        let file_end = file_start.checked_add(file_len).ok_or_else(|| mismatch("ELF file end overflow"))?;
        let rx_slice = elf_bytes.get(file_start..file_end).ok_or_else(|| mismatch("ELF file slice out of bounds"))?;
        Self::check(rx_slice, claimed_extent_len, fragments, epilogue_offset)
    }
}

fn check_static_pvh_no_reloc_sections(elf_bytes: &[u8], e_shoff: u64, e_shentsize: u16, e_shnum: u16) -> Result<(), PilotBindingError> {
    if e_shnum == 0 {
        return if e_shoff != 0 {
            Err(PilotBindingError::new(E_ELF_DYNAMIC_FORBIDDEN, "StaticPvhExec rejects extended section header table (e_shnum == 0 with non-zero e_shoff)"))
        } else { Ok(()) };
    }
    if e_shoff == 0 || e_shentsize != ELF64_SHENTSIZE {
        return Err(PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, format!("invalid ELF64 section header geometry: e_shoff={e_shoff}, e_shentsize={e_shentsize}, e_shnum={e_shnum}")));
    }
    for idx in 0..usize::from(e_shnum) {
        let sh_off = usize::try_from(e_shoff).ok()
            .and_then(|b| b.checked_add(idx.checked_mul(usize::from(ELF64_SHENTSIZE))?))
            .ok_or_else(|| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "ELF64 section header offset overflow"))?;
        let sh_end = sh_off.checked_add(usize::from(ELF64_SHENTSIZE))
            .ok_or_else(|| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "ELF64 section header end overflow"))?;
        if sh_end > elf_bytes.len() {
            return Err(PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "truncated ELF64 section header table"));
        }
        let sh_type = read_u32_le(elf_bytes, sh_off + 4)
            .ok_or_else(|| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "truncated ELF64 section header sh_type"))?;
        if matches!(sh_type, SHT_REL | SHT_RELA | SHT_RELR | SHT_DYNAMIC) {
            return Err(PilotBindingError::new(E_ELF_DYNAMIC_FORBIDDEN, format!("StaticPvhExec forbids dynamic/relocation section sh_type={sh_type}")));
        }
    }
    Ok(())
}

struct DecodedX86Insn { len: usize, branch_target: Option<u64> }

fn decode_modrm(bytes: &[u8], pos: usize) -> Result<(u8, usize), &'static str> {
    let modrm = *bytes.get(pos).ok_or("truncated ModRM byte")?;
    let (mod_bits, rm) = (modrm >> 6, modrm & 0x07);
    let mut extra = 0usize;
    if mod_bits != 3 {
        let eff = if rm == 4 {
            let sib = *bytes.get(pos + 1).ok_or("truncated SIB byte")?;
            extra += 1;
            sib & 0x07
        } else { rm };
        extra += if (mod_bits == 0 && eff == 5) || mod_bits == 2 { 4 } else if mod_bits == 1 { 1 } else { 0 };
    }
    let total = pos.checked_add(1).and_then(|v| v.checked_add(extra)).ok_or("ModRM length overflow")?;
    if total > bytes.len() { return Err("truncated ModRM displacement"); }
    Ok((modrm, 1 + extra))
}

fn decode_rel_branch(
    bytes: &[u8], pos: usize, pc: u64, disp_bytes: usize, rex: Option<u8>, label: &str,
) -> Result<DecodedX86Insn, PilotBindingError> {
    let undec = |msg: &str| PilotBindingError::new(E_IMAGE_UNDECODABLE_INSTRUCTION, format!("undecodable x86-64 instruction at offset {pc}: {msg}"));
    if rex.is_some() { return Err(undec(&format!("{label} with REX prefix rejected"))); }
    let disp = if disp_bytes == 1 {
        i64::from(*bytes.get(pos).ok_or_else(|| undec("truncated rel8"))? as i8)
    } else {
        i64::from(read_u32_le(bytes, pos).ok_or_else(|| undec("truncated rel32"))? as i32)
    };
    let len = pos + disp_bytes;
    let insn_end = pc.checked_add(len as u64).ok_or_else(|| undec("pc overflow"))?;
    let target = if disp >= 0 { insn_end.checked_add(disp as u64) } else { insn_end.checked_sub(disp.unsigned_abs()) }
        .ok_or_else(|| PilotBindingError::new(E_IMAGE_INVALID_JUMP_TARGET, format!("decoded x86-64 branch target from {insn_end} + ({disp}) underflows/overflows")))?;
    Ok(DecodedX86Insn { len, branch_target: Some(target) })
}

fn decode_x86_64_one(bytes: &[u8], pc: u64) -> Result<DecodedX86Insn, PilotBindingError> {
    let undec = |msg: &str| PilotBindingError::new(E_IMAGE_UNDECODABLE_INSTRUCTION, format!("undecodable x86-64 instruction at offset {pc}: {msg}"));
    let ok_len = |len: usize| -> Result<DecodedX86Insn, PilotBindingError> {
        if len > bytes.len() { Err(undec("truncated immediate")) } else { Ok(DecodedX86Insn { len, branch_target: None }) }
    };
    if bytes.is_empty() { return Err(undec("empty instruction slice")); }
    let mut pos = 0usize;
    let has_66 = if bytes[pos] == 0x66 { pos += 1; true } else { false };
    let rex = bytes.get(pos).copied().filter(|b| (0x40..=0x4f).contains(b)).inspect(|_| pos += 1);
    let rex_w = rex.is_some_and(|r| (r & 0x08) != 0);
    let op = *bytes.get(pos).ok_or_else(|| undec("truncated after prefix"))?;
    pos += 1;

    if has_66 {
        if rex_w { return Err(undec("0x66 prefix combined with REX.W is not admitted")); }
        return match op {
            0x90 if rex.is_none() => ok_len(pos),
            0x89 | 0x8b => { let (_, m) = decode_modrm(bytes, pos).map_err(undec)?; ok_len(pos + m) }
            0xb8..=0xbf => ok_len(pos + 2),
            _ => Err(undec("unsupported opcode with 0x66 prefix")),
        };
    }

    match op {
        0x90 | 0xc3 | 0x50..=0x5f | 0x98 | 0x99 => ok_len(pos),
        0xcc => if rex.is_some() { Err(undec("int3 with REX prefix rejected")) } else { ok_len(pos) },
        0xeb | 0x70..=0x7f => decode_rel_branch(bytes, pos, pc, 1, rex, "rel8 branch"),
        0xe8 | 0xe9 => decode_rel_branch(bytes, pos, pc, 4, rex, "rel32 call/jmp"),
        0xb8..=0xbf => ok_len(pos + if rex_w { 8 } else { 4 }),
        0x04 | 0x0c | 0x14 | 0x1c | 0x24 | 0x2c | 0x34 | 0x3c | 0xa8 => ok_len(pos + 1),
        0x05 | 0x0d | 0x15 | 0x1d | 0x25 | 0x2d | 0x35 | 0x3d | 0xa9 => ok_len(pos + 4),
        0x00..=0x03 | 0x08..=0x0b | 0x10..=0x13 | 0x18..=0x1b | 0x20..=0x23 | 0x28..=0x2b
        | 0x30..=0x33 | 0x38..=0x3b | 0x63 | 0x84 | 0x85 | 0x88..=0x8b => {
            let (_, m) = decode_modrm(bytes, pos).map_err(undec)?;
            ok_len(pos + m)
        }
        0x8d => {
            let (modrm, m) = decode_modrm(bytes, pos).map_err(undec)?;
            if (modrm >> 6) == 3 { Err(undec("lea with register operand (mod=3) is invalid")) } else { ok_len(pos + m) }
        }
        0x80 | 0x83 | 0x6b => { let (_, m) = decode_modrm(bytes, pos).map_err(undec)?; ok_len(pos + m + 1) }
        0x81 | 0x69 => { let (_, m) = decode_modrm(bytes, pos).map_err(undec)?; ok_len(pos + m + 4) }
        0xc6 | 0xc7 => {
            let (modrm, m) = decode_modrm(bytes, pos).map_err(undec)?;
            if ((modrm >> 3) & 0x07) != 0 { return Err(undec("invalid ModRM reg extension for mov r/m, imm")); }
            ok_len(pos + m + if op == 0xc6 { 1 } else { 4 })
        }
        0xc0 | 0xc1 | 0xd0..=0xd3 => {
            let (modrm, m) = decode_modrm(bytes, pos).map_err(undec)?;
            if !matches!((modrm >> 3) & 0x07, 0 | 1 | 4 | 5 | 7) { return Err(undec("invalid shift/rotate ModRM reg extension")); }
            ok_len(pos + m + usize::from(matches!(op, 0xc0 | 0xc1)))
        }
        0xf6 | 0xf7 => {
            let (modrm, m) = decode_modrm(bytes, pos).map_err(undec)?;
            let reg = (modrm >> 3) & 0x07;
            if reg == 1 { return Err(undec("invalid Group 3 /1 encoding")); }
            ok_len(pos + m + if reg == 0 { if op == 0xf6 { 1 } else { 4 } } else { 0 })
        }
        0xff => {
            let (modrm, m) = decode_modrm(bytes, pos).map_err(undec)?;
            if !matches!((modrm >> 3) & 0x07, 0 | 1) { return Err(undec("unsupported or invalid 0xFF ModRM reg extension")); }
            ok_len(pos + m)
        }
        0x0f => {
            let op2 = *bytes.get(pos).ok_or_else(|| undec("truncated 0x0F escape"))?;
            pos += 1;
            match op2 {
                0x80..=0x8f => decode_rel_branch(bytes, pos, pc, 4, rex, "0x0F jcc rel32"),
                0x40..=0x4f | 0x90..=0x9f | 0xaf | 0xb6 | 0xb7 | 0xbe | 0xbf => {
                    let (_, m) = decode_modrm(bytes, pos).map_err(undec)?;
                    ok_len(pos + m)
                }
                0xc8..=0xcf => ok_len(pos),
                0x1f => {
                    let (modrm, m) = decode_modrm(bytes, pos).map_err(undec)?;
                    if ((modrm >> 3) & 0x07) != 0 { Err(undec("invalid 0x0F 0x1F ModRM reg extension")) } else { ok_len(pos + m) }
                }
                _ => Err(undec("unsupported or invalid 0x0F escape opcode")),
            }
        }
        _ => Err(undec("unsupported or invalid x86-64 opcode")),
    }
}

fn decode_x86_64_fragment_and_targets(frag_idx: usize, frag_offset: u64, bytes: &[u8]) -> Result<Vec<u64>, PilotBindingError> {
    let (mut rel, mut targets) = (0usize, Vec::new());
    while rel < bytes.len() {
        let pc = frag_offset.checked_add(rel as u64)
            .ok_or_else(|| PilotBindingError::new(E_IMAGE_UNDECODABLE_INSTRUCTION, format!("fragment[{frag_idx}] pc overflow at rel {rel}")))?;
        let insn = decode_x86_64_one(&bytes[rel..], pc)?;
        if insn.len == 0 || rel + insn.len > bytes.len() {
            return Err(PilotBindingError::new(E_IMAGE_UNDECODABLE_INSTRUCTION, format!("fragment[{frag_idx}] instruction at offset {pc} crosses fragment boundary")));
        }
        if let Some(t) = insn.branch_target { targets.push(t); }
        rel += insn.len;
    }
    Ok(targets)
}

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

impl_getters!(ConsumerPilotStatement {
    ref fn_name: str, ref lowering: str, copy ssa_blake3: [u8; 32],
    copy spec_id: Option<[u8; 32]>, copy frame_bytes: u64, ref image_binding: ValidatedImageBinding,
    copy statement_blake3: [u8; 32], copy authority_token: ConsumerAuthorityToken,
});

impl ConsumerPilotStatement {
    pub fn build(
        parser: &dyn NssaSourceParserPort, nssa_source: &str, hints: &LocationHints,
        loader_rx_bytes: &[u8], claimed_extent_len: u64, spec_id: Option<[u8; 32]>,
    ) -> Result<Self, PilotBindingError> {
        let parsed = parser.parse_and_hash_nssa(nssa_source)?;
        let LocationHints { lowering, claimed_fn_name, claimed_ssa_blake3, claimed_text_blake3, claimed_text_bytes, epilogue_offset, frame_bytes, fragments } = hints;
        if *claimed_ssa_blake3 != parsed.ssa_blake3() {
            return Err(PilotBindingError::new(E_PILOT_SOURCE_AUTHORITY_MISMATCH, "compiler location-hint ssa_blake3 disagrees with consumer-parsed .nssa source"));
        }
        if claimed_fn_name != parsed.fn_name() {
            return Err(PilotBindingError::new(E_PILOT_SOURCE_AUTHORITY_MISMATCH, format!("compiler location-hint fn_name `{claimed_fn_name}` disagrees with consumer-parsed `{}`", parsed.fn_name())));
        }
        let image_binding = ValidatedImageBinding::check(loader_rx_bytes, claimed_extent_len, fragments, *epilogue_offset)?;
        if *claimed_text_bytes != image_binding.extent_len() {
            return Err(PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, format!("location-hint claimed_text_bytes ({claimed_text_bytes}) disagrees with validated extent ({})", image_binding.extent_len())));
        }
        if *claimed_text_blake3 != image_binding.artifact_blake3() {
            return Err(PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "location-hint claimed_text_blake3 disagrees with validated loader-view bytes"));
        }
        let mut h = hash_domain(PILOT_STATEMENT_DIGEST_DOMAIN);
        hash_len_str(&mut h, parsed.fn_name());
        hash_len_str(&mut h, lowering);
        h.update(&parsed.ssa_blake3());
        hash_opt_32(&mut h, spec_id.as_ref());
        h.update(&frame_bytes.to_le_bytes());
        h.update(&image_binding.binding_blake3());
        let statement_blake3 = *h.finalize().as_bytes();
        let authority_token = ConsumerAuthorityToken::mint_consumer_owned(statement_blake3)
            .map_err(|e| PilotBindingError::new(E_PILOT_SOURCE_AUTHORITY_MISMATCH, e.message))?;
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

    pub const fn artifact_blake3(&self) -> [u8; 32] { self.image_binding.artifact_blake3() }
}
