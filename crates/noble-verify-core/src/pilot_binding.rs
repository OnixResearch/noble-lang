#![forbid(unsafe_code)]
//! Consumer-Owned `NobleNativeRefine` Pilot Source & Image Binding (`noble-verify-core::pilot_binding`).

use alloc::{collections::BTreeSet, format, string::{String, ToString}, vec::Vec};
use noble_pcc_elf_core::elf64_loader::{
    find_containing_pt_load, parse_elf64_header, read_u32_le, read_u64_le, validate_pt_load_geometry,
    validate_pvh_physical_placement, PtLoadEntry, ELF64_PHENTSIZE, ET_DYN, ET_EXEC, PF_R, PF_W, PF_X,
};
use crate::evidence::ConsumerAuthorityToken;
use crate::recipe::{define_coded_error, ensure, hash_domain, hash_len_str, hash_opt_32, hash_u64, impl_getters, pub_err_codes};

pub const VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN: &str = "noble-validated-image-binding-digest/v1";
pub const PILOT_STATEMENT_DIGEST_DOMAIN: &str = "noble-native-refine-pilot-stmt/v1";
const PT_LOAD: u32 = 1; const PT_DYNAMIC: u32 = 2; const PT_INTERP: u32 = 3;
const ELF64_SHENTSIZE: u16 = 64; const SHT_RELA: u32 = 4; const SHT_DYNAMIC: u32 = 6; const SHT_REL: u32 = 9; const SHT_RELR: u32 = 19;

pub_err_codes!(
    E_PILOT_SOURCE_AUTHORITY_MISMATCH, E_PILOT_SOURCE_PARSE_FAILED, E_IMAGE_FRAGMENT_DISPLACED, E_IMAGE_FRAGMENT_DUPLICATE,
    E_IMAGE_UNDECODABLE_GAP, E_IMAGE_EXTRA_EXEC_BYTES, E_IMAGE_LOADER_BYTES_MISMATCH, E_IMAGE_INVALID_JUMP_TARGET,
    E_IMAGE_UNDECODABLE_INSTRUCTION, E_IMAGE_UNDECLARED_BRANCH_TARGET, E_ELF_NOT_ET_EXEC, E_ELF_DYNAMIC_FORBIDDEN,
    E_ELF_PVH_PHYSICAL_INVALID,
);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ElfBindingMode { StaticPvhExec, DynamicSharedObject }
define_coded_error!(PilotBindingError);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerParsedNssa { fn_name: String, ssa_blake3: [u8; 32], arity: usize, num_slots: usize }
impl_getters!(ConsumerParsedNssa { ref fn_name: str, copy ssa_blake3: [u8; 32], copy arity: usize, copy num_slots: usize });
impl ConsumerParsedNssa {
    pub fn new(fn_name: impl Into<String>, ssa_blake3: [u8; 32], arity: usize, num_slots: usize) -> Result<Self, PilotBindingError> {
        let fn_name = fn_name.into();
        ensure!(!fn_name.is_empty(), PilotBindingError::new(E_PILOT_SOURCE_PARSE_FAILED, "consumer-parsed NSSA function name must be non-empty"));
        Ok(Self { fn_name, ssa_blake3, arity, num_slots })
    }
}

pub trait NssaSourceParserPort { fn parse_and_hash_nssa(&self, source_utf8: &str) -> Result<ConsumerParsedNssa, PilotBindingError>; }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HintFragment { pub offset: u64, pub len: u64, pub bytes: Vec<u8>, pub jump_targets: Vec<u64> }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocationHints {
    pub lowering: String, pub claimed_fn_name: String, pub claimed_ssa_blake3: [u8; 32], pub claimed_text_blake3: [u8; 32],
    pub claimed_text_bytes: u64, pub epilogue_offset: u64, pub frame_bytes: u64, pub fragments: Vec<HintFragment>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedImageBinding {
    artifact_blake3: [u8; 32], extent_len: u64, fragment_count: usize,
    epilogue_offset: u64, fragment_starts: Vec<u64>, binding_blake3: [u8; 32],
}
impl_getters!(ValidatedImageBinding {
    copy artifact_blake3: [u8; 32], copy extent_len: u64, copy fragment_count: usize,
    copy epilogue_offset: u64, ref fragment_starts: [u64], copy binding_blake3: [u8; 32],
});

impl ValidatedImageBinding {
    pub fn check(loader_rx_bytes: &[u8], claimed_extent_len: u64, fragments: &[HintFragment], epilogue_offset: u64) -> Result<Self, PilotBindingError> {
        let loader_len = loader_rx_bytes.len() as u64;
        ensure!(claimed_extent_len != 0, PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "claimed executable extent length must be non-zero"));
        ensure!(loader_len <= claimed_extent_len, PilotBindingError::new(E_IMAGE_EXTRA_EXEC_BYTES, format!("loader slice {loader_len} B > claimed {claimed_extent_len} B")));
        ensure!(loader_len == claimed_extent_len, PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, format!("loader slice {loader_len} B < claimed {claimed_extent_len} B")));
        ensure!(!fragments.is_empty(), PilotBindingError::new(E_IMAGE_UNDECODABLE_GAP, "fragment table is empty"));

        let (mut seen_offsets, mut fragment_starts, mut order_prev_end) = (BTreeSet::new(), Vec::with_capacity(fragments.len()), 0u64);
        for (idx, HintFragment { offset, len, bytes, jump_targets: _ }) in fragments.iter().enumerate() {
            ensure!(*len != 0 && bytes.len() as u64 == *len, PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, format!("fragment[{idx}] inconsistent length")));
            ensure!(!seen_offsets.contains(offset), PilotBindingError::new(E_IMAGE_FRAGMENT_DUPLICATE, format!("duplicate fragment offset {offset}")));
            let end = offset.checked_add(*len).ok_or_else(|| PilotBindingError::new(E_IMAGE_EXTRA_EXEC_BYTES, "fragment offset overflow"))?;
            ensure!(end <= claimed_extent_len, PilotBindingError::new(E_IMAGE_EXTRA_EXEC_BYTES, format!("fragment[{idx}] extends past {claimed_extent_len}")));
            ensure!(idx == 0 || *offset >= order_prev_end, PilotBindingError::new(E_IMAGE_FRAGMENT_DISPLACED, format!("fragment[{idx}] out of order/overlaps {order_prev_end}")));
            seen_offsets.insert(*offset); fragment_starts.push(*offset); order_prev_end = end;
        }

        let mut prev_end = 0u64;
        for (idx, HintFragment { offset, len, bytes, jump_targets: _ }) in fragments.iter().enumerate() {
            let end = offset.checked_add(*len).ok_or_else(|| PilotBindingError::new(E_IMAGE_EXTRA_EXEC_BYTES, "fragment offset overflow"))?;
            let (su, eu) = (usize::try_from(*offset).map_err(|_| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "offset exceeds usize"))?, usize::try_from(end).map_err(|_| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "end exceeds usize"))?);
            let loader_slice = loader_rx_bytes.get(su..eu).ok_or_else(|| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "fragment out of loader slice bounds"))?;
            if *offset > prev_end {
                let pu = usize::try_from(prev_end).unwrap_or(usize::MAX);
                ensure!(loader_slice == bytes.as_slice() || loader_rx_bytes.get(pu..pu.saturating_add(bytes.len())) != Some(bytes.as_slice()), PilotBindingError::new(E_IMAGE_FRAGMENT_DISPLACED, format!("fragment[{idx}] displaced to {offset}")));
                return Err(PilotBindingError::new(E_IMAGE_UNDECODABLE_GAP, format!("omitted gap [{prev_end}..{offset})")));
            }
            ensure!(loader_slice == bytes.as_slice(), PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, format!("loader bytes disagree with fragment[{idx}]")));
            prev_end = end;
        }
        ensure!(prev_end == claimed_extent_len, PilotBindingError::new(E_IMAGE_UNDECODABLE_GAP, format!("omitted trailing bytes [{prev_end}..{claimed_extent_len})")));
        ensure!(seen_offsets.contains(&epilogue_offset), PilotBindingError::new(E_IMAGE_INVALID_JUMP_TARGET, format!("epilogue {epilogue_offset} not a fragment start")));
        for (idx, frag) in fragments.iter().enumerate() {
            for t in &frag.jump_targets { ensure!(seen_offsets.contains(t), PilotBindingError::new(E_IMAGE_INVALID_JUMP_TARGET, format!("fragment[{idx}] jump target {t} invalid"))); }
            for t in decode_x86_64_fragment_and_targets(idx, frag.offset, &frag.bytes)? {
                ensure!(seen_offsets.contains(&t), PilotBindingError::new(E_IMAGE_INVALID_JUMP_TARGET, format!("fragment[{idx}] branch target {t} invalid")));
                ensure!(frag.jump_targets.contains(&t), PilotBindingError::new(E_IMAGE_UNDECLARED_BRANCH_TARGET, format!("fragment[{idx}] branch target {t} undeclared")));
            }
        }
        let artifact_blake3 = *blake3::hash(loader_rx_bytes).as_bytes();
        let mut h = hash_domain(VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN);
        h.update(&artifact_blake3); hash_u64(&mut h, claimed_extent_len); hash_u64(&mut h, epilogue_offset); hash_u64(&mut h, fragment_starts.len() as u64);
        for &off in &fragment_starts { hash_u64(&mut h, off); }
        Ok(Self { artifact_blake3, extent_len: claimed_extent_len, fragment_count: fragments.len(), epilogue_offset, fragment_starts, binding_blake3: *h.finalize().as_bytes() })
    }

    pub fn check_from_elf64(elf_bytes: &[u8], slot_vaddr: u64, claimed_extent_len: u64, fragments: &[HintFragment], epilogue_offset: u64) -> Result<Self, PilotBindingError> {
        Self::check_from_elf64_with_mode(elf_bytes, slot_vaddr, claimed_extent_len, fragments, epilogue_offset, ElfBindingMode::StaticPvhExec)
    }

    pub fn check_from_elf64_with_mode(elf_bytes: &[u8], slot_vaddr: u64, claimed_extent_len: u64, fragments: &[HintFragment], epilogue_offset: u64, mode: ElfBindingMode) -> Result<Self, PilotBindingError> {
        let mismatch = |msg: &str| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, msg);
        let hdr = parse_elf64_header(elf_bytes).map_err(|e| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, format!("ELF64 header invalid: {e:?}")))?;
        let (expected_type, type_err) = match mode { ElfBindingMode::StaticPvhExec => (ET_EXEC, E_ELF_NOT_ET_EXEC), ElfBindingMode::DynamicSharedObject => (ET_DYN, E_IMAGE_LOADER_BYTES_MISMATCH) };
        ensure!(hdr.e_type == expected_type, PilotBindingError::new(type_err, format!("e_type {} != {expected_type}", hdr.e_type)));
        let mut pt_loads = Vec::new();
        for idx in 0..usize::from(hdr.e_phnum) {
            let ph = usize::try_from(hdr.e_phoff).ok().and_then(|b| b.checked_add(idx.checked_mul(usize::from(ELF64_PHENTSIZE))?)).ok_or_else(|| mismatch("phdr offset overflow"))?;
            let p_type = read_u32_le(elf_bytes, ph).ok_or_else(|| mismatch("truncated phdr"))?;
            ensure!(!matches!(mode, ElfBindingMode::StaticPvhExec) || (p_type != PT_DYNAMIC && p_type != PT_INTERP), PilotBindingError::new(E_ELF_DYNAMIC_FORBIDDEN, format!("StaticPvhExec forbids p_type={p_type}")));
            if p_type != PT_LOAD { continue; }
            pt_loads.push(PtLoadEntry {
                p_flags: read_u32_le(elf_bytes, ph + 4).ok_or_else(|| mismatch("truncated PT_LOAD"))?, p_offset: read_u64_le(elf_bytes, ph + 8).ok_or_else(|| mismatch("truncated PT_LOAD"))?,
                p_vaddr: read_u64_le(elf_bytes, ph + 16).ok_or_else(|| mismatch("truncated PT_LOAD"))?, p_paddr: read_u64_le(elf_bytes, ph + 24).ok_or_else(|| mismatch("truncated PT_LOAD"))?,
                p_filesz: read_u64_le(elf_bytes, ph + 32).ok_or_else(|| mismatch("truncated PT_LOAD"))?, p_memsz: read_u64_le(elf_bytes, ph + 40).ok_or_else(|| mismatch("truncated PT_LOAD"))?,
            });
        }
        if matches!(mode, ElfBindingMode::StaticPvhExec) { check_static_pvh_no_reloc_sections(elf_bytes, hdr.e_shoff, hdr.e_shentsize, hdr.e_shnum)?; }
        validate_pt_load_geometry(&pt_loads, elf_bytes.len() as u64).map_err(|e| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, format!("PT_LOAD geometry invalid: {e:?}")))?;
        if matches!(mode, ElfBindingMode::StaticPvhExec) {
            validate_pvh_physical_placement(&pt_loads).map_err(|e| PilotBindingError::new(E_ELF_PVH_PHYSICAL_INVALID, format!("PVH physical placement invalid: {e:?}")))?;
        }
        let seg = pt_loads[find_containing_pt_load(&pt_loads, slot_vaddr, claimed_extent_len, PF_R | PF_X, PF_W).map_err(|e| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, format!("RX containment failed: {e:?}")))?];
        let seg_rel = slot_vaddr.checked_sub(seg.p_vaddr).ok_or_else(|| mismatch("slot_vaddr underflow"))?;
        ensure!(seg_rel.checked_add(claimed_extent_len).ok_or_else(|| PilotBindingError::new(E_IMAGE_EXTRA_EXEC_BYTES, "slot extent overflow"))? <= seg.p_filesz, mismatch("RX slot extends into non-file-backed tail"));
        let file_start = seg.p_offset.checked_add(seg_rel).and_then(|v| usize::try_from(v).ok()).ok_or_else(|| mismatch("file offset overflow"))?;
        let file_end = usize::try_from(claimed_extent_len).ok().and_then(|l| file_start.checked_add(l)).ok_or_else(|| mismatch("file end overflow"))?;
        Self::check(elf_bytes.get(file_start..file_end).ok_or_else(|| mismatch("ELF slice out of bounds"))?, claimed_extent_len, fragments, epilogue_offset)
    }
}

fn check_static_pvh_no_reloc_sections(elf_bytes: &[u8], e_shoff: u64, e_shentsize: u16, e_shnum: u16) -> Result<(), PilotBindingError> {
    if e_shnum == 0 { ensure!(e_shoff == 0, PilotBindingError::new(E_ELF_DYNAMIC_FORBIDDEN, "extended section header table forbidden")); return Ok(()); }
    ensure!(e_shoff != 0 && e_shentsize == ELF64_SHENTSIZE, PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "invalid ELF64 section header geometry"));
    for idx in 0..usize::from(e_shnum) {
        let sh = usize::try_from(e_shoff).ok().and_then(|b| b.checked_add(idx.checked_mul(usize::from(ELF64_SHENTSIZE))?)).ok_or_else(|| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "shdr offset overflow"))?;
        ensure!(sh.checked_add(usize::from(ELF64_SHENTSIZE)).is_some_and(|e| e <= elf_bytes.len()), PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "truncated ELF64 section header table"));
        let sh_type = read_u32_le(elf_bytes, sh + 4).ok_or_else(|| PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "truncated sh_type"))?;
        ensure!(!matches!(sh_type, SHT_REL | SHT_RELA | SHT_RELR | SHT_DYNAMIC), PilotBindingError::new(E_ELF_DYNAMIC_FORBIDDEN, format!("StaticPvhExec forbids sh_type={sh_type}")));
    }
    Ok(())
}

struct DecodedX86Insn { len: usize, branch_target: Option<u64> }

fn decode_modrm(bytes: &[u8], pos: usize) -> Result<(u8, usize), &'static str> {
    let modrm = *bytes.get(pos).ok_or("truncated ModRM byte")?;
    let (mod_bits, rm) = (modrm >> 6, modrm & 0x07);
    let mut extra = 0usize;
    if mod_bits != 3 {
        let eff = if rm == 4 { extra += 1; *bytes.get(pos + 1).ok_or("truncated SIB byte")? & 0x07 } else { rm };
        extra += if (mod_bits == 0 && eff == 5) || mod_bits == 2 { 4 } else if mod_bits == 1 { 1 } else { 0 };
    }
    if pos.checked_add(1).and_then(|v| v.checked_add(extra)).ok_or("ModRM overflow")? > bytes.len() { return Err("truncated ModRM displacement"); }
    Ok((modrm, 1 + extra))
}

fn decode_rel_branch(bytes: &[u8], pos: usize, pc: u64, disp_bytes: usize, rex: Option<u8>, label: &str) -> Result<DecodedX86Insn, PilotBindingError> {
    let undec = |msg: &str| PilotBindingError::new(E_IMAGE_UNDECODABLE_INSTRUCTION, format!("undecodable x86-64 at {pc}: {msg}"));
    ensure!(rex.is_none(), undec(&format!("{label} with REX prefix rejected")));
    let disp = if disp_bytes == 1 { i64::from(*bytes.get(pos).ok_or_else(|| undec("truncated rel8"))? as i8) }
        else { i64::from(read_u32_le(bytes, pos).ok_or_else(|| undec("truncated rel32"))? as i32) };
    let insn_end = pc.checked_add((pos + disp_bytes) as u64).ok_or_else(|| undec("pc overflow"))?;
    let target = (if disp >= 0 { insn_end.checked_add(disp as u64) } else { insn_end.checked_sub(disp.unsigned_abs()) })
        .ok_or_else(|| PilotBindingError::new(E_IMAGE_INVALID_JUMP_TARGET, format!("branch target from {insn_end}+({disp}) overflow")))?;
    Ok(DecodedX86Insn { len: pos + disp_bytes, branch_target: Some(target) })
}

fn decode_x86_64_one(bytes: &[u8], pc: u64) -> Result<DecodedX86Insn, PilotBindingError> {
    let undec = |msg: &str| PilotBindingError::new(E_IMAGE_UNDECODABLE_INSTRUCTION, format!("undecodable x86-64 at {pc}: {msg}"));
    let ok_len = |len: usize| if len > bytes.len() { Err(undec("truncated immediate")) } else { Ok(DecodedX86Insn { len, branch_target: None }) };
    let modrm_len = |p: usize, extra: usize| -> Result<DecodedX86Insn, PilotBindingError> { let (_, m) = decode_modrm(bytes, p).map_err(undec)?; ok_len(p + m + extra) };
    ensure!(!bytes.is_empty(), undec("empty instruction slice"));
    let mut pos = 0usize;
    let has_66 = if bytes[pos] == 0x66 { pos += 1; true } else { false };
    let rex = bytes.get(pos).copied().filter(|b| (0x40..=0x4f).contains(b)).inspect(|_| pos += 1);
    let rex_w = rex.is_some_and(|r| (r & 0x08) != 0);
    let op = *bytes.get(pos).ok_or_else(|| undec("truncated after prefix"))?;
    pos += 1;
    if has_66 {
        ensure!(!rex_w, undec("0x66 + REX.W forbidden"));
        return match op { 0x90 if rex.is_none() => ok_len(pos), 0x89 | 0x8b => modrm_len(pos, 0), 0xb8..=0xbf => ok_len(pos + 2), _ => Err(undec("unsupported 0x66 opcode")) };
    }
    match op {
        0x90 | 0xc3 | 0x50..=0x5f | 0x98 | 0x99 => ok_len(pos),
        0xcc => { ensure!(rex.is_none(), undec("int3 with REX rejected")); ok_len(pos) }
        0xeb | 0x70..=0x7f => decode_rel_branch(bytes, pos, pc, 1, rex, "rel8 branch"),
        0xe8 | 0xe9 => decode_rel_branch(bytes, pos, pc, 4, rex, "rel32 call/jmp"),
        0xb8..=0xbf => ok_len(pos + if rex_w { 8 } else { 4 }),
        0x04 | 0x0c | 0x14 | 0x1c | 0x24 | 0x2c | 0x34 | 0x3c | 0xa8 => ok_len(pos + 1),
        0x05 | 0x0d | 0x15 | 0x1d | 0x25 | 0x2d | 0x35 | 0x3d | 0xa9 => ok_len(pos + 4),
        0x00..=0x03 | 0x08..=0x0b | 0x10..=0x13 | 0x18..=0x1b | 0x20..=0x23 | 0x28..=0x2b | 0x30..=0x33 | 0x38..=0x3b | 0x63 | 0x84 | 0x85 | 0x88..=0x8b => modrm_len(pos, 0),
        0x8d => { let (rm, m) = decode_modrm(bytes, pos).map_err(undec)?; ensure!((rm >> 6) != 3, undec("lea mod=3 invalid")); ok_len(pos + m) }
        0x80 | 0x83 | 0x6b => modrm_len(pos, 1),
        0x81 | 0x69 => modrm_len(pos, 4),
        0xc6 | 0xc7 => { let (rm, m) = decode_modrm(bytes, pos).map_err(undec)?; ensure!(((rm >> 3) & 7) == 0, undec("invalid mov imm ModRM reg")); ok_len(pos + m + if op == 0xc6 { 1 } else { 4 }) }
        0xc0 | 0xc1 | 0xd0..=0xd3 => { let (rm, m) = decode_modrm(bytes, pos).map_err(undec)?; ensure!(matches!((rm >> 3) & 7, 0 | 1 | 4 | 5 | 7), undec("invalid shift ModRM reg")); ok_len(pos + m + usize::from(matches!(op, 0xc0 | 0xc1))) }
        0xf6 | 0xf7 => { let (rm, m) = decode_modrm(bytes, pos).map_err(undec)?; let reg = (rm >> 3) & 7; ensure!(reg != 1, undec("invalid Group 3 /1")); ok_len(pos + m + if reg == 0 { if op == 0xf6 { 1 } else { 4 } } else { 0 }) }
        0xff => { let (rm, m) = decode_modrm(bytes, pos).map_err(undec)?; ensure!(matches!((rm >> 3) & 7, 0 | 1), undec("unsupported 0xFF ModRM reg")); ok_len(pos + m) }
        0x0f => {
            let op2 = *bytes.get(pos).ok_or_else(|| undec("truncated 0x0F escape"))?;
            pos += 1;
            match op2 {
                0x80..=0x8f => decode_rel_branch(bytes, pos, pc, 4, rex, "0x0F jcc rel32"),
                0x40..=0x4f | 0x90..=0x9f | 0xaf | 0xb6 | 0xb7 | 0xbe | 0xbf => modrm_len(pos, 0),
                0xc8..=0xcf => ok_len(pos),
                0x1f => { let (rm, m) = decode_modrm(bytes, pos).map_err(undec)?; ensure!(((rm >> 3) & 7) == 0, undec("invalid 0x0F 0x1F ModRM")); ok_len(pos + m) }
                _ => Err(undec("unsupported 0x0F opcode")),
            }
        }
        _ => Err(undec("unsupported x86-64 opcode")),
    }
}

fn decode_x86_64_fragment_and_targets(frag_idx: usize, frag_offset: u64, bytes: &[u8]) -> Result<Vec<u64>, PilotBindingError> {
    let (mut rel, mut targets) = (0usize, Vec::new());
    while rel < bytes.len() {
        let pc = frag_offset.checked_add(rel as u64).ok_or_else(|| PilotBindingError::new(E_IMAGE_UNDECODABLE_INSTRUCTION, format!("fragment[{frag_idx}] pc overflow")))?;
        let insn = decode_x86_64_one(&bytes[rel..], pc)?;
        ensure!(insn.len != 0 && rel + insn.len <= bytes.len(), PilotBindingError::new(E_IMAGE_UNDECODABLE_INSTRUCTION, format!("fragment[{frag_idx}] crosses boundary")));
        if let Some(t) = insn.branch_target { targets.push(t); }
        rel += insn.len;
    }
    Ok(targets)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerPilotStatement {
    fn_name: String, lowering: String, ssa_blake3: [u8; 32], spec_id: Option<[u8; 32]>,
    frame_bytes: u64, image_binding: ValidatedImageBinding, statement_blake3: [u8; 32], authority_token: ConsumerAuthorityToken,
}
impl_getters!(ConsumerPilotStatement {
    ref fn_name: str, ref lowering: str, copy ssa_blake3: [u8; 32], copy spec_id: Option<[u8; 32]>,
    copy frame_bytes: u64, ref image_binding: ValidatedImageBinding, copy statement_blake3: [u8; 32], copy authority_token: ConsumerAuthorityToken,
});

impl ConsumerPilotStatement {
    pub fn build(parser: &dyn NssaSourceParserPort, nssa_source: &str, hints: &LocationHints, loader_rx_bytes: &[u8], claimed_extent_len: u64, spec_id: Option<[u8; 32]>) -> Result<Self, PilotBindingError> {
        let parsed = parser.parse_and_hash_nssa(nssa_source)?;
        let LocationHints { lowering, claimed_fn_name, claimed_ssa_blake3, claimed_text_blake3, claimed_text_bytes, epilogue_offset, frame_bytes, fragments } = hints;
        ensure!(*claimed_ssa_blake3 == parsed.ssa_blake3(), PilotBindingError::new(E_PILOT_SOURCE_AUTHORITY_MISMATCH, "hint ssa_blake3 disagrees with parsed .nssa"));
        ensure!(claimed_fn_name == parsed.fn_name(), PilotBindingError::new(E_PILOT_SOURCE_AUTHORITY_MISMATCH, format!("hint fn_name `{claimed_fn_name}` disagrees with `{}`", parsed.fn_name())));
        let image_binding = ValidatedImageBinding::check(loader_rx_bytes, claimed_extent_len, fragments, *epilogue_offset)?;
        ensure!(*claimed_text_bytes == image_binding.extent_len(), PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "hint claimed_text_bytes disagrees with validated extent"));
        ensure!(*claimed_text_blake3 == image_binding.artifact_blake3(), PilotBindingError::new(E_IMAGE_LOADER_BYTES_MISMATCH, "hint claimed_text_blake3 disagrees with loader bytes"));
        let mut h = hash_domain(PILOT_STATEMENT_DIGEST_DOMAIN);
        hash_len_str(&mut h, parsed.fn_name()); hash_len_str(&mut h, lowering);
        h.update(&parsed.ssa_blake3()); hash_opt_32(&mut h, spec_id.as_ref());
        hash_u64(&mut h, *frame_bytes); h.update(&image_binding.binding_blake3());
        let statement_blake3 = *h.finalize().as_bytes();
        let authority_token = ConsumerAuthorityToken::mint_consumer_owned(statement_blake3).map_err(|e| PilotBindingError::new(E_PILOT_SOURCE_AUTHORITY_MISMATCH, e.message))?;
        Ok(Self { fn_name: parsed.fn_name().to_string(), lowering: lowering.clone(), ssa_blake3: parsed.ssa_blake3(), spec_id, frame_bytes: *frame_bytes, image_binding, statement_blake3, authority_token })
    }
    pub const fn artifact_blake3(&self) -> [u8; 32] { self.image_binding.artifact_blake3() }
}
