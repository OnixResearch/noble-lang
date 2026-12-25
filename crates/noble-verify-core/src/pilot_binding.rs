#![forbid(unsafe_code)]
use crate::{evidence::ConsumerAuthorityToken, recipe::*};
use alloc::{
    collections::BTreeSet,
    format,
    string::{String, ToString},
    vec::Vec,
};
use noble_pcc_elf_core::elf64_loader::*;
pub const VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN: &str = "noble-validated-image-binding-digest/v1";
pub const PILOT_STATEMENT_DIGEST_DOMAIN: &str = "noble-native-refine-pilot-stmt/v1";
pub_err_codes!(
    E_PILOT_SOURCE_AUTHORITY_MISMATCH,
    E_PILOT_SOURCE_PARSE_FAILED,
    E_IMAGE_FRAGMENT_DISPLACED,
    E_IMAGE_FRAGMENT_DUPLICATE,
    E_IMAGE_UNDECODABLE_GAP,
    E_IMAGE_EXTRA_EXEC_BYTES,
    E_IMAGE_LOADER_BYTES_MISMATCH,
    E_IMAGE_INVALID_JUMP_TARGET,
    E_IMAGE_UNDECODABLE_INSTRUCTION,
    E_IMAGE_UNDECLARED_BRANCH_TARGET,
    E_ELF_NOT_ET_EXEC,
    E_ELF_DYNAMIC_FORBIDDEN,
    E_ELF_PVH_PHYSICAL_INVALID
);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ElfBindingMode {
    StaticPvhExec,
    DynamicSharedObject,
}
define_coded_error!(PilotBindingError);
#[inline]
fn perr(code: &'static str, msg: impl Into<String>) -> PilotBindingError {
    PilotBindingError::new(code, msg)
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerParsedNssa {
    fn_name: String,
    ssa_blake3: [u8; 32],
    arity: usize,
    num_slots: usize,
}
impl_getters!(ConsumerParsedNssa {
    ref fn_name: str,
    copy ssa_blake3: [u8; 32],
    copy arity: usize,
    copy num_slots: usize,
});
impl ConsumerParsedNssa {
    pub fn new(
        fn_name: impl Into<String>,
        ssa_blake3: [u8; 32],
        arity: usize,
        num_slots: usize,
    ) -> Result<Self, PilotBindingError> {
        let fn_name = fn_name.into();
        ensure!(
            !fn_name.is_empty(),
            perr(E_PILOT_SOURCE_PARSE_FAILED, "empty fn_name")
        );
        Ok(Self {
            fn_name,
            ssa_blake3,
            arity,
            num_slots,
        })
    }
}
pub trait NssaSourceParserPort {
    fn parse_and_hash_nssa(
        &self,
        source_utf8: &str,
    ) -> Result<ConsumerParsedNssa, PilotBindingError>;
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HintFragment {
    pub offset: u64,
    pub len: u64,
    pub bytes: Vec<u8>,
    pub jump_targets: Vec<u64>,
}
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
    copy artifact_blake3: [u8; 32],
    copy extent_len: u64,
    copy fragment_count: usize,
    copy epilogue_offset: u64,
    ref fragment_starts: [u64],
    copy binding_blake3: [u8; 32],
});
impl ValidatedImageBinding {
    pub fn check(
        loader_rx_bytes: &[u8],
        claimed_extent_len: u64,
        fragments: &[HintFragment],
        epilogue_offset: u64,
    ) -> Result<Self, PilotBindingError> {
        let loader_len = loader_rx_bytes.len() as u64;
        ensure!(
            claimed_extent_len != 0,
            perr(E_IMAGE_LOADER_BYTES_MISMATCH, "zero extent")
        );
        ensure!(
            loader_len <= claimed_extent_len,
            perr(E_IMAGE_EXTRA_EXEC_BYTES, "loader > claimed")
        );
        ensure!(
            loader_len == claimed_extent_len,
            perr(E_IMAGE_LOADER_BYTES_MISMATCH, "loader < claimed")
        );
        ensure!(
            !fragments.is_empty(),
            perr(E_IMAGE_UNDECODABLE_GAP, "empty fragments")
        );
        let (mut seen, mut starts, mut order_end, mut prev_end) = (
            BTreeSet::new(),
            Vec::with_capacity(fragments.len()),
            0u64,
            0u64,
        );
        for (
            i,
            HintFragment {
                offset,
                len,
                bytes,
                jump_targets: _,
            },
        ) in fragments.iter().enumerate()
        {
            ensure!(
                *len != 0 && bytes.len() as u64 == *len,
                perr(E_IMAGE_LOADER_BYTES_MISMATCH, "fragment len mismatch")
            );
            ensure!(
                seen.insert(*offset),
                perr(E_IMAGE_FRAGMENT_DUPLICATE, "dup fragment offset")
            );
            let end = offset
                .checked_add(*len)
                .ok_or_else(|| perr(E_IMAGE_EXTRA_EXEC_BYTES, "offset overflow"))?;
            ensure!(
                end <= claimed_extent_len,
                perr(E_IMAGE_EXTRA_EXEC_BYTES, "fragment > extent")
            );
            ensure!(
                i == 0 || *offset >= order_end,
                perr(E_IMAGE_FRAGMENT_DISPLACED, "fragment out of order")
            );
            starts.push(*offset);
            order_end = end;
        }
        for (
            i,
            HintFragment {
                offset,
                len,
                bytes,
                jump_targets: _,
            },
        ) in fragments.iter().enumerate()
        {
            let (su, eu) = (
                usize::try_from(*offset)
                    .map_err(|_| perr(E_IMAGE_LOADER_BYTES_MISMATCH, "off OOB"))?,
                usize::try_from(offset + len)
                    .map_err(|_| perr(E_IMAGE_LOADER_BYTES_MISMATCH, "end OOB"))?,
            );
            let slice = loader_rx_bytes
                .get(su..eu)
                .ok_or_else(|| perr(E_IMAGE_LOADER_BYTES_MISMATCH, "fragment OOB"))?;
            if *offset > prev_end {
                let pu = usize::try_from(prev_end).unwrap_or(usize::MAX);
                ensure!(
                    slice == bytes.as_slice()
                        || loader_rx_bytes.get(pu..pu.saturating_add(bytes.len()))
                            != Some(bytes.as_slice()),
                    perr(
                        E_IMAGE_FRAGMENT_DISPLACED,
                        format!("fragment[{i}] displaced")
                    )
                );
                return Err(perr(E_IMAGE_UNDECODABLE_GAP, "gap"));
            }
            ensure!(
                slice == bytes.as_slice(),
                perr(E_IMAGE_LOADER_BYTES_MISMATCH, "fragment bytes disagree")
            );
            prev_end = offset + len;
        }
        ensure!(
            prev_end == claimed_extent_len,
            perr(E_IMAGE_UNDECODABLE_GAP, "trailing gap")
        );
        ensure!(
            seen.contains(&epilogue_offset),
            perr(E_IMAGE_INVALID_JUMP_TARGET, "bad epilogue")
        );
        for (i, f) in fragments.iter().enumerate() {
            for t in &f.jump_targets {
                ensure!(
                    seen.contains(t),
                    perr(E_IMAGE_INVALID_JUMP_TARGET, "bad target")
                );
            }
            for t in decode_x86_64_fragment_and_targets(i, f.offset, &f.bytes)? {
                ensure!(
                    seen.contains(&t),
                    perr(E_IMAGE_INVALID_JUMP_TARGET, "bad branch")
                );
                ensure!(
                    f.jump_targets.contains(&t),
                    perr(E_IMAGE_UNDECLARED_BRANCH_TARGET, "undeclared branch")
                );
            }
        }
        let (artifact_blake3, mut h) = (
            blake3_bytes(loader_rx_bytes),
            hash_domain(VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN),
        );
        h.update(&artifact_blake3);
        for v in [claimed_extent_len, epilogue_offset, starts.len() as u64] {
            hash_u64(&mut h, v);
        }
        for &off in &starts {
            hash_u64(&mut h, off);
        }
        Ok(Self {
            artifact_blake3,
            extent_len: claimed_extent_len,
            fragment_count: fragments.len(),
            epilogue_offset,
            fragment_starts: starts,
            binding_blake3: *h.finalize().as_bytes(),
        })
    }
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
    pub fn check_from_elf64_with_mode(
        elf_bytes: &[u8],
        slot_vaddr: u64,
        claimed_extent_len: u64,
        fragments: &[HintFragment],
        epilogue_offset: u64,
        mode: ElfBindingMode,
    ) -> Result<Self, PilotBindingError> {
        let (mis, is_pvh) = (
            |m: &str| perr(E_IMAGE_LOADER_BYTES_MISMATCH, m),
            matches!(mode, ElfBindingMode::StaticPvhExec),
        );
        let hdr = parse_elf64_header(elf_bytes)
            .map_err(|e| perr(E_IMAGE_LOADER_BYTES_MISMATCH, format!("ELF64: {e:?}")))?;
        if is_pvh {
            validate_static_pvh_phdr_and_shdr(elf_bytes, &hdr).map_err(|e| {
                perr(
                    match e {
                        ElfCoreError::StaticPvhRequiresEtExec => E_ELF_NOT_ET_EXEC,
                        ElfCoreError::ForbiddenDynamicPhdr
                        | ElfCoreError::ForbiddenRelocOrDynamicShdr
                        | ElfCoreError::ExecutableGnuStack => E_ELF_DYNAMIC_FORBIDDEN,
                        ElfCoreError::ShdrTableOutOfBounds
                            if hdr.e_shnum == 0 && hdr.e_shoff != 0 =>
                        {
                            E_ELF_DYNAMIC_FORBIDDEN
                        }
                        _ => E_IMAGE_LOADER_BYTES_MISMATCH,
                    },
                    format!("PVH: {e:?}"),
                )
            })?;
        } else {
            ensure!(hdr.e_type == ET_DYN, mis("expected ET_DYN"));
        }
        let mut pt_loads = Vec::new();
        for i in 0..usize::from(hdr.e_phnum) {
            let ph = usize::try_from(hdr.e_phoff)
                .ok()
                .and_then(|b| b.checked_add(i.checked_mul(usize::from(ELF64_PHENTSIZE))?))
                .ok_or_else(|| mis("phdr overflow"))?;
            if read_u32_le(elf_bytes, ph).ok_or_else(|| mis("trunc phdr"))? != PT_LOAD {
                continue;
            }
            let r64 = |off| read_u64_le(elf_bytes, ph + off).ok_or_else(|| mis("trunc PT_LOAD"));
            pt_loads.push(PtLoadEntry {
                p_flags: read_u32_le(elf_bytes, ph + 4).ok_or_else(|| mis("trunc PT_LOAD"))?,
                p_offset: r64(8)?,
                p_vaddr: r64(16)?,
                p_paddr: r64(24)?,
                p_filesz: r64(32)?,
                p_memsz: r64(40)?,
            });
        }
        validate_pt_load_geometry(&pt_loads, elf_bytes.len() as u64)
            .map_err(|e| perr(E_IMAGE_LOADER_BYTES_MISMATCH, format!("PT_LOAD: {e:?}")))?;
        if is_pvh {
            validate_pvh_physical_placement(&pt_loads)
                .map_err(|e| perr(E_ELF_PVH_PHYSICAL_INVALID, format!("PVH: {e:?}")))?;
        }
        let seg = pt_loads[find_containing_pt_load(
            &pt_loads,
            slot_vaddr,
            claimed_extent_len,
            PF_R | PF_X,
            PF_W,
        )
        .map_err(|e| perr(E_IMAGE_LOADER_BYTES_MISMATCH, format!("RX: {e:?}")))?];
        let seg_rel = slot_vaddr
            .checked_sub(seg.p_vaddr)
            .ok_or_else(|| mis("vaddr underflow"))?;
        ensure!(
            seg_rel
                .checked_add(claimed_extent_len)
                .ok_or_else(|| perr(E_IMAGE_EXTRA_EXEC_BYTES, "extent ovf"))?
                <= seg.p_filesz,
            mis("RX past p_filesz")
        );
        let fs = seg
            .p_offset
            .checked_add(seg_rel)
            .and_then(|v| usize::try_from(v).ok())
            .ok_or_else(|| mis("file off ovf"))?;
        let fe = usize::try_from(claimed_extent_len)
            .ok()
            .and_then(|l| fs.checked_add(l))
            .ok_or_else(|| mis("file end ovf"))?;
        Self::check(
            elf_bytes.get(fs..fe).ok_or_else(|| mis("ELF OOB"))?,
            claimed_extent_len,
            fragments,
            epilogue_offset,
        )
    }
}
fn decode_modrm(bytes: &[u8], pos: usize) -> Result<(u8, usize), &'static str> {
    let modrm = *bytes.get(pos).ok_or("trunc ModRM")?;
    let (mb, rm, mut extra) = (modrm >> 6, modrm & 7, 0usize);
    if mb != 3 {
        let eff = if rm == 4 {
            extra += 1;
            *bytes.get(pos + 1).ok_or("trunc SIB")? & 7
        } else {
            rm
        };
        extra += if (mb == 0 && eff == 5) || mb == 2 {
            4
        } else if mb == 1 {
            1
        } else {
            0
        };
    }
    if pos
        .checked_add(1)
        .and_then(|v| v.checked_add(extra))
        .ok_or("ModRM ovf")?
        > bytes.len()
    {
        return Err("trunc ModRM disp");
    }
    Ok((modrm, 1 + extra))
}
fn decode_rel_branch(
    bytes: &[u8],
    pos: usize,
    pc: u64,
    disp_bytes: usize,
    rex: Option<u8>,
    lbl: &str,
) -> Result<(usize, Option<u64>), PilotBindingError> {
    let undec = |m: &str| perr(E_IMAGE_UNDECODABLE_INSTRUCTION, format!("x86-64@{pc}: {m}"));
    ensure!(rex.is_none(), undec(lbl));
    let disp = if disp_bytes == 1 {
        i64::from(*bytes.get(pos).ok_or_else(|| undec("trunc rel8"))? as i8)
    } else {
        i64::from(read_u32_le(bytes, pos).ok_or_else(|| undec("trunc rel32"))? as i32)
    };
    let end = pc
        .checked_add((pos + disp_bytes) as u64)
        .ok_or_else(|| undec("pc ovf"))?;
    Ok((
        pos + disp_bytes,
        Some(
            (if disp >= 0 {
                end.checked_add(disp as u64)
            } else {
                end.checked_sub(disp.unsigned_abs())
            })
            .ok_or_else(|| perr(E_IMAGE_INVALID_JUMP_TARGET, "branch ovf"))?,
        ),
    ))
}
fn decode_x86_64_one(bytes: &[u8], pc: u64) -> Result<(usize, Option<u64>), PilotBindingError> {
    let undec = |m: &str| perr(E_IMAGE_UNDECODABLE_INSTRUCTION, format!("x86-64@{pc}: {m}"));
    let ok_len = |len: usize| {
        if len > bytes.len() {
            Err(undec("trunc imm"))
        } else {
            Ok((len, None))
        }
    };
    let (modrm_ok, modrm_len) = (
        |p: usize, chk: fn(u8) -> bool, msg: &'static str, extra: fn(u8) -> usize| {
            let (rm, m) = decode_modrm(bytes, p).map_err(undec)?;
            ensure!(chk(rm), undec(msg));
            ok_len(p + m + extra(rm))
        },
        |p: usize, extra: usize| {
            let (_, m) = decode_modrm(bytes, p).map_err(undec)?;
            ok_len(p + m + extra)
        },
    );
    ensure!(!bytes.is_empty(), undec("empty insn"));
    let (mut pos, has_66) = (usize::from(bytes[0] == 0x66), bytes[0] == 0x66);
    let rex = bytes
        .get(pos)
        .copied()
        .filter(|b| (0x40..=0x4f).contains(b))
        .inspect(|_| pos += 1);
    let (rex_w, op) = (
        rex.is_some_and(|r| (r & 8) != 0),
        *bytes.get(pos).ok_or_else(|| undec("trunc op"))?,
    );
    pos += 1;
    if has_66 {
        ensure!(!rex_w, undec("0x66+REX.W"));
        return match op {
            0x90 if rex.is_none() => ok_len(pos),
            0x89 | 0x8b => modrm_len(pos, 0),
            0xb8..=0xbf => ok_len(pos + 2),
            _ => Err(undec("bad 0x66 op")),
        };
    }
    match op {
        0x90 | 0xc3 | 0x50..=0x5f | 0x98 | 0x99 => ok_len(pos),
        0xcc => {
            ensure!(rex.is_none(), undec("int3+REX"));
            ok_len(pos)
        }
        0xeb | 0x70..=0x7f => decode_rel_branch(bytes, pos, pc, 1, rex, "rel8"),
        0xe8 | 0xe9 => decode_rel_branch(bytes, pos, pc, 4, rex, "rel32"),
        0xb8..=0xbf => ok_len(pos + if rex_w { 8 } else { 4 }),
        0x04 | 0x0c | 0x14 | 0x1c | 0x24 | 0x2c | 0x34 | 0x3c | 0xa8 => ok_len(pos + 1),
        0x05 | 0x0d | 0x15 | 0x1d | 0x25 | 0x2d | 0x35 | 0x3d | 0xa9 => ok_len(pos + 4),
        0x00..=0x03
        | 0x08..=0x0b
        | 0x10..=0x13
        | 0x18..=0x1b
        | 0x20..=0x23
        | 0x28..=0x2b
        | 0x30..=0x33
        | 0x38..=0x3b
        | 0x63
        | 0x84
        | 0x85
        | 0x88..=0x8b => modrm_len(pos, 0),
        0x8d => modrm_ok(pos, |rm| (rm >> 6) != 3, "lea mod=3", |_| 0),
        0x80 | 0x83 | 0x6b => modrm_len(pos, 1),
        0x81 | 0x69 => modrm_len(pos, 4),
        0xc6 | 0xc7 => modrm_ok(
            pos,
            |rm| ((rm >> 3) & 7) == 0,
            "mov imm",
            if op == 0xc6 { |_| 1 } else { |_| 4 },
        ),
        0xc0 | 0xc1 | 0xd0..=0xd3 => modrm_ok(
            pos,
            |rm| matches!((rm >> 3) & 7, 0 | 1 | 4 | 5 | 7),
            "shift",
            if op <= 0xc1 { |_| 1 } else { |_| 0 },
        ),
        0xf6 | 0xf7 => modrm_ok(
            pos,
            |rm| ((rm >> 3) & 7) != 1,
            "Grp3",
            if op == 0xf6 {
                |rm| usize::from(((rm >> 3) & 7) == 0)
            } else {
                |rm| if ((rm >> 3) & 7) == 0 { 4 } else { 0 }
            },
        ),
        0xff => modrm_ok(pos, |rm| matches!((rm >> 3) & 7, 0 | 1), "0xFF", |_| 0),
        0x0f => match *bytes.get(pos).ok_or_else(|| undec("trunc 0x0F"))? {
            0x80..=0x8f => decode_rel_branch(bytes, pos + 1, pc, 4, rex, "jcc32"),
            0x40..=0x4f | 0x90..=0x9f | 0xaf | 0xb6 | 0xb7 | 0xbe | 0xbf => modrm_len(pos + 1, 0),
            0xc8..=0xcf => ok_len(pos + 1),
            0x1f => modrm_ok(pos + 1, |rm| ((rm >> 3) & 7) == 0, "0x0F 0x1F", |_| 0),
            _ => Err(undec("bad 0x0F")),
        },
        _ => Err(undec("bad op")),
    }
}
fn decode_x86_64_fragment_and_targets(
    fi: usize,
    foff: u64,
    bytes: &[u8],
) -> Result<Vec<u64>, PilotBindingError> {
    let (mut rel, mut tgts) = (0usize, Vec::new());
    while rel < bytes.len() {
        let pc = foff.checked_add(rel as u64).ok_or_else(|| {
            perr(
                E_IMAGE_UNDECODABLE_INSTRUCTION,
                format!("frag[{fi}] pc ovf"),
            )
        })?;
        let (len, bt) = decode_x86_64_one(&bytes[rel..], pc)?;
        ensure!(
            len != 0 && rel + len <= bytes.len(),
            perr(E_IMAGE_UNDECODABLE_INSTRUCTION, "frag boundary")
        );
        if let Some(t) = bt {
            tgts.push(t);
        }
        rel += len;
    }
    Ok(tgts)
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
    ref fn_name: str,
    ref lowering: str,
    copy ssa_blake3: [u8; 32],
    copy spec_id: Option<[u8; 32]>,
    copy frame_bytes: u64,
    ref image_binding: ValidatedImageBinding,
    copy statement_blake3: [u8; 32],
    copy authority_token: ConsumerAuthorityToken,
});
impl ConsumerPilotStatement {
    pub fn build(
        parser: &dyn NssaSourceParserPort,
        nssa_source: &str,
        hints: &LocationHints,
        loader_rx_bytes: &[u8],
        claimed_extent_len: u64,
        spec_id: Option<[u8; 32]>,
    ) -> Result<Self, PilotBindingError> {
        let (
            parsed,
            LocationHints {
                lowering,
                claimed_fn_name,
                claimed_ssa_blake3,
                claimed_text_blake3,
                claimed_text_bytes,
                epilogue_offset,
                frame_bytes,
                fragments,
            },
        ) = (parser.parse_and_hash_nssa(nssa_source)?, hints);
        ensure!(
            *claimed_ssa_blake3 == parsed.ssa_blake3() && claimed_fn_name == parsed.fn_name(),
            perr(E_PILOT_SOURCE_AUTHORITY_MISMATCH, "hint source mismatch")
        );
        let image_binding = ValidatedImageBinding::check(
            loader_rx_bytes,
            claimed_extent_len,
            fragments,
            *epilogue_offset,
        )?;
        ensure!(
            *claimed_text_bytes == image_binding.extent_len()
                && *claimed_text_blake3 == image_binding.artifact_blake3(),
            perr(E_IMAGE_LOADER_BYTES_MISMATCH, "hint text mismatch")
        );
        let mut h = hash_domain(PILOT_STATEMENT_DIGEST_DOMAIN);
        hash_len_str(&mut h, parsed.fn_name());
        hash_len_str(&mut h, lowering);
        h.update(&parsed.ssa_blake3());
        hash_opt_32(&mut h, spec_id.as_ref());
        hash_u64(&mut h, *frame_bytes);
        h.update(&image_binding.binding_blake3());
        let statement_blake3 = *h.finalize().as_bytes();
        let authority_token = ConsumerAuthorityToken::mint_consumer_owned(statement_blake3)
            .map_err(|e| perr(E_PILOT_SOURCE_AUTHORITY_MISMATCH, e.message))?;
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
    pub const fn artifact_blake3(&self) -> [u8; 32] {
        self.image_binding.artifact_blake3()
    }
}
