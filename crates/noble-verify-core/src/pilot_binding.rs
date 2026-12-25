#![forbid(unsafe_code)]
use crate::{evidence::ConsumerAuthorityToken, recipe::*};
use alloc::{
    collections::BTreeSet,
    format,
    string::{String, ToString},
    vec::Vec,
};
use noble_pcc_elf_core::elf64_loader::*;
pub_strs!(
    VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN = "noble-validated-image-binding-digest/v1",
    PILOT_STATEMENT_DIGEST_DOMAIN = "noble-native-refine-pilot-stmt/v1",
);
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
const EM: &str = E_IMAGE_LOADER_BYTES_MISMATCH;
const EU: &str = E_IMAGE_UNDECODABLE_INSTRUCTION;
const EJ: &str = E_IMAGE_INVALID_JUMP_TARGET;
const EX: &str = E_IMAGE_EXTRA_EXEC_BYTES;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ElfBindingMode {
    StaticPvhExec,
    DynamicSharedObject,
}
define_coded_error!(PilotBindingError, fn perr);
use PilotBindingError as PE;
macro_rules! pchk {
    ($cond:expr, $c:expr, $m:expr) => {
        ensure!($cond, perr($c, $m))
    };
}
sealed_record! {
    pub struct ConsumerParsedNssa {
        ref fn_name: String => str,
        copy ssa_blake3: [u8; 32],
        copy arity: usize,
        copy num_slots: usize,
    }
}
impl ConsumerParsedNssa {
    pub fn new(
        fn_name: impl Into<String>,
        ssa_blake3: [u8; 32],
        arity: usize,
        num_slots: usize,
    ) -> Result<Self, PE> {
        let fn_name = fn_name.into();
        pchk!(!fn_name.is_empty(), E_PILOT_SOURCE_PARSE_FAILED, "empty");
        Ok(Self {
            fn_name,
            ssa_blake3,
            arity,
            num_slots,
        })
    }
}
pub trait NssaSourceParserPort {
    fn parse_and_hash_nssa(&self, source_utf8: &str) -> Result<ConsumerParsedNssa, PE>;
}
pub_structs! {
    pub struct HintFragment {
        offset: u64,
        len: u64,
        bytes: Vec<u8>,
        jump_targets: Vec<u64>,
    }
    pub struct LocationHints {
        lowering: String,
        claimed_fn_name: String,
        claimed_ssa_blake3: [u8; 32],
        claimed_text_blake3: [u8; 32],
        claimed_text_bytes: u64,
        epilogue_offset: u64,
        frame_bytes: u64,
        fragments: Vec<HintFragment>,
    }
}
sealed_record! {
    pub struct ValidatedImageBinding {
        copy artifact_blake3: [u8; 32],
        copy extent_len: u64,
        copy fragment_count: usize,
        copy epilogue_offset: u64,
        ref fragment_starts: Vec<u64> => [u64],
        copy binding_blake3: [u8; 32],
    }
}
fn pvh_err_code(e: ElfCoreError, empty_sh_with_off: bool) -> &'static str {
    use ElfCoreError as E;
    match e {
        E::StaticPvhRequiresEtExec => E_ELF_NOT_ET_EXEC,
        E::ForbiddenDynamicPhdr | E::ForbiddenRelocOrDynamicShdr | E::ExecutableGnuStack => {
            E_ELF_DYNAMIC_FORBIDDEN
        }
        E::ShdrTableOutOfBounds if empty_sh_with_off => E_ELF_DYNAMIC_FORBIDDEN,
        _ => EM,
    }
}
impl ValidatedImageBinding {
    pub fn check(
        rx: &[u8],
        extent_len: u64,
        fragments: &[HintFragment],
        epilogue_offset: u64,
    ) -> Result<Self, PE> {
        let len = rx.len() as u64;
        pchk!(extent_len != 0, EM, "zero extent");
        pchk!(len <= extent_len, EX, "loader > claimed");
        pchk!(len == extent_len, EM, "loader < claimed");
        pchk!(!fragments.is_empty(), E_IMAGE_UNDECODABLE_GAP, "empty");
        let (mut seen, mut starts, mut oend, mut pend) = (
            BTreeSet::new(),
            Vec::with_capacity(fragments.len()),
            0u64,
            0u64,
        );
        for (i, f) in fragments.iter().enumerate() {
            pchk!(f.len != 0 && f.bytes.len() as u64 == f.len, EM, "frag len");
            pchk!(seen.insert(f.offset), E_IMAGE_FRAGMENT_DUPLICATE, "dup off");
            let end = f
                .offset
                .checked_add(f.len)
                .ok_or_else(|| perr(EX, "off ovf"))?;
            pchk!(end <= extent_len, EX, "frag > extent");
            pchk!(
                i == 0 || f.offset >= oend,
                E_IMAGE_FRAGMENT_DISPLACED,
                "order"
            );
            starts.push(f.offset);
            oend = end;
        }
        for (i, f) in fragments.iter().enumerate() {
            let (su, eu) = (
                usize::try_from(f.offset).map_err(|_| perr(EM, "off OOB"))?,
                usize::try_from(f.offset + f.len).map_err(|_| perr(EM, "end OOB"))?,
            );
            let sl = rx.get(su..eu).ok_or_else(|| perr(EM, "frag OOB"))?;
            if f.offset > pend {
                let pu = usize::try_from(pend).unwrap_or(usize::MAX);
                pchk!(
                    sl == f.bytes.as_slice()
                        || rx.get(pu..pu.saturating_add(f.bytes.len())) != Some(f.bytes.as_slice()),
                    E_IMAGE_FRAGMENT_DISPLACED,
                    format!("frag[{i}] displaced")
                );
                return Err(perr(E_IMAGE_UNDECODABLE_GAP, "gap"));
            }
            pchk!(sl == f.bytes.as_slice(), EM, "bytes");
            pend = f.offset + f.len;
        }
        pchk!(pend == extent_len, E_IMAGE_UNDECODABLE_GAP, "trailing");
        pchk!(seen.contains(&epilogue_offset), EJ, "epilogue");
        for (i, f) in fragments.iter().enumerate() {
            for t in &f.jump_targets {
                pchk!(seen.contains(t), EJ, "target");
            }
            for t in decode_frag_targets(i, f.offset, &f.bytes)? {
                pchk!(seen.contains(&t), EJ, "branch");
                pchk!(
                    f.jump_targets.contains(&t),
                    E_IMAGE_UNDECLARED_BRANCH_TARGET,
                    "undeclared"
                );
            }
        }
        let artifact_blake3 = blake3_bytes(rx);
        let binding_blake3 = H::dom(VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN)
            .u(&artifact_blake3)
            .u64s(&[extent_len, epilogue_offset, starts.len() as u64])
            .u64s(&starts)
            .fin();
        Ok(Self {
            artifact_blake3,
            extent_len,
            fragment_count: fragments.len(),
            epilogue_offset,
            fragment_starts: starts,
            binding_blake3,
        })
    }
    pub fn check_from_elf64(
        elf: &[u8],
        vaddr: u64,
        len: u64,
        frags: &[HintFragment],
        epilogue: u64,
    ) -> Result<Self, PE> {
        Self::check_from_elf64_with_mode(
            elf,
            vaddr,
            len,
            frags,
            epilogue,
            ElfBindingMode::StaticPvhExec,
        )
    }
    pub fn check_from_elf64_with_mode(
        elf: &[u8],
        vaddr: u64,
        len: u64,
        frags: &[HintFragment],
        epilogue: u64,
        mode: ElfBindingMode,
    ) -> Result<Self, PE> {
        let mis = |m: &str| perr(EM, m);
        let fmis = |p: &str, e: ElfCoreError| perr(EM, format!("{p}: {e:?}"));
        let pvh = matches!(mode, ElfBindingMode::StaticPvhExec);
        let hdr = parse_elf64_header(elf).map_err(|e| fmis("ELF64", e))?;
        if pvh {
            validate_static_pvh_phdr_and_shdr(elf, &hdr).map_err(|e| {
                perr(
                    pvh_err_code(e, hdr.e_shnum == 0 && hdr.e_shoff != 0),
                    format!("PVH: {e:?}"),
                )
            })?;
        } else {
            ensure!(hdr.e_type == ET_DYN, mis("ET_DYN"));
        }
        let mut pts = Vec::new();
        for i in 0..usize::from(hdr.e_phnum) {
            let ph = usize::try_from(hdr.e_phoff)
                .ok()
                .and_then(|b| b.checked_add(i.checked_mul(usize::from(ELF64_PHENTSIZE))?))
                .ok_or_else(|| mis("phdr"))?;
            if read_u32_le(elf, ph).ok_or_else(|| mis("phdr"))? != PT_LOAD {
                continue;
            }
            let r64 = |o| read_u64_le(elf, ph + o).ok_or_else(|| mis("PT_LOAD"));
            pts.push(PtLoadEntry {
                p_flags: read_u32_le(elf, ph + 4).ok_or_else(|| mis("PT_LOAD"))?,
                p_offset: r64(8)?,
                p_vaddr: r64(16)?,
                p_paddr: r64(24)?,
                p_filesz: r64(32)?,
                p_memsz: r64(40)?,
            });
        }
        validate_pt_load_geometry(&pts, elf.len() as u64).map_err(|e| fmis("PT_LOAD", e))?;
        if pvh {
            validate_pvh_physical_placement(&pts)
                .map_err(|e| perr(E_ELF_PVH_PHYSICAL_INVALID, format!("PVH: {e:?}")))?;
        }
        let seg = pts[find_containing_pt_load(&pts, vaddr, len, PF_R | PF_X, PF_W)
            .map_err(|e| fmis("RX", e))?];
        let rel = vaddr.checked_sub(seg.p_vaddr).ok_or_else(|| mis("vaddr"))?;
        ensure!(
            rel.checked_add(len).ok_or_else(|| perr(EX, "ext"))? <= seg.p_filesz,
            mis("RX>filesz")
        );
        let fs = seg
            .p_offset
            .checked_add(rel)
            .and_then(|v| usize::try_from(v).ok())
            .ok_or_else(|| mis("foff"))?;
        let fe = usize::try_from(len)
            .ok()
            .and_then(|l| fs.checked_add(l))
            .ok_or_else(|| mis("fend"))?;
        Self::check(
            elf.get(fs..fe).ok_or_else(|| mis("OOB"))?,
            len,
            frags,
            epilogue,
        )
    }
}
fn decode_modrm(bytes: &[u8], pos: usize) -> Result<(u8, usize), &'static str> {
    let r = *bytes.get(pos).ok_or("ModRM")?;
    let (mb, rm, mut ex) = (r >> 6, r & 7, 0usize);
    if mb != 3 {
        let eff = if rm == 4 {
            ex += 1;
            *bytes.get(pos + 1).ok_or("SIB")? & 7
        } else {
            rm
        };
        ex += match (mb, eff) {
            (0, 5) | (2, _) => 4,
            (1, _) => 1,
            _ => 0,
        };
    }
    if pos
        .checked_add(1)
        .and_then(|v| v.checked_add(ex))
        .ok_or("ovf")?
        > bytes.len()
    {
        return Err("disp");
    }
    Ok((r, 1 + ex))
}
fn decode_branch(
    bytes: &[u8],
    pos: usize,
    pc: u64,
    db: usize,
    rex: Option<u8>,
    lbl: &str,
) -> Result<(usize, Option<u64>), PE> {
    let undec = |m: &str| perr(EU, format!("x86-64@{pc}: {m}"));
    ensure!(rex.is_none(), undec(lbl));
    let disp = if db == 1 {
        i64::from(*bytes.get(pos).ok_or_else(|| undec("rel8"))? as i8)
    } else {
        i64::from(read_u32_le(bytes, pos).ok_or_else(|| undec("rel32"))? as i32)
    };
    let end = pc
        .checked_add((pos + db) as u64)
        .ok_or_else(|| undec("pc"))?;
    let tgt = end
        .checked_add_signed(disp)
        .ok_or_else(|| perr(EJ, "branch"))?;
    Ok((pos + db, Some(tgt)))
}
fn decode_one(bytes: &[u8], pc: u64) -> Result<(usize, Option<u64>), PE> {
    let undec = |m: &str| perr(EU, format!("x86-64@{pc}: {m}"));
    let ok = |n: usize| {
        (n <= bytes.len())
            .then_some((n, None))
            .ok_or_else(|| undec("imm"))
    };
    let mok = |p, chk: fn(u8) -> bool, msg: &'static str, ex: fn(u8) -> usize| {
        let (rm, m) = decode_modrm(bytes, p).map_err(undec)?;
        ensure!(chk(rm), undec(msg));
        ok(p + m + ex(rm))
    };
    let mlen = |p, ex| {
        let (_, m) = decode_modrm(bytes, p).map_err(undec)?;
        ok(p + m + ex)
    };
    ensure!(!bytes.is_empty(), undec("empty"));
    let has_66 = bytes[0] == 0x66;
    let mut p = usize::from(has_66);
    let rex = bytes
        .get(p)
        .copied()
        .filter(|b| (0x40..=0x4f).contains(b))
        .inspect(|_| p += 1);
    let (rw, op) = (
        rex.is_some_and(|r| (r & 8) != 0),
        *bytes.get(p).ok_or_else(|| undec("op"))?,
    );
    p += 1;
    if has_66 {
        ensure!(!rw, undec("66+REX.W"));
        return match op {
            0x90 if rex.is_none() => ok(p),
            0x89 | 0x8b => mlen(p, 0),
            0xb8..=0xbf => ok(p + 2),
            _ => Err(undec("66 op")),
        };
    }
    match op {
        0x90 | 0xc3 | 0x50..=0x5f | 0x98 | 0x99 => ok(p),
        0xcc => {
            ensure!(rex.is_none(), undec("int3+REX"));
            ok(p)
        }
        0xeb | 0x70..=0x7f => decode_branch(bytes, p, pc, 1, rex, "rel8"),
        0xe8 | 0xe9 => decode_branch(bytes, p, pc, 4, rex, "rel32"),
        0xb8..=0xbf => ok(p + if rw { 8 } else { 4 }),
        0x04 | 0x0c | 0x14 | 0x1c | 0x24 | 0x2c | 0x34 | 0x3c | 0xa8 => ok(p + 1),
        0x05 | 0x0d | 0x15 | 0x1d | 0x25 | 0x2d | 0x35 | 0x3d | 0xa9 => ok(p + 4),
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
        | 0x88..=0x8b => mlen(p, 0),
        0x8d => mok(p, |r| (r >> 6) != 3, "lea", |_| 0),
        0x80 | 0x83 | 0x6b => mlen(p, 1),
        0x81 | 0x69 => mlen(p, 4),
        0xc6 | 0xc7 => mok(
            p,
            |r| ((r >> 3) & 7) == 0,
            "mov",
            if op == 0xc6 { |_| 1 } else { |_| 4 },
        ),
        0xc0 | 0xc1 | 0xd0..=0xd3 => mok(
            p,
            |r| matches!((r >> 3) & 7, 0 | 1 | 4 | 5 | 7),
            "shift",
            if op <= 0xc1 { |_| 1 } else { |_| 0 },
        ),
        0xf6 | 0xf7 => mok(
            p,
            |r| ((r >> 3) & 7) != 1,
            "Grp3",
            if op == 0xf6 {
                |r| usize::from(((r >> 3) & 7) == 0)
            } else {
                |r| if ((r >> 3) & 7) == 0 { 4 } else { 0 }
            },
        ),
        0xff => mok(p, |r| matches!((r >> 3) & 7, 0 | 1), "FF", |_| 0),
        0x0f => match *bytes.get(p).ok_or_else(|| undec("0F"))? {
            0x80..=0x8f => decode_branch(bytes, p + 1, pc, 4, rex, "jcc32"),
            0x40..=0x4f | 0x90..=0x9f | 0xaf | 0xb6 | 0xb7 | 0xbe | 0xbf => mlen(p + 1, 0),
            0xc8..=0xcf => ok(p + 1),
            0x1f => mok(p + 1, |r| ((r >> 3) & 7) == 0, "0F1F", |_| 0),
            _ => Err(undec("0F")),
        },
        _ => Err(undec("op")),
    }
}
fn decode_frag_targets(fi: usize, foff: u64, bytes: &[u8]) -> Result<Vec<u64>, PE> {
    let (mut rel, mut tgts) = (0usize, Vec::new());
    while rel < bytes.len() {
        let pc = foff
            .checked_add(rel as u64)
            .ok_or_else(|| perr(EU, format!("f[{fi}] pc")))?;
        let (len, bt) = decode_one(&bytes[rel..], pc)?;
        pchk!(len != 0 && rel + len <= bytes.len(), EU, "frag");
        if let Some(t) = bt {
            tgts.push(t);
        }
        rel += len;
    }
    Ok(tgts)
}
sealed_record! {
    pub struct ConsumerPilotStatement {
        ref fn_name: String => str,
        ref lowering: String => str,
        copy ssa_blake3: [u8; 32],
        copy spec_id: Option<[u8; 32]>,
        copy frame_bytes: u64,
        ref image_binding: ValidatedImageBinding,
        copy statement_blake3: [u8; 32],
        copy authority_token: ConsumerAuthorityToken,
    }
}
impl ConsumerPilotStatement {
    pub fn build(
        parser: &dyn NssaSourceParserPort,
        src: &str,
        hints: &LocationHints,
        rx: &[u8],
        extent_len: u64,
        spec_id: Option<[u8; 32]>,
    ) -> Result<Self, PE> {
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
        ) = (parser.parse_and_hash_nssa(src)?, hints);
        pchk!(
            *claimed_ssa_blake3 == parsed.ssa_blake3() && claimed_fn_name == parsed.fn_name(),
            E_PILOT_SOURCE_AUTHORITY_MISMATCH,
            "source"
        );
        let image_binding =
            ValidatedImageBinding::check(rx, extent_len, fragments, *epilogue_offset)?;
        pchk!(
            *claimed_text_bytes == image_binding.extent_len()
                && *claimed_text_blake3 == image_binding.artifact_blake3(),
            EM,
            "text"
        );
        let statement_blake3 = H::dom(PILOT_STATEMENT_DIGEST_DOMAIN)
            .ls(parsed.fn_name())
            .ls(lowering)
            .u(&parsed.ssa_blake3())
            .opt32(spec_id.as_ref())
            .u64(*frame_bytes)
            .u(&image_binding.binding_blake3())
            .fin();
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
