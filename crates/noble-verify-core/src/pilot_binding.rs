#![forbid(unsafe_code)]
use crate::{evidence::ConsumerAuthorityToken, option_b_dag::t::*, recipe::*};
use noble_pcc_elf_core::elf64_loader::*;
pub_strs!(
    VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN = "noble-validated-image-binding-digest/v1",
    PILOT_STATEMENT_DIGEST_DOMAIN = "noble-native-refine-pilot-stmt/v1",
);
pub_codes!(
    E_PILOT_SOURCE_AUTHORITY_MISMATCH => SA,
    E_PILOT_SOURCE_PARSE_FAILED => SP,
    E_IMAGE_FRAGMENT_DISPLACED => FD,
    E_IMAGE_FRAGMENT_DUPLICATE => FP,
    E_IMAGE_UNDECODABLE_GAP => UG,
    E_IMAGE_EXTRA_EXEC_BYTES => EX,
    E_IMAGE_LOADER_BYTES_MISMATCH => EM,
    E_IMAGE_INVALID_JUMP_TARGET => EJ,
    E_IMAGE_UNDECODABLE_INSTRUCTION => EU,
    E_IMAGE_UNDECLARED_BRANCH_TARGET => UB,
    E_ELF_NOT_ET_EXEC => NE,
    E_ELF_DYNAMIC_FORBIDDEN => DF,
    E_ELF_PVH_PHYSICAL_INVALID => PP,
);
der_c! {
    pub enum ElfBindingMode { StaticPvhExec, DynamicSharedObject }
}
define_coded_error!(PilotBindingError);
use {
    ConsumerParsedNssa as Cpn, ConsumerPilotStatement as Cps, ElfBindingMode as Ebm,
    HintFragment as Hf, LocationHints as Lh, PilotBindingError as E, ValidatedImageBinding as Vib,
};
type R<T> = Result<T, E>;
sealed_record! {
    pub struct ConsumerParsedNssa(
        0 ref fn_name: String => str,
        1 copy ssa_blake3: B3,
        2 copy arity: U,
        3 copy num_slots: U,
    )
}
impl Cpn {
    pub fn new(n: impl Into<String>, sb: B3, a: U, s: U) -> R<Self> {
        let n = n.into();
        ck!(!n.is_empty(), SP);
        Ok(Self(n, sb, a, s))
    }
}
pub trait NssaSourceParserPort {
    fn parse_and_hash_nssa(&self, source_utf8: &str) -> R<Cpn>;
}
pub_structs! {
    pub struct HintFragment {
        offset: u64,
        len: u64,
        bytes: V<u8>,
        jump_targets: V<u64>,
    }
    pub struct LocationHints {
        lowering: String,
        claimed_fn_name: String,
        claimed_ssa_blake3: B3,
        claimed_text_blake3: B3,
        claimed_text_bytes: u64,
        epilogue_offset: u64,
        frame_bytes: u64,
        fragments: V<Hf>,
    }
}
sealed_record! {
    pub struct ValidatedImageBinding(
        0 copy artifact_blake3: B3,
        1 copy extent_len: u64,
        2 copy fragment_count: U,
        3 copy epilogue_offset: u64,
        4 ref fragment_starts: V<u64> => [u64],
        5 copy binding_blake3: B3,
    )
}
fn uem(v: u64) -> R<U> {
    U::try_from(v).ek(EM)
}
impl Vib {
    pub fn check(rx: &[u8], ext: u64, frags: &[Hf], epi: u64) -> R<Self> {
        let len = rx.len() as u64;
        ck!(ext != 0, EM);
        ck!(len <= ext, EX);
        ck!(len == ext, EM);
        ck!(!frags.is_empty(), UG);
        let (mut seen, mut starts, mut oend, mut pend) =
            (S::new(), V::with_capacity(frags.len()), 0, 0);
        for (i, f) in frags.iter().enumerate() {
            ck!(f.len != 0 && f.bytes.len() as u64 == f.len, EM);
            ck!(seen.insert(f.offset), FP);
            let end = f.offset.checked_add(f.len).ek(EX)?;
            ck!(end <= ext, EX);
            ck!(i == 0 || f.offset >= oend, FD);
            starts.push(f.offset);
            oend = end;
        }
        for f in frags {
            let sl = rx.get(uem(f.offset)?..uem(f.offset + f.len)?).ek(EM)?;
            if f.offset > pend {
                let pu = U::try_from(pend).unwrap_or(U::MAX);
                ck!(
                    sl == f.bytes.as_slice()
                        || rx.get(pu..pu.saturating_add(f.bytes.len())) != Some(f.bytes.as_slice()),
                    FD
                );
                return Err(E::ke(UG));
            }
            ck!(sl == f.bytes.as_slice(), EM);
            pend = f.offset + f.len;
        }
        ck!(pend == ext, UG);
        ck!(seen.contains(&epi), EJ);
        for f in frags {
            for t in &f.jump_targets {
                ck!(seen.contains(t), EJ);
            }
            let mut rel = 0;
            while rel < f.bytes.len() {
                let (l, bt) = dec_one(&f.bytes[rel..], f.offset.checked_add(rel as u64).ek(EU)?)?;
                ck!(l != 0 && rel + l <= f.bytes.len(), EU);
                if let Some(t) = bt {
                    ck!(seen.contains(&t), EJ);
                    ck!(f.jump_targets.contains(&t), UB);
                }
                rel += l;
            }
        }
        let ab = blake3_bytes(rx);
        let bb = H::dom(VALIDATED_IMAGE_BINDING_DIGEST_DOMAIN)
            .u(&ab)
            .u64s(&[ext, epi, starts.len() as u64])
            .u64s(&starts)
            .fin();
        Ok(Self(ab, ext, frags.len(), epi, starts, bb))
    }
    pub fn check_from_elf64(elf: &[u8], v: u64, l: u64, fs: &[Hf], ep: u64) -> R<Self> {
        Self::check_from_elf64_with_mode(elf, v, l, fs, ep, Ebm::StaticPvhExec)
    }
    pub fn check_from_elf64_with_mode(
        elf: &[u8],
        vaddr: u64,
        len: u64,
        frags: &[Hf],
        epi: u64,
        mode: Ebm,
    ) -> R<Self> {
        let pvh = matches!(mode, Ebm::StaticPvhExec);
        let hdr = parse_elf64_header(elf).ek(EM)?;
        if pvh {
            validate_static_pvh_phdr_and_shdr(elf, &hdr).map_err(|e| {
                use ElfCoreError::*;
                E::ke(match e {
                    StaticPvhRequiresEtExec => NE,
                    ForbiddenDynamicPhdr | ForbiddenRelocOrDynamicShdr | ExecutableGnuStack => DF,
                    ShdrTableOutOfBounds if hdr.e_shnum == 0 && hdr.e_shoff != 0 => DF,
                    _ => EM,
                })
            })?;
        } else {
            ck!(hdr.e_type == ET_DYN, EM);
        }
        let mut pts = vec![];
        for i in 0..U::from(hdr.e_phnum) {
            let ph = uem(hdr.e_phoff)?
                .checked_add(i.checked_mul(U::from(ELF64_PHENTSIZE)).ek(EM)?)
                .ek(EM)?;
            if read_u32_le(elf, ph).ek(EM)? != PT_LOAD {
                continue;
            }
            let r64 = |o| read_u64_le(elf, ph + o).ek(EM);
            pts.push(PtLoadEntry {
                p_flags: read_u32_le(elf, ph + 4).ek(EM)?,
                p_offset: r64(8)?,
                p_vaddr: r64(16)?,
                p_paddr: r64(24)?,
                p_filesz: r64(32)?,
                p_memsz: r64(40)?,
            });
        }
        validate_pt_load_geometry(&pts, elf.len() as u64).ek(EM)?;
        if pvh {
            validate_pvh_physical_placement(&pts).ek(PP)?;
        }
        let seg = pts[find_containing_pt_load(&pts, vaddr, len, PF_R | PF_X, PF_W).ek(EM)?];
        let rel = vaddr.checked_sub(seg.p_vaddr).ek(EM)?;
        ck!(rel.checked_add(len).ek(EX)? <= seg.p_filesz, EM);
        let fs = uem(seg.p_offset.checked_add(rel).ek(EM)?)?;
        let fe = fs.checked_add(uem(len)?).ek(EM)?;
        Self::check(elf.get(fs..fe).ek(EM)?, len, frags, epi)
    }
}
fn modrm(b: &[u8], pos: U) -> R<(u8, U)> {
    let r = *b.get(pos).ek(EU)?;
    let (mb, rm, mut ex) = (r >> 6, r & 7, 0usize);
    if mb != 3 {
        let eff = if rm == 4 {
            ex += 1;
            *b.get(pos + 1).ek(EU)? & 7
        } else {
            rm
        };
        ex += match (mb, eff) {
            (0, 5) | (2, _) => 4,
            (1, _) => 1,
            _ => 0,
        };
    }
    ck!(
        pos.checked_add(1).and_then(|v| v.checked_add(ex)).ek(EU)? <= b.len(),
        EU
    );
    Ok((r, 1 + ex))
}
fn dec_br(b: &[u8], pos: U, pc: u64, db: U, rex: O<u8>) -> R<(U, O<u64>)> {
    ck!(rex.is_none(), EU);
    let disp = if db == 1 {
        i64::from(*b.get(pos).ek(EU)? as i8)
    } else {
        i64::from(read_u32_le(b, pos).ek(EU)? as i32)
    };
    let end = pc.checked_add((pos + db) as u64).ek(EU)?;
    Ok((pos + db, Some(end.checked_add_signed(disp).ek(EJ)?)))
}
fn reg(r: u8) -> u8 {
    (r >> 3) & 7
}
fn dec_one(b: &[u8], pc: u64) -> R<(U, O<u64>)> {
    let ok = |n| (n <= b.len()).then_some((n, None)).ek(EU);
    let mok = |p, chk: fn(u8) -> B, ex| {
        let (rm, m) = modrm(b, p)?;
        ck!(chk(rm), EU);
        ok(p + m + ex)
    };
    let mlen = |p, ex| mok(p, |_| true, ex);
    ck!(!b.is_empty(), EU);
    let h66 = b[0] == 0x66;
    let mut p = U::from(h66);
    let rex = b
        .get(p)
        .copied()
        .filter(|x| (0x40..=0x4f).contains(x))
        .inspect(|_| p += 1);
    let (rw, op) = (rex.is_some_and(|r| (r & 8) != 0), *b.get(p).ek(EU)?);
    p += 1;
    if h66 {
        ck!(!rw, EU);
        return match op {
            0x90 if rex.is_none() => ok(p),
            0x89 | 0x8b => mlen(p, 0),
            0xb8..=0xbf => ok(p + 2),
            _ => Err(E::ke(EU)),
        };
    }
    match op {
        0x90 | 0xc3 | 0x50..=0x5f | 0x98 | 0x99 => ok(p),
        0xcc => {
            ck!(rex.is_none(), EU);
            ok(p)
        }
        0xeb | 0x70..=0x7f => dec_br(b, p, pc, 1, rex),
        0xe8 | 0xe9 => dec_br(b, p, pc, 4, rex),
        0xb8..=0xbf => ok(p + if rw { 8 } else { 4 }),
        op if op == 0xa8 || (op < 0x40 && (op & 7) == 4) => ok(p + 1),
        op if op == 0xa9 || (op < 0x40 && (op & 7) == 5) => ok(p + 4),
        0x63 | 0x84 | 0x85 | 0x88..=0x8b => mlen(p, 0),
        0x00..=0x3f if (op & 7) < 4 => mlen(p, 0),
        0x8d => mok(p, |r| (r >> 6) != 3, 0),
        0x80 | 0x83 | 0x6b => mlen(p, 1),
        0x81 | 0x69 => mlen(p, 4),
        0xc6 | 0xc7 => mok(p, |r| reg(r) == 0, if op == 0xc6 { 1 } else { 4 }),
        0xc0 | 0xc1 | 0xd0..=0xd3 => mok(
            p,
            |r| matches!(reg(r), 0 | 1 | 4 | 5 | 7),
            U::from(op <= 0xc1),
        ),
        0xf6 | 0xf7 => {
            let (rm, m) = modrm(b, p)?;
            let r = reg(rm);
            ck!(r != 1, EU);
            ok(p + m
                + if r != 0 {
                    0
                } else if op == 0xf6 {
                    1
                } else {
                    4
                })
        }
        0xff => mok(p, |r| matches!(reg(r), 0 | 1), 0),
        0x0f => match *b.get(p).ek(EU)? {
            0x80..=0x8f => dec_br(b, p + 1, pc, 4, rex),
            0x40..=0x4f | 0x90..=0x9f | 0xaf | 0xb6 | 0xb7 | 0xbe | 0xbf => mlen(p + 1, 0),
            0xc8..=0xcf => ok(p + 1),
            0x1f => mok(p + 1, |r| reg(r) == 0, 0),
            _ => Err(E::ke(EU)),
        },
        _ => Err(E::ke(EU)),
    }
}
sealed_record! {
    pub struct ConsumerPilotStatement(
        0 ref fn_name: String => str,
        1 ref lowering: String => str,
        2 copy ssa_blake3: B3,
        3 copy spec_id: O<B3>,
        4 copy frame_bytes: u64,
        5 ref image_binding: Vib,
        6 copy statement_blake3: B3,
        7 copy authority_token: ConsumerAuthorityToken,
    )
}
impl Cps {
    pub fn build(
        parser: &dyn NssaSourceParserPort,
        src: &str,
        hints: &Lh,
        rx: &[u8],
        ext: u64,
        sid: O<B3>,
    ) -> R<Self> {
        let (
            p,
            Lh {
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
        ck!(*claimed_ssa_blake3 == p.1 && claimed_fn_name == &p.0, SA);
        let ib = Vib::check(rx, ext, fragments, *epilogue_offset)?;
        ck!(
            *claimed_text_bytes == ib.1 && *claimed_text_blake3 == ib.0,
            EM
        );
        let sb = H::dom(PILOT_STATEMENT_DIGEST_DOMAIN)
            .ls(&p.0)
            .ls(lowering)
            .u(&p.1)
            .opt32(sid.as_ref())
            .u64(*frame_bytes)
            .u(&ib.5)
            .fin();
        let at = ConsumerAuthorityToken::mint_consumer_owned(sb).ek(SA)?;
        Ok(Self(
            p.0,
            lowering.clone(),
            p.1,
            sid,
            *frame_bytes,
            ib,
            sb,
            at,
        ))
    }
    cim!(s; pub artifact_blake3() -> B3 => s.5.0);
}
