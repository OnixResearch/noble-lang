#![forbid(unsafe_code)]
//! Regression tests: `noble-embed` reads a dynamic `.npkg` payload's exports through `PT_DYNAMIC`,
//! as the dynamic loader does.
//!
//! The release packer writes ELF payloads whose only section headers are `.text` and `.shstrtab`.
//! `noble-embed` used to require a `.dynsym` section header for every x86-64 dynamic payload, so it
//! rejected every shipped package before authentication (`E_PCC_DYNSYM_MISSING`), and it never
//! checked AArch64 dynamic exports at all. The payloads built here have the release layout: a
//! read-only `PT_LOAD` holding `DT_HASH`, `DT_SYMTAB`, `DT_STRTAB` and `PT_DYNAMIC`, an `R|X`
//! `PT_LOAD` at 0x1000, and a non-executable `PT_GNU_STACK`.

use std::collections::BTreeMap;

use noble_embed::npkg::{
    load_verified_npkg, EmbedAuthPolicy, HostIsaCaps, PinnedSymbolCode, ELF_MACHINE_AARCH64,
    ELF_MACHINE_X86_64, NPKG_FLAG_ELF_DYN, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_HEADER_HASH_COVERED,
    NPKG_HEADER_SIZE, NPKG_MAGIC, NPKG_VERSION,
};
use noble_pcc::pqc_lms::encode_hex;

const SPEC_ID: [u8; 32] = [0x51u8; 32];
const CONTRACT_ID: [u8; 32] = [0x52u8; 32];
const ABI_ID: [u8; 32] = [0x53u8; 32];
const PAGE: usize = 0x1000;

/// x86-64 `entry`: `mov eax, 1; ret` and `helper`: `mov eax, 42; ret`.
const X86_ENTRY: &[u8] = &[0xB8, 0x01, 0x00, 0x00, 0x00, 0xC3];
const X86_HELPER: &[u8] = &[0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3];
/// AArch64 `entry`: `mov x0, #1; ret` and `helper`: `mov x0, #42; ret`.
const ARM_ENTRY: &[u8] = &[0x20, 0x00, 0x80, 0xD2, 0xC0, 0x03, 0x5F, 0xD6];
const ARM_HELPER: &[u8] = &[0x40, 0x05, 0x80, 0xD2, 0xC0, 0x03, 0x5F, 0xD6];

/// Where the builder put each loader table, so tests can corrupt one field at a time.
struct Payload {
    elf: Vec<u8>,
    text: Vec<u8>,
    /// `(name, exec_text offset, size)` of the symbols the `.npkg` lists.
    symbols: Vec<(String, u32, u32)>,
    hash_off: usize,
    dynsym_off: usize,
    dynamic_off: usize,
    phoff: usize,
}

impl Payload {
    /// File offset of dynamic symbol `index` (0 is `STN_UNDEF`).
    fn sym(&self, index: usize) -> usize {
        self.dynsym_off + index * 24
    }

    /// File offset of program header `index` (3 is `PT_GNU_STACK`).
    fn phdr(&self, index: usize) -> usize {
        self.phoff + index * 56
    }

    /// File offset of `PT_DYNAMIC` entry `index` (the builder leaves 5 and 6 as `DT_NULL`).
    fn dyn_entry(&self, index: usize) -> usize {
        self.dynamic_off + index * 16
    }
}

fn put(buf: &mut [u8], off: usize, bytes: &[u8]) {
    buf[off..off + bytes.len()].copy_from_slice(bytes);
}

fn sysv_hash(name: &[u8]) -> u32 {
    let mut h = 0u32;
    for &b in name {
        h = (h << 4).wrapping_add(u32::from(b));
        let g = h & 0xf000_0000;
        if g != 0 {
            h ^= g >> 24;
        }
        h &= !g;
    }
    h
}

/// A dynamic `ET_DYN` payload in the release layout. `symbols` are laid out from 0x1000 with
/// `pad` NOP bytes between them; `elf_only` adds `STT_FUNC` exports the `.npkg` does not list,
/// as `(name, exec_text offset, size)`. `section_headers` appends `NULL`, `.text` and `.shstrtab`
/// headers, as the release packer does.
fn build_payload(
    machine: u16,
    symbols: &[(&str, &[u8])],
    pad: usize,
    elf_only: &[(&str, u32, u32)],
    section_headers: bool,
) -> Payload {
    let nop: &[u8] = if machine == ELF_MACHINE_AARCH64 { &[0x1F, 0x20, 0x03, 0xD5] } else { &[0x90] };
    let mut text = Vec::new();
    let mut listed = Vec::new();
    for (i, &(name, code)) in symbols.iter().enumerate() {
        if i > 0 {
            for _ in 0..pad / nop.len() {
                text.extend_from_slice(nop);
            }
        }
        listed.push((name.to_string(), text.len() as u32, code.len() as u32));
        text.extend_from_slice(code);
    }
    let exports: Vec<(String, u32, u32)> = listed
        .iter()
        .cloned()
        .chain(elf_only.iter().map(|&(n, o, s)| (n.to_string(), o, s)))
        .collect();

    let mut dynstr = vec![0u8];
    let mut name_offs = Vec::new();
    for (name, _, _) in &exports {
        name_offs.push(dynstr.len() as u32);
        dynstr.extend_from_slice(name.as_bytes());
        dynstr.push(0);
    }
    let nsyms = 1 + exports.len();
    let mut dynsym = vec![0u8; nsyms * 24];
    for (i, (_, off, size)) in exports.iter().enumerate() {
        let b = (i + 1) * 24;
        put(&mut dynsym, b, &name_offs[i].to_le_bytes());
        dynsym[b + 4] = 0x12; // STB_GLOBAL | STT_FUNC, STV_DEFAULT
        put(&mut dynsym, b + 6, &1u16.to_le_bytes());
        put(&mut dynsym, b + 8, &(PAGE as u64 + u64::from(*off)).to_le_bytes());
        put(&mut dynsym, b + 16, &u64::from(*size).to_le_bytes());
    }
    let nbucket = 17usize;
    let mut buckets = vec![0u32; nbucket];
    let mut chains = vec![0u32; nsyms];
    for (i, (name, _, _)) in exports.iter().enumerate() {
        let bucket = sysv_hash(name.as_bytes()) as usize % nbucket;
        chains[i + 1] = buckets[bucket];
        buckets[bucket] = (i + 1) as u32;
    }
    let mut hash = Vec::new();
    hash.extend_from_slice(&(nbucket as u32).to_le_bytes());
    hash.extend_from_slice(&(nsyms as u32).to_le_bytes());
    for word in buckets.iter().chain(chains.iter()) {
        hash.extend_from_slice(&word.to_le_bytes());
    }

    let a8 = |v: usize| (v + 7) & !7;
    let phoff = 64;
    let hash_off = a8(phoff + 4 * 56);
    let dynsym_off = a8(hash_off + hash.len());
    let dynstr_off = a8(dynsym_off + dynsym.len());
    let dynamic_off = a8(dynstr_off + dynstr.len());
    // Two spare DT_NULL slots let a test add a tag without moving anything.
    let dynamic: [(i64, u64); 7] = [
        (4, hash_off as u64),
        (5, dynstr_off as u64),
        (6, dynsym_off as u64),
        (10, dynstr.len() as u64),
        (11, 24),
        (0, 0),
        (0, 0),
    ];
    let dyn_len = dynamic.len() * 16;
    let ro_len = dynamic_off + dyn_len;
    assert!(ro_len <= PAGE, "loader tables must fit in the read-only page");

    let mut elf = vec![0u8; PAGE + text.len()];
    put(&mut elf, 0, &[0x7f, b'E', b'L', b'F', 2, 1, 1]);
    put(&mut elf, 16, &3u16.to_le_bytes()); // ET_DYN
    put(&mut elf, 18, &machine.to_le_bytes());
    put(&mut elf, 20, &1u32.to_le_bytes());
    put(&mut elf, 32, &(phoff as u64).to_le_bytes());
    put(&mut elf, 52, &64u16.to_le_bytes());
    put(&mut elf, 54, &56u16.to_le_bytes());
    put(&mut elf, 56, &4u16.to_le_bytes());
    let phdrs: [(u32, u32, u64, u64, u64); 4] = [
        (1, 4, 0, ro_len as u64, PAGE as u64),                            // PT_LOAD R
        (1, 5, PAGE as u64, text.len() as u64, PAGE as u64),              // PT_LOAD R|X
        (2, 4, dynamic_off as u64, dyn_len as u64, 8),                    // PT_DYNAMIC
        (0x6474_e551, 6, 0, 0, 16),                                       // PT_GNU_STACK RW
    ];
    for (i, &(p_type, flags, at, len, align)) in phdrs.iter().enumerate() {
        let b = phoff + i * 56;
        put(&mut elf, b, &p_type.to_le_bytes());
        put(&mut elf, b + 4, &flags.to_le_bytes());
        for field in [8, 16, 24] {
            put(&mut elf, b + field, &at.to_le_bytes()); // p_offset == p_vaddr == p_paddr
        }
        put(&mut elf, b + 32, &len.to_le_bytes());
        put(&mut elf, b + 40, &len.to_le_bytes());
        put(&mut elf, b + 48, &align.to_le_bytes());
    }
    put(&mut elf, hash_off, &hash);
    put(&mut elf, dynsym_off, &dynsym);
    put(&mut elf, dynstr_off, &dynstr);
    for (i, &(tag, value)) in dynamic.iter().enumerate() {
        put(&mut elf, dynamic_off + i * 16, &tag.to_le_bytes());
        put(&mut elf, dynamic_off + i * 16 + 8, &value.to_le_bytes());
    }
    put(&mut elf, PAGE, &text);

    if section_headers {
        let shstrtab = b"\0.text\0.shstrtab\0";
        let shstr_off = elf.len();
        elf.extend_from_slice(shstrtab);
        while !elf.len().is_multiple_of(8) {
            elf.push(0);
        }
        let shoff = elf.len();
        let mut headers = vec![0u8; 3 * 64];
        // [1] .text: SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR
        put(&mut headers, 64, &1u32.to_le_bytes());
        put(&mut headers, 64 + 4, &1u32.to_le_bytes());
        put(&mut headers, 64 + 8, &6u64.to_le_bytes());
        put(&mut headers, 64 + 16, &(PAGE as u64).to_le_bytes());
        put(&mut headers, 64 + 24, &(PAGE as u64).to_le_bytes());
        put(&mut headers, 64 + 32, &(text.len() as u64).to_le_bytes());
        put(&mut headers, 64 + 48, &16u64.to_le_bytes());
        // [2] .shstrtab: SHT_STRTAB
        put(&mut headers, 128, &7u32.to_le_bytes());
        put(&mut headers, 128 + 4, &3u32.to_le_bytes());
        put(&mut headers, 128 + 24, &(shstr_off as u64).to_le_bytes());
        put(&mut headers, 128 + 32, &(shstrtab.len() as u64).to_le_bytes());
        put(&mut headers, 128 + 48, &1u64.to_le_bytes());
        elf.extend_from_slice(&headers);
        put(&mut elf, 40, &(shoff as u64).to_le_bytes());
        put(&mut elf, 58, &64u16.to_le_bytes());
        put(&mut elf, 60, &3u16.to_le_bytes());
        put(&mut elf, 62, &2u16.to_le_bytes());
    }

    Payload {
        elf,
        text,
        symbols: listed,
        hash_off,
        dynsym_off,
        dynamic_off,
        phoff,
    }
}

fn align_up(v: usize, a: usize) -> usize {
    v.div_ceil(a) * a
}

/// Unsigned single-ISA `.npkg` around `payload`; its symbol table lists `payload.symbols`.
fn npkg(payload: &Payload, isa: &str) -> Vec<u8> {
    let mut symtab = Vec::new();
    let mut meta_symbols = Vec::new();
    for (name, off, size) in &payload.symbols {
        let mut entry = [0u8; 128];
        put(&mut entry, 0, name.as_bytes());
        put(&mut entry, 64, &off.to_le_bytes());
        put(&mut entry, 68, &size.to_le_bytes());
        put(&mut entry, 72, &16u32.to_le_bytes());
        put(&mut entry, 80, isa.as_bytes());
        symtab.extend_from_slice(&entry);
        meta_symbols.push(serde_json::json!({
            "name": name, "exec_offset": off, "size_bytes": size,
            "stack_bound_bytes": 16u32, "isa_required": isa
        }));
    }
    let metadata = serde_json::to_vec(&serde_json::json!({
        "schema": "npkg-metadata/v1",
        "package_name": "loader_view.npkg",
        "verification_tier": "T1_NATIVE_BYTES",
        "isa_required": isa,
        "spec_id": encode_hex(&SPEC_ID),
        "contract_id": encode_hex(&CONTRACT_ID),
        "abi_id": encode_hex(&ABI_ID),
        "symbols": meta_symbols,
    }))
    .expect("metadata json");

    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len();
    out.extend_from_slice(&symtab);
    let meta_off = align_up(out.len(), 8);
    out.resize(meta_off, 0);
    out.extend_from_slice(&metadata);
    let exec_off = align_up(out.len(), 4096);
    out.resize(exec_off, 0);
    out.extend_from_slice(&payload.text);
    let pay_off = align_up(out.len(), 4096);
    out.resize(pay_off, 0);
    out.extend_from_slice(&payload.elf);

    let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN;
    let pay_b3 = *blake3::hash(&payload.elf).as_bytes();
    let mut hdr = [0u8; NPKG_HEADER_SIZE];
    put(&mut hdr, 0, &NPKG_MAGIC);
    put(&mut hdr, 8, &NPKG_VERSION.to_le_bytes());
    put(&mut hdr, 12, &flags.to_le_bytes());
    put(&mut hdr, 16, &SPEC_ID);
    put(&mut hdr, 48, &CONTRACT_ID);
    put(&mut hdr, 80, &ABI_ID);
    put(&mut hdr, 112, &pay_b3);
    put(&mut hdr, 144, &(symtab_off as u64).to_le_bytes());
    put(&mut hdr, 152, &(payload.symbols.len() as u32).to_le_bytes());
    put(&mut hdr, 156, &128u32.to_le_bytes());
    put(&mut hdr, 160, &(meta_off as u64).to_le_bytes());
    put(&mut hdr, 168, &(metadata.len() as u64).to_le_bytes());
    put(&mut hdr, 176, &(pay_off as u64).to_le_bytes());
    put(&mut hdr, 184, &(payload.elf.len() as u64).to_le_bytes());
    put(&mut hdr, 192, &(exec_off as u64).to_le_bytes());
    put(&mut hdr, 200, &(payload.text.len() as u64).to_le_bytes());
    put(&mut hdr, 240, &(out.len() as u64).to_le_bytes());
    put(&mut hdr, 256, blake3::hash(&symtab).as_bytes());
    put(&mut hdr, 288, blake3::hash(&metadata).as_bytes());
    put(&mut hdr, 320, &pay_b3);
    put(&mut hdr, 352, blake3::hash(&payload.text).as_bytes());
    put(&mut hdr, 384, blake3::hash(&[]).as_bytes());
    put(&mut hdr, 416, blake3::hash(&[]).as_bytes());
    let hdr_b3 = *blake3::hash(&hdr[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    put(&mut hdr, 480, &hdr_b3);
    out[0..NPKG_HEADER_SIZE].copy_from_slice(&hdr);
    out
}

/// The consumer's keyless pins for `payload`'s listed symbols.
fn pins(payload: &Payload) -> EmbedAuthPolicy {
    let mut expected_symbols = BTreeMap::new();
    for (name, off, size) in &payload.symbols {
        let start = *off as usize;
        expected_symbols.insert(
            name.clone(),
            PinnedSymbolCode {
                text_blake3: *blake3::hash(&payload.text[start..start + *size as usize]).as_bytes(),
                exec_offset: *off,
            },
        );
    }
    EmbedAuthPolicy::KeylessPinnedSpec {
        expected_spec_id: SPEC_ID,
        expected_symbols,
    }
}

fn x86(elf_only: &[(&str, u32, u32)]) -> Payload {
    build_payload(ELF_MACHINE_X86_64, &[("entry", X86_ENTRY), ("helper", X86_HELPER)], 2, elf_only, false)
}

fn load_x86(payload: &Payload) -> Result<(), &'static str> {
    load_x86_detail(payload).map_err(|(code, _)| code)
}

/// The error code and message, for checks whose code other checks also use.
fn load_x86_detail(payload: &Payload) -> Result<(), (&'static str, String)> {
    load_verified_npkg(&npkg(payload, "x86_64"), &pins(payload), HostIsaCaps::x86_64_baseline())
        .map(|_| ())
        .map_err(|e| (e.code, e.message))
}

fn load_arm_detail(payload: &Payload) -> Result<(), (&'static str, String)> {
    load_verified_npkg(&npkg(payload, "aarch64-neon"), &pins(payload), HostIsaCaps::aarch64_neon())
        .map(|_| ())
        .map_err(|e| (e.code, e.message))
}

fn assert_forged(result: Result<(), (&'static str, String)>, message_part: &str) {
    let (code, message) = result.expect_err("must fail closed");
    assert_eq!(code, "E_EMBED_NPKG_SYMBOL_FORGED", "{message}");
    assert!(message.contains(message_part), "`{message}` lacks `{message_part}`");
}

#[test]
fn release_shaped_x86_64_payloads_without_a_dynsym_section_load() {
    for section_headers in [false, true] {
        let payload = build_payload(
            ELF_MACHINE_X86_64,
            &[("entry", X86_ENTRY), ("helper", X86_HELPER)],
            2,
            &[],
            section_headers,
        );
        let package = npkg(&payload, "x86_64");
        let binding = load_verified_npkg(&package, &pins(&payload), HostIsaCaps::x86_64_baseline())
            .unwrap_or_else(|e| panic!("section_headers={section_headers}: {} {}", e.code, e.message));
        assert_eq!(binding.auth_mode(), "keyless_pinned_spec");
        assert_eq!(binding.unverified_text_bytes(), 0);
        assert_eq!(binding.lookup_symbol("helper").expect("helper").exec_offset(), 8);
    }
}

#[test]
fn a_dynsym_section_header_keeps_the_strict_noble_pcc_check() {
    // Retyping `.shstrtab` as SHT_DYNSYM sends the payload down noble-pcc's section cross-check,
    // which this payload cannot pass.
    let mut payload = build_payload(
        ELF_MACHINE_X86_64,
        &[("entry", X86_ENTRY), ("helper", X86_HELPER)],
        2,
        &[],
        true,
    );
    let shoff = u64::from_le_bytes(payload.elf[40..48].try_into().expect("e_shoff")) as usize;
    put(&mut payload.elf, shoff + 2 * 64 + 4, &11u32.to_le_bytes());
    assert_forged(load_x86_detail(&payload), "ELF .dynsym lookup failed");
}

#[test]
fn aarch64_payloads_have_their_dynamic_exports_checked() {
    let payload = build_payload(
        ELF_MACHINE_AARCH64,
        &[("entry", ARM_ENTRY), ("helper", ARM_HELPER)],
        4,
        &[],
        true,
    );
    assert_eq!(load_arm_detail(&payload), Ok(()));

    // Before this check, AArch64 dynamic exports were never compared with the `.npkg` symbols.
    let mut moved = build_payload(
        ELF_MACHINE_AARCH64,
        &[("entry", ARM_ENTRY), ("helper", ARM_HELPER)],
        4,
        &[],
        true,
    );
    let at = moved.sym(2) + 8;
    put(&mut moved.elf, at, &(PAGE as u64 + 4).to_le_bytes());
    assert_forged(load_arm_detail(&moved), "per the ELF's dynamic symbol table");
}

#[test]
fn exports_that_disagree_with_the_npkg_symbol_table_are_rejected() {
    // `helper` exported at a different address than the `.npkg` lists.
    let mut moved = x86(&[]);
    let at = moved.sym(2) + 8;
    put(&mut moved.elf, at, &(PAGE as u64 + 2).to_le_bytes());
    assert_forged(load_x86_detail(&moved), "per the ELF's dynamic symbol table");

    // `helper` exported with a different size.
    let mut resized = x86(&[]);
    let at = resized.sym(2) + 16;
    put(&mut resized.elf, at, &5u64.to_le_bytes());
    assert_forged(load_x86_detail(&resized), "per the ELF's dynamic symbol table");

    // An extra entry point into the middle of `entry` that the `.npkg` does not list.
    assert_forged(load_x86_detail(&x86(&[("backdoor", 1, 5)])), "exports `backdoor`");
}

#[test]
fn every_export_must_be_reachable_through_dt_hash() {
    let mut payload = x86(&[]);
    let buckets = payload.hash_off + 8;
    put(&mut payload.elf, buckets, &[0u8; 17 * 4]);
    assert_eq!(load_x86(&payload), Err("E_EMBED_ELF_DYNSYM_HASH"));
}

#[test]
fn ifunc_weak_and_hidden_exports_are_refused() {
    for (field, value) in [(4usize, 0x1Au8), (4, 0x22), (5, 0x02)] {
        let mut payload = x86(&[]);
        let at = payload.sym(1) + field;
        payload.elf[at] = value;
        let case = format!("st_info/st_other byte {field} = 0x{value:x}");
        assert_eq!(load_x86(&payload), Err("E_EMBED_ELF_DYNSYM"), "{case}");
    }
}

#[test]
fn unmodelled_dynamic_tags_and_program_headers_are_refused() {
    // DT_GNU_HASH would change how the loader resolves names.
    let mut gnu_hash = x86(&[]);
    let at = gnu_hash.dyn_entry(5);
    put(&mut gnu_hash.elf, at, &0x6fff_fef5i64.to_le_bytes());
    put(&mut gnu_hash.elf, at + 8, &(gnu_hash.hash_off as u64).to_le_bytes());
    assert_eq!(load_x86(&gnu_hash), Err("E_EMBED_DYNAMIC_FORBIDDEN_TAG"));

    // An executable stack is refused fail-closed by LoaderImage<DynamicCarrier> / ELF audit.
    let mut exec_stack = x86(&[]);
    let at = exec_stack.phdr(3) + 4;
    put(&mut exec_stack.elf, at, &7u32.to_le_bytes());
    assert!(
        matches!(
            load_x86(&exec_stack),
            Err("E_EMBED_ELF_EXEC_STACK" | "E_EMBED_LOADER_IMAGE")
        ),
        "executable PT_GNU_STACK must be refused fail-closed"
    );

    // PT_TLS in place of PT_GNU_STACK.
    let mut tls = x86(&[]);
    let at = tls.phdr(3);
    put(&mut tls.elf, at, &7u32.to_le_bytes());
    assert_eq!(load_x86(&tls), Err("E_EMBED_ELF_PHDR"));
}

#[test]
fn symbol_tables_inside_the_executable_segment_are_refused() {
    let mut payload = x86(&[]);
    let at = payload.dyn_entry(2) + 8;
    put(&mut payload.elf, at, &(PAGE as u64).to_le_bytes());
    assert_eq!(load_x86(&payload), Err("E_EMBED_ELF_DYNSYM"));
}
