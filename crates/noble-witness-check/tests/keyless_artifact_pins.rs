//! Regression tests for keyless `.npkg` admission with consumer-pinned artifacts
//! (`noble-pinned-spec-manifest/v2`).
//!
//! With v1, `verify-npkg --pinned-spec-manifest` pinned only public `spec_id`s. Every other digest
//! in an `.npkg` is unkeyed, so anyone could ship arbitrary code under a consumer's pinned
//! `spec_id`s and be reported `admitted`. These tests build packages the way an attacker would
//! (no signing key, no Lean) and check that they are now refused, while a package that matches the
//! consumer's pins is still admitted. Runs without the Lean toolchain.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_pcc::pqc_lms::encode_hex;
use noble_pcc::release::receipt::RELEASE_RECEIPT_DIGEST_DOMAIN;
use noble_pcc::release::{ReleasePolicy, RELEASE_RECEIPT_SCHEMA};
use noble_pcc_elf_core::elf64_loader::{
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_DYN,
    EV_CURRENT, PF_R, PF_W, PF_X,
};
use noble_witness_check::npkg::parse_pinned_spec_manifest_json;
use noble_witness_check::{
    compute_symbol_receipt_bundle_blake3, SymbolReceiptDigestInput, FLAG_ELF_DYN,
    FLAG_HAS_EXEC_TEXT, FLAG_HAS_WITNESS, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC,
    NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION, SYMBOL_RECEIPT_BUNDLE_SCHEMA,
};

const OPEN: &str = "noble_aead_chacha20_poly1305_open";
const COMPRESS: &str = "noble_blake3_compress";
/// Released `open`: rejects every tag (`mov eax,-1 ; ret`).
const OPEN_RELEASE: &[u8] = &[0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0xC3];
/// Forged `open`, same length and offset: accepts every tag (`xor eax,eax ; nop x3 ; ret`).
const OPEN_FORGED: &[u8] = &[0x31, 0xC0, 0x90, 0x90, 0x90, 0xC3];
/// Released `compress` (`mov eax,64 ; ret`).
const COMPRESS_RELEASE: &[u8] = &[0xB8, 0x40, 0x00, 0x00, 0x00, 0xC3];
const TEXT_VADDR: u64 = 0x1000;

static SEQ: AtomicU64 = AtomicU64::new(1);

fn b3hex(bytes: &[u8]) -> String {
    encode_hex(blake3::hash(bytes).as_bytes())
}

fn hex32(hex: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex");
    }
    out
}

/// The consumer's pinned `spec_id` for a symbol. Public by design, so attackers copy it too.
fn pinned_spec(name: &str) -> String {
    b3hex(format!("spec:{name}").as_bytes())
}

fn pinned_abi() -> String {
    b3hex(b"consumer-pinned abi_id")
}

fn pinned_contract() -> String {
    b3hex(b"consumer-pinned contract_id")
}

fn sysv_hash(name: &[u8]) -> u32 {
    let mut h = 0u32;
    for &b in name {
        h = h.wrapping_shl(4).wrapping_add(u32::from(b));
        let g = h & 0xf000_0000;
        if g != 0 {
            h ^= g >> 24;
        }
        h &= !g;
    }
    h
}

struct Package {
    bytes: Vec<u8>,
    /// `(name, exec_offset, artifact_blake3 hex)` per exported symbol.
    symbols: Vec<(String, u32, String)>,
}

type BuiltSo = (Vec<u8>, Vec<u8>, Vec<(String, u64, u64)>);

/// Sectionless ET_DYN shaped like `libnoble_crypto.so`: PT_LOAD(R) @0, PT_LOAD(RX) @0x1000,
/// PT_DYNAMIC and an NX PT_GNU_STACK. `pad_before[i]` NOP bytes precede symbol `i`.
fn build_so(entries: &[(&str, &[u8])], pad_before: &[usize]) -> BuiltSo {
    let page = 0x1000usize;
    let mut text = Vec::new();
    let mut layout = Vec::new();
    for (i, &(name, code)) in entries.iter().enumerate() {
        text.extend(std::iter::repeat_n(0x90u8, pad_before[i]));
        layout.push((name.to_string(), (page + text.len()) as u64, code.len() as u64));
        text.extend_from_slice(code);
    }
    let mut dynstr = vec![0u8];
    let mut str_offs = Vec::new();
    for (name, _, _) in &layout {
        str_offs.push(u32::try_from(dynstr.len()).expect("u32"));
        dynstr.extend_from_slice(name.as_bytes());
        dynstr.push(0);
    }
    let nsyms = 1 + layout.len();
    let mut dynsym = vec![0u8; nsyms * 24];
    for (i, (_, vaddr, size)) in layout.iter().enumerate() {
        let b = (i + 1) * 24;
        dynsym[b..b + 4].copy_from_slice(&str_offs[i].to_le_bytes());
        dynsym[b + 4] = 0x12; // STB_GLOBAL | STT_FUNC
        dynsym[b + 6..b + 8].copy_from_slice(&1u16.to_le_bytes());
        dynsym[b + 8..b + 16].copy_from_slice(&vaddr.to_le_bytes());
        dynsym[b + 16..b + 24].copy_from_slice(&size.to_le_bytes());
    }
    let nbucket = 17usize;
    let mut buckets = vec![0u32; nbucket];
    let mut chains = vec![0u32; nsyms];
    for (i, (name, _, _)) in layout.iter().enumerate() {
        let b = (sysv_hash(name.as_bytes()) as usize) % nbucket;
        chains[i + 1] = buckets[b];
        buckets[b] = u32::try_from(i + 1).expect("u32");
    }
    let mut hash_buf = Vec::new();
    hash_buf.extend_from_slice(&u32::try_from(nbucket).expect("u32").to_le_bytes());
    hash_buf.extend_from_slice(&u32::try_from(nsyms).expect("u32").to_le_bytes());
    for b in buckets.iter().chain(chains.iter()) {
        hash_buf.extend_from_slice(&b.to_le_bytes());
    }
    let a8 = |v: usize| (v + 7) & !7;
    let phoff = ELF64_EHDR_SIZE;
    let hash_off = a8(phoff + 4 * usize::from(ELF64_PHENTSIZE));
    let dynsym_off = a8(hash_off + hash_buf.len());
    let dynstr_off = a8(dynsym_off + dynsym.len());
    let dynamic_off = a8(dynstr_off + dynstr.len());
    let dyn_entries: [(i64, u64); 6] = [
        (4, hash_off as u64),
        (5, dynstr_off as u64),
        (6, dynsym_off as u64),
        (10, dynstr.len() as u64),
        (11, 24),
        (0, 0),
    ];
    let dyn_sz = dyn_entries.len() * 16;
    let ro_sz = dynamic_off + dyn_sz;
    let mut img = vec![0u8; page + text.len()];
    img[0..4].copy_from_slice(&ELF_MAGIC);
    img[4] = ELFCLASS64;
    img[5] = ELFDATA2LSB;
    img[6] = EV_CURRENT;
    img[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
    img[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    img[20..24].copy_from_slice(&u32::from(EV_CURRENT).to_le_bytes());
    img[32..40].copy_from_slice(&(phoff as u64).to_le_bytes());
    img[52..54].copy_from_slice(&u16::try_from(ELF64_EHDR_SIZE).expect("u16").to_le_bytes());
    img[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
    img[56..58].copy_from_slice(&4u16.to_le_bytes());
    let phdrs: [(u32, u32, u64, u64, u64, u64); 4] = [
        (1, PF_R, 0, 0, ro_sz as u64, page as u64),
        (1, PF_R | PF_X, page as u64, page as u64, text.len() as u64, page as u64),
        (2, PF_R, dynamic_off as u64, dynamic_off as u64, dyn_sz as u64, 8),
        (0x6474_e551, PF_R | PF_W, 0, 0, 0, 16),
    ];
    for (i, (t, f, off, va, sz, al)) in phdrs.iter().enumerate() {
        let b = phoff + i * usize::from(ELF64_PHENTSIZE);
        img[b..b + 4].copy_from_slice(&t.to_le_bytes());
        img[b + 4..b + 8].copy_from_slice(&f.to_le_bytes());
        img[b + 8..b + 16].copy_from_slice(&off.to_le_bytes());
        img[b + 16..b + 24].copy_from_slice(&va.to_le_bytes());
        img[b + 24..b + 32].copy_from_slice(&va.to_le_bytes());
        img[b + 32..b + 40].copy_from_slice(&sz.to_le_bytes());
        img[b + 40..b + 48].copy_from_slice(&sz.to_le_bytes());
        img[b + 48..b + 56].copy_from_slice(&al.to_le_bytes());
    }
    img[hash_off..hash_off + hash_buf.len()].copy_from_slice(&hash_buf);
    img[dynsym_off..dynsym_off + dynsym.len()].copy_from_slice(&dynsym);
    img[dynstr_off..dynstr_off + dynstr.len()].copy_from_slice(&dynstr);
    for (i, (tag, val)) in dyn_entries.iter().enumerate() {
        let p = dynamic_off + i * 16;
        img[p..p + 8].copy_from_slice(&tag.to_le_bytes());
        img[p + 8..p + 16].copy_from_slice(&val.to_le_bytes());
    }
    img[page..page + text.len()].copy_from_slice(&text);
    (img, text, layout)
}

/// A format-valid `noble-pcc-release-receipt/v2` built only from public constants; no proof ran.
fn unproved_receipt(artifact: &str, claim: &str) -> serde_json::Value {
    let p = ReleasePolicy::pinned_435_legacy_compat();
    let mut r = serde_json::json!({
        "schema": RELEASE_RECEIPT_SCHEMA,
        "subject_kind": "store_world",
        "trust_model": p.expected_trust_model,
        "artifact_blake3": artifact,
        "claim_id": claim,
        "source_closure_blake3": b3hex(b"never-built"),
        "base_closure_blake3": b3hex(b"never-built"),
        "export_blake3": b3hex(b"never-exported"),
        "lean_binary_sha256": p.expected_lean_binary_sha256,
        "libleanshared_sha256": p.expected_libleanshared_sha256,
        "leanexport_sha256": p.expected_leanexport_sha256,
        "nanoda_sha256": p.expected_nanoda_sha256,
        "nanoda_stack_size_bytes": p.required_nanoda_stack_size_bytes,
        "con_ron_sha256": p.expected_con_ron_sha256,
        "con_ron_declarations_checked": 1,
        "leanchecker_paranoid_sha256": p.expected_leanchecker_paranoid_sha256,
        "axioms": [],
        "receipt_blake3": ""
    });
    let mut h = blake3::Hasher::new();
    h.update(RELEASE_RECEIPT_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    for k in [
        "schema", "subject_kind", "trust_model", "artifact_blake3", "claim_id",
        "source_closure_blake3", "base_closure_blake3", "export_blake3", "lean_binary_sha256",
        "libleanshared_sha256", "leanexport_sha256", "nanoda_sha256", "con_ron_sha256",
        "leanchecker_paranoid_sha256",
    ] {
        let s = r[k].as_str().expect("str");
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
        h.update(&[0u8]);
    }
    h.update(&r["nanoda_stack_size_bytes"].as_u64().expect("u64").to_le_bytes());
    h.update(&r["con_ron_declarations_checked"].as_u64().expect("u64").to_le_bytes());
    h.update(&0u64.to_le_bytes());
    r["receipt_blake3"] = serde_json::Value::String(h.finalize().to_hex().to_string());
    r
}

/// Build an `.npkg` exactly as an attacker could: receipts copy the consumer's public `spec_id`s and
/// every digest is recomputed. No key is involved; the bundle's signature fields are dummies.
fn build_package(entries: &[(&str, &[u8])], pad_before: &[usize]) -> Package {
    let (so, text, layout) = build_so(entries, pad_before);
    let so_hex = b3hex(&so);
    let pkg_spec = b3hex(b"package-level spec_id");
    let abi = pinned_abi();
    let contract = pinned_contract();
    let mut receipt_entries = Vec::new();
    for ((name, _, _), &(_, code)) in layout.iter().zip(entries.iter()) {
        let art = b3hex(code);
        let claim = b3hex(format!("claim:{name}").as_bytes());
        let rcpt = unproved_receipt(&art, &claim);
        receipt_entries.push(serde_json::json!({
            "symbol_name": name,
            "spec_id": pinned_spec(name),
            "abi_id": abi,
            "artifact_blake3": art,
            "stmt_blake3": b3hex(b"no theorem was stated"),
            "claim_id": claim,
            "independent_kernel_verified": true,
            "release_receipt_blake3": rcpt["receipt_blake3"],
            "release_receipt": rcpt,
            "lms_receipt_signature_hex": null,
        }));
    }
    let digest_inputs: Vec<SymbolReceiptDigestInput<'_>> = receipt_entries
        .iter()
        .map(|e| SymbolReceiptDigestInput {
            symbol_name: e["symbol_name"].as_str().expect("str"),
            spec_id: e["spec_id"].as_str().expect("str"),
            abi_id: e["abi_id"].as_str().expect("str"),
            artifact_blake3: e["artifact_blake3"].as_str().expect("str"),
            stmt_blake3: e["stmt_blake3"].as_str().expect("str"),
            claim_id: e["claim_id"].as_str().expect("str"),
            independent_kernel_verified: true,
            release_receipt_blake3: e["release_receipt_blake3"].as_str().expect("str"),
            lms_receipt_signature_hex: None,
        })
        .collect();
    let bundle_b3 = compute_symbol_receipt_bundle_blake3(
        SYMBOL_RECEIPT_BUNDLE_SCHEMA, &pkg_spec, &contract, &abi, &so_hex, &digest_inputs,
    );
    let witness = serde_json::to_vec(&serde_json::json!({
        "schema": SYMBOL_RECEIPT_BUNDLE_SCHEMA,
        "spec_id": pkg_spec,
        "contract_id": contract,
        "abi_id": abi,
        "so_blake3": so_hex,
        "bundle_blake3": bundle_b3,
        "signature_kind": "none",
        "lms_signature_hex": "",
        "symbols": receipt_entries,
    }))
    .expect("witness");

    let symbols: Vec<(String, u32, String)> = layout
        .iter()
        .zip(entries.iter())
        .map(|((name, va, _), &(_, code))| {
            (name.clone(), u32::try_from(va - TEXT_VADDR).expect("u32"), b3hex(code))
        })
        .collect();
    let a = |v: usize, al: usize| if v.is_multiple_of(al) { v } else { v + (al - v % al) };
    let mut symtab = Vec::new();
    let mut meta_syms = Vec::new();
    for ((name, off, _), (_, _, size)) in symbols.iter().zip(layout.iter()) {
        let size = u32::try_from(*size).expect("u32");
        let mut e = [0u8; NPKG_SYMTAB_ENTRY_SIZE];
        e[..name.len()].copy_from_slice(name.as_bytes());
        e[64..68].copy_from_slice(&off.to_le_bytes());
        e[68..72].copy_from_slice(&size.to_le_bytes());
        e[72..76].copy_from_slice(&8u32.to_le_bytes());
        e[80..86].copy_from_slice(b"x86_64");
        symtab.extend_from_slice(&e);
        meta_syms.push(serde_json::json!({
            "name": name, "vaddr": TEXT_VADDR + u64::from(*off), "exec_offset": off,
            "size_bytes": size, "stack_bound_bytes": 8, "isa_required": "x86_64",
        }));
    }
    let metadata = serde_json::to_vec(&serde_json::json!({
        "schema": "npkg-metadata/v1", "package_name": "libnoble_crypto.so",
        "verification_tier": "T1_NATIVE_BYTES", "isa_required": "x86_64",
        "spec_id": pkg_spec, "contract_id": contract, "abi_id": abi,
        "text_vaddr": TEXT_VADDR, "symbols": meta_syms,
    }))
    .expect("metadata");
    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len();
    out.extend_from_slice(&symtab);
    let metadata_off = a(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(&metadata);
    let pg = usize::try_from(NPKG_PAGE_SIZE).expect("page");
    let exec_off = a(out.len(), pg);
    out.resize(exec_off, 0);
    out.extend_from_slice(&text);
    let payload_off = a(out.len(), pg);
    out.resize(payload_off, 0);
    out.extend_from_slice(&so);
    let witness_off = a(out.len(), 8);
    out.resize(witness_off, 0);
    out.extend_from_slice(&witness);
    let flags = FLAG_HAS_EXEC_TEXT | FLAG_ELF_DYN | FLAG_HAS_WITNESS;
    let put = |o: &mut Vec<u8>, at: usize, b: &[u8]| o[at..at + b.len()].copy_from_slice(b);
    put(&mut out, 0, &NPKG_MAGIC);
    put(&mut out, 8, &NPKG_VERSION.to_le_bytes());
    put(&mut out, 12, &flags.to_le_bytes());
    put(&mut out, 16, &hex32(&pkg_spec));
    put(&mut out, 48, &hex32(&contract));
    put(&mut out, 80, &hex32(&abi));
    put(&mut out, 112, blake3::hash(&so).as_bytes());
    put(&mut out, 144, &(symtab_off as u64).to_le_bytes());
    put(&mut out, 152, &u32::try_from(symbols.len()).expect("u32").to_le_bytes());
    put(&mut out, 156, &u32::try_from(NPKG_SYMTAB_ENTRY_SIZE).expect("u32").to_le_bytes());
    put(&mut out, 160, &(metadata_off as u64).to_le_bytes());
    put(&mut out, 168, &(metadata.len() as u64).to_le_bytes());
    put(&mut out, 176, &(payload_off as u64).to_le_bytes());
    put(&mut out, 184, &(so.len() as u64).to_le_bytes());
    put(&mut out, 192, &(exec_off as u64).to_le_bytes());
    put(&mut out, 200, &(text.len() as u64).to_le_bytes());
    put(&mut out, 208, &(witness_off as u64).to_le_bytes());
    put(&mut out, 216, &(witness.len() as u64).to_le_bytes());
    let total = out.len() as u64;
    put(&mut out, 240, &total.to_le_bytes());
    put(&mut out, 256, blake3::hash(&symtab).as_bytes());
    put(&mut out, 288, blake3::hash(&metadata).as_bytes());
    put(&mut out, 320, blake3::hash(&so).as_bytes());
    put(&mut out, 352, blake3::hash(&text).as_bytes());
    put(&mut out, 384, blake3::hash(&witness).as_bytes());
    put(&mut out, 416, blake3::hash(&[]).as_bytes());
    let hh = blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]);
    put(&mut out, 480, hh.as_bytes());
    Package { bytes: out, symbols }
}

/// The consumer's pins for a package they trust, e.g. published with a release.
fn v2_pins(trusted: &Package) -> serde_json::Value {
    let mut symbols = serde_json::Map::new();
    for (name, off, art) in &trusted.symbols {
        symbols.insert(
            name.clone(),
            serde_json::json!({
                "spec_id": pinned_spec(name),
                "stmt_blake3": b3hex(b"no theorem was stated"),
                "artifact_blake3": art,
                "exec_offset": off,
            }),
        );
    }
    serde_json::json!({
        "schema": "noble-pinned-spec-manifest/v2",
        "abi_id": pinned_abi(),
        "contract_id": pinned_contract(),
        "symbols": symbols,
    })
}

/// Run the shipped CLI; returns `(exit code, stdout JSON)`.
fn verify_cli(npkg: &[u8], extra: &[&str], pins: Option<&serde_json::Value>) -> (Option<i32>, serde_json::Value) {
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "noble-keyless-pins-{}-{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&dir).expect("mkdir");
    let npkg_path = dir.join("libnoble_crypto.npkg");
    fs::write(&npkg_path, npkg).expect("write npkg");
    let mut args: Vec<String> = vec!["verify-npkg".into(), "--npkg".into(), npkg_path.display().to_string()];
    if let Some(pins) = pins {
        let pins_path = dir.join("spec-pins.json");
        fs::write(&pins_path, serde_json::to_vec_pretty(pins).expect("pins")).expect("write pins");
        args.push("--pinned-spec-manifest".into());
        args.push(pins_path.display().to_string());
    }
    args.extend(extra.iter().map(|s| (*s).to_string()));
    let out = Command::new(env!("CARGO_BIN_EXE_noble-witness-check"))
        .args(&args)
        .output()
        .expect("spawn noble-witness-check");
    let _ = fs::remove_dir_all(&dir);
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let json = serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("non-JSON stdout `{stdout}`: {e}"));
    (out.status.code(), json)
}

fn release() -> Package {
    build_package(&[(OPEN, OPEN_RELEASE), (COMPRESS, COMPRESS_RELEASE)], &[0, 0])
}

#[test]
fn package_matching_the_consumer_pins_is_authenticated_not_admitted() {
    let rel = release();
    let (code, v) = verify_cli(&rel.bytes, &[], Some(&v2_pins(&rel)));
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["authenticated"], true);
    assert_eq!(v["admitted"], false);
    assert_eq!(v["verified"], false);
    assert_eq!(v["verified_symbol_count"], 0);
    assert_eq!(v["auth_mode"], "pinned_spec_id_zero_key");
    assert_eq!(v["pinned_spec_ids"][OPEN], pinned_spec(OPEN));
}

#[test]
fn forged_code_under_copied_spec_ids_is_rejected() {
    // The audit proof of concept: `open` replaced by code that accepts every tag, every digest
    // recomputed, the consumer's public spec_ids copied. v1 admitted this.
    let pins = v2_pins(&release());
    let forged = build_package(&[(OPEN, OPEN_FORGED), (COMPRESS, COMPRESS_RELEASE)], &[0, 0]);
    let (code, v) = verify_cli(&forged.bytes, &[], Some(&pins));
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["error_code"], "E_NPKG_PINNED_ARTIFACT_MISMATCH");
}

#[test]
fn identical_symbol_bytes_at_shifted_offsets_are_rejected() {
    // Composed kernels call each other with `call rel32`. Padding that moves a callee keeps every
    // symbol's bytes identical but lands those calls mid-function, so offsets are pinned too.
    let pins = v2_pins(&release());
    let shifted = build_package(&[(OPEN, OPEN_RELEASE), (COMPRESS, COMPRESS_RELEASE)], &[0, 16]);
    assert_eq!(shifted.symbols[1].2, release().symbols[1].2, "same bytes, different offset");
    let (code, v) = verify_cli(&shifted.bytes, &[], Some(&pins));
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["error_code"], "E_NPKG_PINNED_ARTIFACT_MISMATCH");
    // Control: the shifted package is otherwise well-formed and passes against its own pins.
    let (own_code, own) = verify_cli(&shifted.bytes, &[], Some(&v2_pins(&shifted)));
    assert_eq!(own_code, Some(0), "{own}");
}

#[test]
fn spec_only_pins_are_refused() {
    let rel = release();
    let v1 = serde_json::json!({
        "schema": "noble-pinned-spec-manifest/v1",
        "symbols": { OPEN: pinned_spec(OPEN), COMPRESS: pinned_spec(COMPRESS) },
    });
    let (code, v) = verify_cli(&rel.bytes, &[], Some(&v1));
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["error_code"], "E_NPKG_PINNED_SPEC_V1_REJECTED");

    let flag = format!("{OPEN}={}", pinned_spec(OPEN));
    let (code, v) = verify_cli(&rel.bytes, &["--pinned-spec-id", &flag], None);
    assert_eq!(code, Some(2), "{v}");
    assert_eq!(v["error_code"], "E_USAGE");
}

#[test]
fn v2_manifest_parsing_fails_closed() {
    let good = v2_pins(&release());
    assert!(parse_pinned_spec_manifest_json(&good.to_string()).is_ok());

    let mut unknown_field = good.clone();
    unknown_field["symbols"][OPEN]["note"] = serde_json::json!("x");
    let mut missing_offset = good.clone();
    missing_offset["symbols"][OPEN].as_object_mut().expect("obj").remove("exec_offset");
    let mut negative_offset = good.clone();
    negative_offset["symbols"][OPEN]["exec_offset"] = serde_json::json!(-1);
    let mut wrong_schema = good.clone();
    wrong_schema["schema"] = serde_json::json!("noble-pinned-spec-manifest/v3");
    for (label, manifest, want) in [
        ("unknown field", unknown_field, "E_NPKG_PINNED_SPEC_INVALID"),
        ("missing exec_offset", missing_offset, "E_NPKG_PINNED_SPEC_INVALID"),
        ("negative exec_offset", negative_offset, "E_NPKG_PINNED_SPEC_INVALID"),
        ("unknown schema", wrong_schema, "E_NPKG_PINNED_SPEC_INVALID"),
    ] {
        let err = parse_pinned_spec_manifest_json(&manifest.to_string()).expect_err(label);
        assert_eq!(err.code, want, "case {label}");
    }

    let mut upper_hex = good.clone();
    let art = upper_hex["symbols"][OPEN]["artifact_blake3"].as_str().expect("str").to_uppercase();
    upper_hex["symbols"][OPEN]["artifact_blake3"] = serde_json::json!(art);
    let err = parse_pinned_spec_manifest_json(&upper_hex.to_string()).expect_err("uppercase hex");
    assert_eq!(err.code, "E_WITNESS_INVALID_HEX");

    // Optional top-level expected_exec_text_blake3 / expected_artifact_blake3 parsing & validation.
    let exec_hex = b3hex(b"pinned-exec-text-bytes");
    let art_hex = b3hex(b"pinned-elf-artifact-bytes");
    let mut with_top_pins = good.clone();
    with_top_pins["expected_exec_text_blake3"] = serde_json::json!(exec_hex);
    with_top_pins["expected_artifact_blake3"] = serde_json::json!(art_hex);
    let parsed_top = parse_pinned_spec_manifest_json(&with_top_pins.to_string())
        .expect("manifest with valid top-level exec/artifact pins must parse");
    assert_eq!(parsed_top.expected_exec_text_blake3(), Some(hex32(&exec_hex)));
    assert_eq!(parsed_top.expected_artifact_blake3(), Some(hex32(&art_hex)));

    let zero_hex = "0".repeat(64);
    let mut zero_exec_pin = with_top_pins.clone();
    zero_exec_pin["expected_exec_text_blake3"] = serde_json::json!(zero_hex);
    let err = parse_pinned_spec_manifest_json(&zero_exec_pin.to_string())
        .expect_err("all-zero expected_exec_text_blake3 must fail closed");
    assert_eq!(err.code, "E_NPKG_PINNED_SPEC_INVALID");

    let mut zero_art_pin = with_top_pins.clone();
    zero_art_pin["expected_artifact_blake3"] = serde_json::json!(zero_hex);
    let err = parse_pinned_spec_manifest_json(&zero_art_pin.to_string())
        .expect_err("all-zero expected_artifact_blake3 must fail closed");
    assert_eq!(err.code, "E_NPKG_PINNED_SPEC_INVALID");

    let mut bad_type_pin = with_top_pins.clone();
    bad_type_pin["expected_artifact_blake3"] = serde_json::json!(12345);
    let err = parse_pinned_spec_manifest_json(&bad_type_pin.to_string())
        .expect_err("non-string expected_artifact_blake3 must fail closed");
    assert_eq!(err.code, "E_NPKG_PINNED_SPEC_INVALID");
}

#[test]
fn keyless_witness_requires_consumer_statement_pins() {
    let rel = release();
    let mut missing = v2_pins(&rel);
    for entry in missing["symbols"].as_object_mut().expect("symbols").values_mut() {
        entry.as_object_mut().expect("entry").remove("stmt_blake3");
    }
    // Live replay (--require-replayed) MUST reject missing stmt_blake3 fail-closed
    // BEFORE spawning any replay kernel (prevents proving a trivial theorem in keyless mode).
    let (code, v) = verify_cli(&rel.bytes, &["--require-replayed"], Some(&missing));
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["error_code"], "E_NPKG_PINNED_STMT_MISSING");

    // Static unreplayed keyless mode authenticates exact code bytes + offsets (admitted=false, verified=false).
    let (code, v) = verify_cli(&rel.bytes, &[], Some(&missing));
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["authenticated"], true);
    assert_eq!(v["admitted"], false);
    assert_eq!(v["verified"], false);

    // When stmt_blake3 IS supplied in static keyless mode, any mismatch MUST still fail closed.
    let mut wrong = v2_pins(&rel);
    let old = wrong["symbols"][OPEN]["stmt_blake3"].as_str().expect("stmt").to_string();
    wrong["symbols"][OPEN]["stmt_blake3"] = serde_json::json!(b3hex(b"different statement"));
    assert_ne!(old, wrong["symbols"][OPEN]["stmt_blake3"].as_str().expect("stmt"));
    let (code, v) = verify_cli(&rel.bytes, &[], Some(&wrong));
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["error_code"], "E_NPKG_PINNED_STMT_MISMATCH");
}

#[test]
fn all_zero_artifact_blake3_rejected_by_verus_manifest_core() {
    let rel = release();
    let zero_hex = "0".repeat(64);

    // Receipts-mode pinned-spec-manifest v2 with all-zero artifact_blake3 fails closed.
    let mut zero_art = v2_pins(&rel);
    zero_art["symbols"][OPEN]["artifact_blake3"] = serde_json::json!(zero_hex);
    let err = parse_pinned_spec_manifest_json(&zero_art.to_string())
        .expect_err("all-zero artifact_blake3 must be rejected");
    assert_eq!(err.code, "E_NPKG_PINNED_SPEC_INVALID");
    let (code, v) = verify_cli(&rel.bytes, &[], Some(&zero_art));
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["error_code"], "E_NPKG_PINNED_SPEC_INVALID");

    // BytesOnly-mode pinned-spec-manifest v2 with all-zero artifact_blake3 also fails closed.
    let bytes_only_zero = serde_json::json!({
        "schema": "noble-pinned-spec-manifest/v2",
        "witness": "none",
        "symbols": {
            OPEN: {
                "artifact_blake3": zero_hex,
                "exec_offset": 0,
            }
        }
    });
    let err = parse_pinned_spec_manifest_json(&bytes_only_zero.to_string())
        .expect_err("all-zero bytes-only artifact_blake3 must be rejected");
    assert_eq!(err.code, "E_NPKG_PINNED_SPEC_INVALID");
}

#[test]
fn all_zero_spec_id_in_receipts_mode_rejected_by_verus_manifest_core() {
    let rel = release();
    let zero_hex = "0".repeat(64);

    let mut zero_spec = v2_pins(&rel);
    zero_spec["symbols"][OPEN]["spec_id"] = serde_json::json!(zero_hex);
    let err = parse_pinned_spec_manifest_json(&zero_spec.to_string())
        .expect_err("all-zero spec_id in receipts mode must be rejected");
    assert_eq!(err.code, "E_NPKG_PINNED_SPEC_INVALID");
    let (code, v) = verify_cli(&rel.bytes, &[], Some(&zero_spec));
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["error_code"], "E_NPKG_PINNED_SPEC_INVALID");
}
