#![forbid(unsafe_code)]
//! Regression tests: `noble-embed` keyless admission pins exact code bytes AND offsets
//! (`noble-pinned-spec-manifest/v2`, shared with `noble-witness-check --pinned-spec-manifest`).
//!
//! Before v2, `EmbedAuthPolicy::KeylessPinnedSpec` pinned each symbol's BLAKE3 but not where the
//! symbol sits. Composed kernels call each other with relative `call rel32` displacements, and the
//! loader accepts up to 63 bytes of `0xCC`/`0x90` padding between symbols, so a package that kept
//! every symbol's bytes but moved one of them was admitted, and the caller's `call` landed
//! mid-function. The fixture below is that case: `entry` calls `helper` at offset 8; moving
//! `helper` to offset 7 sends the call to byte 1 of `helper` (`sub al, [rax]; add [rax], al`).

use std::collections::BTreeMap;

use noble_embed::npkg::{
    load_verified_npkg, parse_pinned_spec_manifest_for_embed, EmbedAuthPolicy, HostIsaCaps,
    PinnedSymbolCode, ELF_MACHINE_X86_64, NPKG_AUTHENTICATED_BYTES_TIER, NPKG_FLAG_ELF_DYN,
    NPKG_FLAG_HAS_EXEC_TEXT, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC,
    NPKG_PINNED_SPEC_MANIFEST_SCHEMA, NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1, NPKG_VERSION,
};
use noble_pcc::pqc_lms::encode_hex;

const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ELF_ET_DYN: u16 = 3;
const ELF_PT_LOAD: u32 = 1;

const SPEC_ID: [u8; 32] = [0x11u8; 32];
const CONTRACT_ID: [u8; 32] = [0x22u8; 32];
const ABI_ID: [u8; 32] = [0x33u8; 32];

/// `entry`: `call helper` (rel32 = +3, i.e. offset 8 when `entry` is at 0); `ret`.
const ENTRY: [u8; 6] = [0xE8, 0x03, 0x00, 0x00, 0x00, 0xC3];
/// `helper`: `mov eax, 42`; `ret`.
const HELPER: [u8; 6] = [0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3];
/// Where the release build places `helper` (two `int3` bytes after `entry`).
const RELEASE_HELPER_OFFSET: u32 = 8;

fn align_up(v: usize, a: usize) -> usize {
    let r = v % a;
    if r == 0 {
        v
    } else {
        v.saturating_add(a.saturating_sub(r))
    }
}

fn encode_sym(name: &str, offset: u32, size: u32, stack_bound: u32, isa: &str) -> [u8; 128] {
    let mut e = [0u8; 128];
    e[0..name.len()].copy_from_slice(name.as_bytes());
    e[64..68].copy_from_slice(&offset.to_le_bytes());
    e[68..72].copy_from_slice(&size.to_le_bytes());
    e[72..76].copy_from_slice(&stack_bound.to_le_bytes());
    e[80..80 + isa.len()].copy_from_slice(isa.as_bytes());
    e
}

/// Minimal `ET_DYN` x86-64 ELF: one `R` and one `R|X` `PT_LOAD`, code at file offset 4096.
fn build_elf(code: &[u8]) -> Vec<u8> {
    let text_off = 4096usize;
    let mut elf = vec![0u8; text_off.saturating_add(code.len())];
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&ELF_ET_DYN.to_le_bytes());
    elf[18..20].copy_from_slice(&ELF_MACHINE_X86_64.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());

    elf[64..68].copy_from_slice(&ELF_PT_LOAD.to_le_bytes());
    elf[68..72].copy_from_slice(&4u32.to_le_bytes());
    elf[96..104].copy_from_slice(&512u64.to_le_bytes());
    elf[104..112].copy_from_slice(&512u64.to_le_bytes());
    elf[112..120].copy_from_slice(&4096u64.to_le_bytes());

    let p1 = 120usize;
    let clen = code.len() as u64;
    elf[p1..p1 + 4].copy_from_slice(&ELF_PT_LOAD.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&4096u64.to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&4096u64.to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&4096u64.to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());

    elf[text_off..text_off.saturating_add(code.len())].copy_from_slice(code);
    elf
}

/// Unsigned single-ISA `.npkg` (keyless: no approval section).
fn assemble_npkg(
    symtab: &[u8],
    sym_count: u32,
    metadata: &[u8],
    exec_text: &[u8],
    payload: &[u8],
) -> Vec<u8> {
    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len() as u64;
    out.extend_from_slice(symtab);
    let meta_off = align_up(out.len(), 8);
    out.resize(meta_off, 0);
    out.extend_from_slice(metadata);
    let exec_off = align_up(out.len(), 4096);
    out.resize(exec_off, 0);
    out.extend_from_slice(exec_text);
    let pay_off = align_up(out.len(), 4096);
    out.resize(pay_off, 0);
    out.extend_from_slice(payload);

    let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN;
    let pay_b3 = *blake3::hash(payload).as_bytes();
    let mut hdr = [0u8; NPKG_HEADER_SIZE];
    hdr[0..8].copy_from_slice(&NPKG_MAGIC);
    hdr[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
    hdr[12..16].copy_from_slice(&flags.to_le_bytes());
    hdr[16..48].copy_from_slice(&SPEC_ID);
    hdr[48..80].copy_from_slice(&CONTRACT_ID);
    hdr[80..112].copy_from_slice(&ABI_ID);
    hdr[112..144].copy_from_slice(&pay_b3);
    hdr[144..152].copy_from_slice(&symtab_off.to_le_bytes());
    hdr[152..156].copy_from_slice(&sym_count.to_le_bytes());
    hdr[156..160].copy_from_slice(&128u32.to_le_bytes());
    hdr[160..168].copy_from_slice(&(meta_off as u64).to_le_bytes());
    hdr[168..176].copy_from_slice(&(metadata.len() as u64).to_le_bytes());
    hdr[176..184].copy_from_slice(&(pay_off as u64).to_le_bytes());
    hdr[184..192].copy_from_slice(&(payload.len() as u64).to_le_bytes());
    hdr[192..200].copy_from_slice(&(exec_off as u64).to_le_bytes());
    hdr[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    hdr[240..248].copy_from_slice(&(out.len() as u64).to_le_bytes());
    hdr[256..288].copy_from_slice(blake3::hash(symtab).as_bytes());
    hdr[288..320].copy_from_slice(blake3::hash(metadata).as_bytes());
    hdr[320..352].copy_from_slice(&pay_b3);
    hdr[352..384].copy_from_slice(blake3::hash(exec_text).as_bytes());
    hdr[384..416].copy_from_slice(blake3::hash(&[]).as_bytes());
    hdr[416..448].copy_from_slice(blake3::hash(&[]).as_bytes());
    let hdr_b3 = *blake3::hash(&hdr[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    hdr[480..512].copy_from_slice(&hdr_b3);
    out[0..NPKG_HEADER_SIZE].copy_from_slice(&hdr);
    out
}

/// `entry` at offset 0, `helper` at `helper_offset`, `int3` padding between them. Every layout
/// built here carries byte-identical `entry` and `helper` symbols.
fn package_with_helper_at(helper_offset: u32) -> Vec<u8> {
    let mut exec_text = ENTRY.to_vec();
    exec_text.resize(helper_offset as usize, 0xCC);
    exec_text.extend_from_slice(&HELPER);
    let mut symtab = Vec::new();
    symtab.extend_from_slice(&encode_sym("entry", 0, 6, 16, "x86_64"));
    symtab.extend_from_slice(&encode_sym("helper", helper_offset, 6, 16, "x86_64"));
    let metadata = serde_json::to_vec(&serde_json::json!({
        "schema": "npkg-metadata/v1",
        "package_name": "keyless_offset_pins.npkg",
        "verification_tier": "T1_NATIVE_BYTES",
        "isa_required": "x86_64",
        "spec_id": encode_hex(&SPEC_ID),
        "contract_id": encode_hex(&CONTRACT_ID),
        "abi_id": encode_hex(&ABI_ID),
        "symbols": [
            {
                "name": "entry", "exec_offset": 0u32, "size_bytes": 6u32,
                "stack_bound_bytes": 16u32, "isa_required": "x86_64"
            },
            {
                "name": "helper", "exec_offset": helper_offset, "size_bytes": 6u32,
                "stack_bound_bytes": 16u32, "isa_required": "x86_64"
            }
        ]
    }))
    .expect("metadata json");
    assemble_npkg(&symtab, 2, &metadata, &exec_text, &build_elf(&exec_text))
}

/// The consumer's pin file for the release layout, as the release bundle writes it.
fn release_pin_file() -> serde_json::Value {
    serde_json::json!({
        "schema": NPKG_PINNED_SPEC_MANIFEST_SCHEMA,
        "abi_id": encode_hex(&ABI_ID),
        "contract_id": encode_hex(&CONTRACT_ID),
        "symbols": {
            "entry": {
                "spec_id": encode_hex(&SPEC_ID),
                "artifact_blake3": encode_hex(blake3::hash(&ENTRY).as_bytes()),
                "exec_offset": 0
            },
            "helper": {
                "spec_id": encode_hex(&SPEC_ID),
                "artifact_blake3": encode_hex(blake3::hash(&HELPER).as_bytes()),
                "exec_offset": RELEASE_HELPER_OFFSET
            }
        }
    })
}

fn release_policy() -> EmbedAuthPolicy {
    parse_pinned_spec_manifest_for_embed(&release_pin_file().to_string(), SPEC_ID)
        .expect("release pins parse")
}

fn parse_error_code(case: &str, pin_file: &serde_json::Value) -> &'static str {
    match parse_pinned_spec_manifest_for_embed(&pin_file.to_string(), SPEC_ID) {
        Ok(policy) => panic!("{case}: pin file must be refused, parsed as {policy:?}"),
        Err(err) => err.code,
    }
}

#[test]
fn release_layout_matching_v2_pins_is_admitted() {
    let binding = load_verified_npkg(
        &package_with_helper_at(RELEASE_HELPER_OFFSET),
        &release_policy(),
        HostIsaCaps::x86_64_baseline(),
    )
    .expect("release layout matches the consumer's pins");
    assert_eq!(binding.auth_mode(), "keyless_pinned_spec");
    assert_eq!(binding.unverified_text_bytes(), 0);
    assert_eq!(
        binding.lookup_symbol("entry").expect("entry").exec_offset(),
        0
    );
    assert_eq!(
        binding
            .lookup_symbol("helper")
            .expect("helper")
            .exec_offset(),
        RELEASE_HELPER_OFFSET
    );

    // The parsed policy is exactly the pins the consumer wrote down.
    let mut expected_symbols = BTreeMap::new();
    expected_symbols.insert(
        "entry".to_string(),
        PinnedSymbolCode {
            text_blake3: *blake3::hash(&ENTRY).as_bytes(),
            exec_offset: 0,
        },
    );
    expected_symbols.insert(
        "helper".to_string(),
        PinnedSymbolCode {
            text_blake3: *blake3::hash(&HELPER).as_bytes(),
            exec_offset: RELEASE_HELPER_OFFSET,
        },
    );
    assert_eq!(
        release_policy(),
        EmbedAuthPolicy::KeylessPinnedSpec {
            expected_spec_id: SPEC_ID,
            expected_symbols,
        }
    );
}

#[test]
fn identical_symbol_bytes_at_shifted_offsets_are_rejected() {
    // 7: `entry`'s call lands on byte 1 of `helper`. 16: it lands in the `int3` padding.
    for shifted_offset in [7u32, 16] {
        let package = package_with_helper_at(shifted_offset);

        // Pinned at its own layout the package loads: it is well formed and every symbol's bytes
        // match the release digests, so a digest-only pin cannot tell it from the release build.
        let mut digest_only_view = BTreeMap::new();
        digest_only_view.insert(
            "entry".to_string(),
            PinnedSymbolCode {
                text_blake3: *blake3::hash(&ENTRY).as_bytes(),
                exec_offset: 0,
            },
        );
        digest_only_view.insert(
            "helper".to_string(),
            PinnedSymbolCode {
                text_blake3: *blake3::hash(&HELPER).as_bytes(),
                exec_offset: shifted_offset,
            },
        );
        let as_built = load_verified_npkg(
            &package,
            &EmbedAuthPolicy::KeylessPinnedSpec {
                expected_spec_id: SPEC_ID,
                expected_symbols: digest_only_view,
            },
            HostIsaCaps::x86_64_baseline(),
        )
        .expect("shifted package is well formed and keeps every symbol's bytes");
        assert_eq!(
            as_built
                .lookup_symbol("helper")
                .expect("helper")
                .text_blake3(),
            encode_hex(blake3::hash(&HELPER).as_bytes())
        );

        // The consumer's release pins name the offsets too, so the re-laid-out package is refused.
        let err = load_verified_npkg(&package, &release_policy(), HostIsaCaps::x86_64_baseline())
            .expect_err("moved symbol must fail closed");
        assert_eq!(
            err.code, "E_EMBED_NPKG_SYMBOL_OFFSET_MISMATCH",
            "helper at {shifted_offset}"
        );
    }
}

#[test]
fn v1_pin_files_are_refused() {
    let v1 = serde_json::json!({
        "schema": NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1,
        "symbols": {
            "entry": encode_hex(blake3::hash(&ENTRY).as_bytes()),
            "helper": encode_hex(blake3::hash(&HELPER).as_bytes())
        }
    });
    assert_eq!(
        parse_error_code("v1", &v1),
        "E_EMBED_PINNED_SPEC_V1_REJECTED"
    );
}

#[test]
fn v2_pin_file_parsing_fails_closed() {
    let release = release_pin_file();

    let mut no_offset = release.clone();
    no_offset["symbols"]["helper"]
        .as_object_mut()
        .expect("helper entry")
        .remove("exec_offset");
    assert_eq!(
        parse_error_code("missing exec_offset", &no_offset),
        "E_EMBED_PINNED_SPEC_INVALID"
    );

    let mut no_spec_id = release.clone();
    no_spec_id["symbols"]["entry"]
        .as_object_mut()
        .expect("entry entry")
        .remove("spec_id");
    assert_eq!(
        parse_error_code("missing spec_id", &no_spec_id),
        "E_EMBED_PINNED_SPEC_INVALID"
    );

    let mut unknown_field = release.clone();
    unknown_field["symbols"]["entry"]["size_bytes"] = serde_json::json!(6);
    assert_eq!(
        parse_error_code("unknown symbol field", &unknown_field),
        "E_EMBED_PINNED_SPEC_INVALID"
    );

    let mut bare_digest = release.clone();
    bare_digest["symbols"]["entry"] =
        serde_json::json!(encode_hex(blake3::hash(&ENTRY).as_bytes()));
    assert_eq!(
        parse_error_code("v1-style bare digest", &bare_digest),
        "E_EMBED_PINNED_SPEC_INVALID"
    );

    let bad_offsets = [
        serde_json::json!(-1),
        serde_json::json!(4_294_967_296u64),
        serde_json::json!(8.5),
        serde_json::json!("8"),
    ];
    for bad_offset in bad_offsets {
        let mut bad = release.clone();
        bad["symbols"]["helper"]["exec_offset"] = bad_offset.clone();
        let case = format!("exec_offset {bad_offset}");
        assert_eq!(
            parse_error_code(&case, &bad),
            "E_EMBED_PINNED_SPEC_INVALID",
            "{case}"
        );
    }

    let mut not_hex = release.clone();
    not_hex["symbols"]["entry"]["artifact_blake3"] = serde_json::json!("zz".repeat(32));
    assert_eq!(
        parse_error_code("non-hex artifact_blake3", &not_hex),
        "E_EMBED_INVALID_DIGEST"
    );

    let mut short_spec = release.clone();
    short_spec["symbols"]["entry"]["spec_id"] = serde_json::json!("11");
    assert_eq!(
        parse_error_code("short spec_id", &short_spec),
        "E_EMBED_INVALID_DIGEST"
    );

    let mut v3 = release.clone();
    v3["schema"] = serde_json::json!("noble-pinned-spec-manifest/v3");
    assert_eq!(
        parse_error_code("v3 schema", &v3),
        "E_EMBED_PINNED_SPEC_INVALID"
    );

    let mut empty = release.clone();
    empty["symbols"] = serde_json::json!({});
    assert_eq!(
        parse_error_code("empty symbols", &empty),
        "E_EMBED_PINNED_SPEC_EMPTY"
    );

    let duplicate_key = release.to_string().replacen(
        "\"exec_offset\":0",
        "\"exec_offset\":0,\"exec_offset\":0",
        1,
    );
    assert_ne!(
        duplicate_key,
        release.to_string(),
        "fixture must contain the duplicated key"
    );
    let err =
        parse_pinned_spec_manifest_for_embed(&duplicate_key, SPEC_ID).expect_err("duplicate key");
    assert_eq!(err.code, "E_EMBED_DUPLICATE_JSON_KEY");
}

#[test]
fn v2_receipts_declaration_and_null_spec_ids_never_elevate() {
    let mut pins = release_pin_file();
    let bundle = "ab".repeat(32);
    pins["witness"] = serde_json::json!("symbol_receipts");
    pins["symbol_receipts_blake3"] = serde_json::json!(bundle);
    pins["symbols"]["helper"]["spec_id"] = serde_json::json!(null);

    let policy = parse_pinned_spec_manifest_for_embed(&pins.to_string(), SPEC_ID)
        .expect("receipts declaration and null spec_id parse");
    let EmbedAuthPolicy::KeylessPinnedSpecWithReceipts {
        declared_symbol_receipts_blake3,
        ..
    } = &policy
    else {
        panic!("witness=symbol_receipts must parse as KeylessPinnedSpecWithReceipts");
    };
    assert_eq!(encode_hex(declared_symbol_receipts_blake3), bundle);

    let binding = load_verified_npkg(
        &package_with_helper_at(RELEASE_HELPER_OFFSET),
        &policy,
        HostIsaCaps::x86_64_baseline(),
    )
    .expect("the same byte pins load with a receipts declaration");
    assert_eq!(
        binding.declared_symbol_receipts_blake3(),
        Some(bundle.as_str())
    );
    assert_eq!(
        binding.evidence_depth().as_str(),
        NPKG_AUTHENTICATED_BYTES_TIER
    );
    assert!(!binding.admitted());
    assert!(!binding.verified());
    assert!(!binding.live_replayed());
    assert!(!binding.independent_kernel_verified());
}

#[test]
fn v2_witness_modes_fail_closed() {
    let release = release_pin_file();

    let mut missing_bundle = release.clone();
    missing_bundle["witness"] = serde_json::json!("symbol_receipts");
    assert_eq!(
        parse_error_code("symbol_receipts without bundle digest", &missing_bundle),
        "E_EMBED_PINNED_SPEC_INVALID"
    );

    let mut none_with_bundle = release.clone();
    none_with_bundle["witness"] = serde_json::json!("none");
    none_with_bundle["symbol_receipts_blake3"] = serde_json::json!("ab".repeat(32));
    assert_eq!(
        parse_error_code("witness none with bundle digest", &none_with_bundle),
        "E_EMBED_PINNED_SPEC_INVALID"
    );

    let mut unknown = release;
    unknown["witness"] = serde_json::json!("trust_me");
    assert_eq!(
        parse_error_code("unknown witness mode", &unknown),
        "E_EMBED_PINNED_SPEC_INVALID"
    );
}
