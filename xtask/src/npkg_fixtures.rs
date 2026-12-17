#![forbid(unsafe_code)]
//! Deterministic pure-Rust generator for the Canonical Cross-Language `.npkg`
//! Conformance Suite v1 (`tests/npkg-conformance-v1/`).
//!
//! Replaces `tests/npkg-conformance-v1/generate_fixtures.py` and reproduces all
//! 3 binary `.npkg` fixtures (< 32 KiB total), 16 manifest JSON files, and all
//! 46 conformance vectors (`conformance_vectors.json`) byte-for-byte.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use noble_verify_core::{
    verify_npkg_container_bytes, verify_npkg_structural_bytes, NpkgCoreAuth,
    NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE, NPKG_FLAG_ELF_DYN,
    NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_FLAG_HAS_WITNESS,
    NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC, NPKG_MAGIC_V2, NPKG_PAGE_SIZE,
    NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION, NPKG_VERSION_V2,
};
use serde::ser::SerializeMap;
use serde::{Deserialize, Serialize, Serializer};

use crate::util::{blake3_hex, hex_encode, repo_root};

const RELEASE_RECEIPT_SCHEMA: &str = "noble-pcc-release-receipt/v2";
const RELEASE_RECEIPT_DIGEST_DOMAIN: &str = "noble-pcc-release-receipt-digest/v2";
const RELEASE_TRUST_MODEL: &str = "lean4.35+nanoda-8MB+con-ron-verified+leanchecker-paranoid";
const RELEASE_NANODA_STACK_BYTES: u64 = 8_388_608;
const SYMBOL_RECEIPT_BUNDLE_SCHEMA: &str = "noble-symbol-receipt-bundle/v1";
const SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN: &str = "noble-symbol-receipt-bundle-digest/v1";

const ELF_MAGIC: &[u8; 4] = b"\x7fELF";
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const EV_CURRENT: u8 = 1;
const ET_DYN: u16 = 3;
const EM_X86_64: u16 = 62;
const ELF64_EHDR_SIZE: usize = 64;
const ELF64_PHENTSIZE: usize = 56;
const PF_X: u32 = 1;
const PF_W: u32 = 2;
const PF_R: u32 = 4;

// Compact ET_DYN layout: PT_LOAD[0] RO @ file 0 / vaddr 0x0,
// PT_LOAD[1] RX @ file 0x240 / vaddr 0x1240.
const COMPACT_TEXT_FOFF: usize = 0x240;
const COMPACT_TEXT_VADDR: usize = 0x1240;

const MAX_TOTAL_FIXTURE_BYTES: usize = 32_768;

/// Insertion-order-preserving map wrapper for deterministic JSON serialization.
#[derive(Clone, Debug)]
struct OrderedMap<V>(Vec<(String, V)>);

impl<V: Serialize> Serialize for OrderedMap<V> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(self.0.len()))?;
        for (k, v) in &self.0 {
            map.serialize_entry(k, v)?;
        }
        map.end()
    }
}

#[derive(Deserialize)]
struct ToolchainPinsFile {
    binaries: ToolchainBinaries,
}

#[derive(Deserialize)]
struct ToolchainBinaries {
    lean: ToolchainBinPin,
    libleanshared: ToolchainBinPin,
    leanexport: ToolchainBinPin,
    nanoda_bin: ToolchainBinPin,
    con_ron: ToolchainBinPin,
    leanchecker_paranoid: ToolchainBinPin,
}

#[derive(Deserialize)]
struct ToolchainBinPin {
    sha256: String,
}

#[derive(Serialize)]
struct ReleaseReceiptDoc {
    schema: String,
    subject_kind: String,
    trust_model: String,
    artifact_blake3: String,
    claim_id: String,
    source_closure_blake3: String,
    base_closure_blake3: String,
    export_blake3: String,
    lean_binary_sha256: String,
    libleanshared_sha256: String,
    leanexport_sha256: String,
    nanoda_sha256: String,
    nanoda_stack_size_bytes: u64,
    con_ron_sha256: String,
    con_ron_declarations_checked: u64,
    leanchecker_paranoid_sha256: String,
    axioms: Vec<String>,
    receipt_blake3: String,
}

#[derive(Serialize)]
struct SymbolReceiptEntryDoc {
    symbol_name: String,
    spec_id: String,
    abi_id: String,
    artifact_blake3: String,
    stmt_blake3: String,
    claim_id: String,
    independent_kernel_verified: bool,
    release_receipt_blake3: String,
    release_receipt: ReleaseReceiptDoc,
    lms_receipt_signature_hex: Option<String>,
}

#[derive(Serialize)]
struct SymbolReceiptBundleDoc {
    schema: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    so_blake3: String,
    bundle_blake3: String,
    signature_kind: String,
    lms_signature_hex: String,
    symbols: Vec<SymbolReceiptEntryDoc>,
}

#[derive(Serialize)]
struct NpkgMetadataV1 {
    schema: String,
    package_name: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    text_vaddr: usize,
}

#[derive(Serialize)]
struct NpkgFatMetadataV1 {
    schema: String,
    package_name: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
}

#[derive(Serialize)]
struct ManifestSymbolPin {
    #[serde(skip_serializing_if = "Option::is_none")]
    spec_id: Option<String>,
    artifact_blake3: String,
    exec_offset: usize,
}

#[derive(Serialize)]
struct PinnedManifestV2 {
    schema: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    witness: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    symbol_receipts_blake3: Option<String>,
    abi_id: String,
    contract_id: String,
    symbols: OrderedMap<ManifestSymbolPin>,
}

#[derive(Serialize)]
struct PinnedManifestV1 {
    schema: &'static str,
    symbols: OrderedMap<String>,
}

#[derive(Clone, Serialize)]
struct VerifyCorePin {
    spec_id: String,
    exec_text_blake3: String,
    artifact_blake3: String,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum NpkgMutation {
    XorByte {
        offset: usize,
        mask: u8,
    },
    XorByteRehashOuterPayload {
        offset: usize,
        mask: u8,
    },
    Truncate {
        len: usize,
    },
    AppendHex {
        bytes_hex: String,
    },
    OverwriteHex {
        offset: usize,
        bytes_hex: String,
    },
    OverwriteMetadataRehash {
        metadata_json: String,
    },
    OverwriteNfatSliceHexRehash {
        slice_index: usize,
        slice_rel_offset: usize,
        bytes_hex: String,
    },
    OverwriteHexRehashOuterPayload {
        offset: usize,
        bytes_hex: String,
    },
    XorHeaderRehash {
        offset: usize,
        mask: u32,
    },
}

#[derive(Serialize)]
struct ConformanceVectorDoc {
    id: &'static str,
    category: &'static str,
    description: &'static str,
    npkg_file: &'static str,
    manifest_file: &'static str,
    target_isa: Option<&'static str>,
    mutation: Option<NpkgMutation>,
    post_auth_lookup_symbol: Option<&'static str>,
    verify_core_pin: Option<VerifyCorePin>,
    expected_accept: bool,
    applicable_verifiers: Vec<&'static str>,
    expected_error_class: Option<&'static str>,
    verifier_divergences: BTreeMap<String, String>,
}

#[derive(Serialize)]
struct ConformanceSuiteDoc {
    schema: &'static str,
    scope_card_boundary: &'static str,
    verifiers: Vec<&'static str>,
    fixtures_total_bytes: usize,
    known_divergences: Vec<String>,
    vectors: Vec<ConformanceVectorDoc>,
}

struct ContainerOffsets {
    exec_text_off: usize,
    payload_off: usize,
    total_len: usize,
}

/// Complete in-memory generated output for `tests/npkg-conformance-v1/`.
pub struct GeneratedNpkgSuite {
    pub fixtures: Vec<(String, Vec<u8>)>,
    pub manifests: Vec<(String, String)>,
    pub vectors_json: String,
    pub vector_count: usize,
    pub total_fixture_bytes: usize,
}

fn usage() -> &'static str {
    "\
Usage: cargo xtask generate-npkg-fixtures [--check] [--out-dir <path>]

Deterministic pure-Rust generator for tests/npkg-conformance-v1/:
  --check           Verify generated artifacts match on-disk files byte-for-byte (no writes)
  --out-dir <path>  Target suite directory (default: tests/npkg-conformance-v1)
  -h, --help        Show this help message
"
}

fn align_up(val: usize, align: usize) -> usize {
    let rem = val % align;
    if rem == 0 {
        val
    } else {
        val + (align - rem)
    }
}

fn b3(data: &[u8]) -> [u8; 32] {
    *blake3::hash(data).as_bytes()
}

fn flip_first_hex_nibble(hex_str: &str) -> Result<String, String> {
    let mut chars = hex_str.chars();
    let Some(first) = chars.next() else {
        return Err("cannot flip nibble on empty hex string".to_string());
    };
    let flipped = if first == '0' { '1' } else { '0' };
    let mut out = String::with_capacity(hex_str.len());
    out.push(flipped);
    out.push_str(chars.as_str());
    Ok(out)
}

fn sysv_hash(name: &[u8]) -> u32 {
    let mut h: u32 = 0;
    for &b in name {
        h = (h << 4).wrapping_add(u32::from(b));
        let g = h & 0xF000_0000;
        if g != 0 {
            h ^= g >> 24;
        }
        h &= !g;
    }
    h
}

fn write_u16_le(buf: &mut [u8], off: usize, val: u16) -> Result<(), String> {
    let dst = buf
        .get_mut(off..off + 2)
        .ok_or_else(|| format!("write_u16_le out of bounds at {off}"))?;
    dst.copy_from_slice(&val.to_le_bytes());
    Ok(())
}

fn write_u32_le(buf: &mut [u8], off: usize, val: u32) -> Result<(), String> {
    let dst = buf
        .get_mut(off..off + 4)
        .ok_or_else(|| format!("write_u32_le out of bounds at {off}"))?;
    dst.copy_from_slice(&val.to_le_bytes());
    Ok(())
}

fn write_u64_le(buf: &mut [u8], off: usize, val: u64) -> Result<(), String> {
    let dst = buf
        .get_mut(off..off + 8)
        .ok_or_else(|| format!("write_u64_le out of bounds at {off}"))?;
    dst.copy_from_slice(&val.to_le_bytes());
    Ok(())
}

fn write_i64_le(buf: &mut [u8], off: usize, val: i64) -> Result<(), String> {
    let dst = buf
        .get_mut(off..off + 8)
        .ok_or_else(|| format!("write_i64_le out of bounds at {off}"))?;
    dst.copy_from_slice(&val.to_le_bytes());
    Ok(())
}

fn copy_slice(buf: &mut [u8], off: usize, src: &[u8]) -> Result<(), String> {
    let end = off
        .checked_add(src.len())
        .ok_or_else(|| "slice offset overflow".to_string())?;
    let dst = buf
        .get_mut(off..end)
        .ok_or_else(|| format!("copy_slice out of bounds at {off}..{end}"))?;
    dst.copy_from_slice(src);
    Ok(())
}

fn build_compact_et_dyn(entries: &[(&str, &[u8])]) -> Result<(Vec<u8>, Vec<u8>), String> {
    let mut text = Vec::new();
    let mut layout: Vec<(&str, usize, usize)> = Vec::with_capacity(entries.len());
    for &(name, code) in entries {
        let vaddr = COMPACT_TEXT_VADDR + text.len();
        layout.push((name, vaddr, code.len()));
        text.extend_from_slice(code);
    }

    let mut dynstr = vec![0u8];
    let mut str_offs = Vec::with_capacity(layout.len());
    for &(name, _, _) in &layout {
        str_offs.push(dynstr.len());
        dynstr.extend_from_slice(name.as_bytes());
        dynstr.push(0);
    }

    let nsyms = 1 + layout.len();
    let mut dynsym = vec![0u8; nsyms * 24];
    for (idx, &(_, vaddr, size)) in layout.iter().enumerate() {
        let base = (idx + 1) * 24;
        write_u32_le(&mut dynsym, base, str_offs[idx] as u32)?;
        dynsym[base + 4] = 0x12; // STB_GLOBAL | STT_FUNC
        dynsym[base + 5] = 0;
        write_u16_le(&mut dynsym, base + 6, 1)?;
        write_u64_le(&mut dynsym, base + 8, vaddr as u64)?;
        write_u64_le(&mut dynsym, base + 16, size as u64)?;
    }

    let nbucket: usize = 5;
    let mut buckets = vec![0u32; nbucket];
    let mut chains = vec![0u32; nsyms];
    for (idx, &(name, _, _)) in layout.iter().enumerate() {
        let b = (sysv_hash(name.as_bytes()) as usize) % nbucket;
        chains[idx + 1] = buckets[b];
        buckets[b] = (idx + 1) as u32;
    }

    let mut hash_buf = Vec::with_capacity((2 + nbucket + nsyms) * 4);
    hash_buf.extend_from_slice(&(nbucket as u32).to_le_bytes());
    hash_buf.extend_from_slice(&(nsyms as u32).to_le_bytes());
    for v in buckets.iter().chain(chains.iter()) {
        hash_buf.extend_from_slice(&v.to_le_bytes());
    }

    let phoff = ELF64_EHDR_SIZE;
    let hash_off = align_up(phoff + 4 * ELF64_PHENTSIZE, 8);
    let dynsym_off = align_up(hash_off + hash_buf.len(), 8);
    let dynstr_off = align_up(dynsym_off + dynsym.len(), 8);
    let dynamic_off = align_up(dynstr_off + dynstr.len(), 8);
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
    if ro_sz > COMPACT_TEXT_FOFF {
        return Err(format!(
            "RO segment ({ro_sz} B) exceeds COMPACT_TEXT_FOFF ({COMPACT_TEXT_FOFF})"
        ));
    }

    let mut img = vec![0u8; COMPACT_TEXT_FOFF + text.len()];
    copy_slice(&mut img, 0, ELF_MAGIC)?;
    img[4] = ELFCLASS64;
    img[5] = ELFDATA2LSB;
    img[6] = EV_CURRENT;
    write_u16_le(&mut img, 16, ET_DYN)?;
    write_u16_le(&mut img, 18, EM_X86_64)?;
    write_u32_le(&mut img, 20, u32::from(EV_CURRENT))?;
    write_u64_le(&mut img, 32, phoff as u64)?;
    write_u16_le(&mut img, 52, ELF64_EHDR_SIZE as u16)?;
    write_u16_le(&mut img, 54, ELF64_PHENTSIZE as u16)?;
    write_u16_le(&mut img, 56, 4)?;

    let phdrs: [(u32, u32, u64, u64, u64, u64); 4] = [
        (1, PF_R, 0, 0, ro_sz as u64, 0x1000),
        (
            1,
            PF_R | PF_X,
            COMPACT_TEXT_FOFF as u64,
            COMPACT_TEXT_VADDR as u64,
            text.len() as u64,
            0x1000,
        ),
        (2, PF_R, dynamic_off as u64, dynamic_off as u64, dyn_sz as u64, 8),
        (0x6474_E551, PF_R | PF_W, 0, 0, 0, 16),
    ];
    for (idx, &(p_type, p_flags, p_off, p_va, p_sz, p_align)) in phdrs.iter().enumerate() {
        let b = phoff + idx * ELF64_PHENTSIZE;
        write_u32_le(&mut img, b, p_type)?;
        write_u32_le(&mut img, b + 4, p_flags)?;
        write_u64_le(&mut img, b + 8, p_off)?;
        write_u64_le(&mut img, b + 16, p_va)?;
        write_u64_le(&mut img, b + 24, p_va)?;
        write_u64_le(&mut img, b + 32, p_sz)?;
        write_u64_le(&mut img, b + 40, p_sz)?;
        write_u64_le(&mut img, b + 48, p_align)?;
    }

    copy_slice(&mut img, hash_off, &hash_buf)?;
    copy_slice(&mut img, dynsym_off, &dynsym)?;
    copy_slice(&mut img, dynstr_off, &dynstr)?;
    for (idx, &(tag, val)) in dyn_entries.iter().enumerate() {
        let p = dynamic_off + idx * 16;
        write_i64_le(&mut img, p, tag)?;
        write_u64_le(&mut img, p + 8, val)?;
    }
    copy_slice(&mut img, COMPACT_TEXT_FOFF, &text)?;
    Ok((img, text))
}

fn make_symtab_entry(
    name: &str,
    offset: u32,
    size: u32,
    stack: u32,
    isa: &str,
) -> Result<Vec<u8>, String> {
    let mut e = vec![0u8; NPKG_SYMTAB_ENTRY_SIZE];
    copy_slice(&mut e, 0, name.as_bytes())?;
    write_u32_le(&mut e, 64, offset)?;
    write_u32_le(&mut e, 68, size)?;
    write_u32_le(&mut e, 72, stack)?;
    write_u32_le(&mut e, 76, 0)?;
    copy_slice(&mut e, 80, isa.as_bytes())?;
    Ok(e)
}

fn build_nfat_payload(slices: &[(u32, &[u8])]) -> Result<Vec<u8>, String> {
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut out = vec![0u8; dir_end];
    copy_slice(&mut out, 0, &NFAT_PAYLOAD_MAGIC)?;
    write_u32_le(&mut out, 8, slices.len() as u32)?;
    write_u32_le(&mut out, 12, 0)?;
    for (idx, &(wire_id, data)) in slices.iter().enumerate() {
        let off = align_up(out.len(), 16);
        out.resize(off, 0);
        out.extend_from_slice(data);
        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        write_u32_le(&mut out, rec, wire_id)?;
        write_u32_le(&mut out, rec + 4, 0)?;
        write_u64_le(&mut out, rec + 8, off as u64)?;
        write_u64_le(&mut out, rec + 16, data.len() as u64)?;
        write_u64_le(&mut out, rec + 24, 0)?;
        copy_slice(&mut out, rec + 32, &b3(data))?;
    }
    Ok(out)
}

struct NpkgContainerSpec<'a> {
    magic: &'a [u8; 8],
    version: u32,
    extra_flags: u32,
    spec_id: &'a [u8; 32],
    contract_id: &'a [u8; 32],
    abi_id: &'a [u8; 32],
    sym_entries: &'a [Vec<u8>],
    metadata: &'a [u8],
    exec_text: &'a [u8],
    payload: &'a [u8],
    witness: &'a [u8],
}

fn build_npkg_container(spec: &NpkgContainerSpec<'_>) -> Result<(Vec<u8>, ContainerOffsets), String> {
    let NpkgContainerSpec {
        magic,
        version,
        extra_flags,
        spec_id,
        contract_id,
        abi_id,
        sym_entries,
        metadata,
        exec_text,
        payload,
        witness,
    } = *spec;
    let mut symtab = Vec::with_capacity(sym_entries.len() * NPKG_SYMTAB_ENTRY_SIZE);
    for entry in sym_entries {
        symtab.extend_from_slice(entry);
    }

    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len();
    out.extend_from_slice(&symtab);

    let metadata_off = align_up(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(metadata);

    let exec_text_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(exec_text_off, 0);
    out.extend_from_slice(exec_text);

    let payload_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(payload_off, 0);
    out.extend_from_slice(payload);

    let witness_off = if !witness.is_empty() {
        let w_off = align_up(out.len(), 8);
        out.resize(w_off, 0);
        out.extend_from_slice(witness);
        w_off
    } else {
        0
    };

    let flags = NPKG_FLAG_HAS_EXEC_TEXT
        | NPKG_FLAG_ELF_DYN
        | extra_flags
        | if witness.is_empty() {
            0
        } else {
            NPKG_FLAG_HAS_WITNESS
        };

    let payload_b3 = b3(payload);
    let symtab_b3 = b3(&symtab);
    let meta_b3 = b3(metadata);
    let exec_b3 = b3(exec_text);
    let witness_b3 = b3(witness);
    let empty_b3 = b3(b"");

    copy_slice(&mut out, 0, magic)?;
    write_u32_le(&mut out, 8, version)?;
    write_u32_le(&mut out, 12, flags)?;
    copy_slice(&mut out, 16, spec_id)?;
    copy_slice(&mut out, 48, contract_id)?;
    copy_slice(&mut out, 80, abi_id)?;
    copy_slice(&mut out, 112, &payload_b3)?;

    write_u64_le(&mut out, 144, symtab_off as u64)?;
    write_u32_le(&mut out, 152, sym_entries.len() as u32)?;
    write_u32_le(&mut out, 156, NPKG_SYMTAB_ENTRY_SIZE as u32)?;
    write_u64_le(&mut out, 160, metadata_off as u64)?;
    write_u64_le(&mut out, 168, metadata.len() as u64)?;
    write_u64_le(&mut out, 176, payload_off as u64)?;
    write_u64_le(&mut out, 184, payload.len() as u64)?;
    write_u64_le(&mut out, 192, exec_text_off as u64)?;
    write_u64_le(&mut out, 200, exec_text.len() as u64)?;
    write_u64_le(&mut out, 208, witness_off as u64)?;
    write_u64_le(&mut out, 216, witness.len() as u64)?;
    write_u64_le(&mut out, 224, 0)?;
    write_u64_le(&mut out, 232, 0)?;
    let total_len = out.len();
    write_u64_le(&mut out, 240, total_len as u64)?;
    write_u64_le(&mut out, 248, 0)?;

    copy_slice(&mut out, 256, &symtab_b3)?;
    copy_slice(&mut out, 288, &meta_b3)?;
    copy_slice(&mut out, 320, &payload_b3)?;
    copy_slice(&mut out, 352, &exec_b3)?;
    copy_slice(&mut out, 384, &witness_b3)?;
    copy_slice(&mut out, 416, &empty_b3)?;
    let hdr_b3 = b3(&out[..NPKG_HEADER_HASH_COVERED]);
    copy_slice(&mut out, 480, &hdr_b3)?;

    Ok((
        out,
        ContainerOffsets {
            exec_text_off,
            payload_off,
            total_len,
        },
    ))
}

fn push_len_prefixed_nul(buf: &mut Vec<u8>, s: &str) {
    let bytes = s.as_bytes();
    buf.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    buf.extend_from_slice(bytes);
    buf.push(0);
}

fn compute_release_receipt_blake3(receipt: &ReleaseReceiptDoc) -> String {
    let mut buf = Vec::new();
    buf.extend_from_slice(RELEASE_RECEIPT_DIGEST_DOMAIN.as_bytes());
    buf.push(0);
    for field in [
        receipt.schema.as_str(),
        receipt.subject_kind.as_str(),
        receipt.trust_model.as_str(),
        receipt.artifact_blake3.as_str(),
        receipt.claim_id.as_str(),
        receipt.source_closure_blake3.as_str(),
        receipt.base_closure_blake3.as_str(),
        receipt.export_blake3.as_str(),
        receipt.lean_binary_sha256.as_str(),
        receipt.libleanshared_sha256.as_str(),
        receipt.leanexport_sha256.as_str(),
        receipt.nanoda_sha256.as_str(),
        receipt.con_ron_sha256.as_str(),
        receipt.leanchecker_paranoid_sha256.as_str(),
    ] {
        push_len_prefixed_nul(&mut buf, field);
    }
    buf.extend_from_slice(&receipt.nanoda_stack_size_bytes.to_le_bytes());
    buf.extend_from_slice(&receipt.con_ron_declarations_checked.to_le_bytes());
    buf.extend_from_slice(&(receipt.axioms.len() as u64).to_le_bytes());
    for ax in &receipt.axioms {
        push_len_prefixed_nul(&mut buf, ax);
    }
    blake3_hex(&buf)
}

fn compute_symbol_receipt_bundle_blake3(
    schema: &str,
    spec_id: &str,
    contract_id: &str,
    abi_id: &str,
    so_blake3: &str,
    entries: &[SymbolReceiptEntryDoc],
) -> String {
    let mut indices: Vec<usize> = (0..entries.len()).collect();
    indices.sort_by(|&a, &b| entries[a].symbol_name.cmp(&entries[b].symbol_name));

    let mut buf = Vec::new();
    buf.extend_from_slice(SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN.as_bytes());
    buf.push(0);
    for field in [schema, spec_id, contract_id, abi_id, so_blake3] {
        push_len_prefixed_nul(&mut buf, field);
    }
    buf.extend_from_slice(&(indices.len() as u64).to_le_bytes());
    for idx in indices {
        let item = &entries[idx];
        let sig = item.lms_receipt_signature_hex.as_deref().unwrap_or("");
        for field in [
            item.symbol_name.as_str(),
            item.spec_id.as_str(),
            item.abi_id.as_str(),
            item.artifact_blake3.as_str(),
            item.stmt_blake3.as_str(),
            item.claim_id.as_str(),
            item.release_receipt_blake3.as_str(),
            sig,
        ] {
            push_len_prefixed_nul(&mut buf, field);
        }
        buf.push(u8::from(item.independent_kernel_verified));
    }
    blake3_hex(&buf)
}

fn build_symbol_receipt_bundle(
    bins: &ToolchainBinaries,
    pkg_spec_hex: &str,
    contract_hex: &str,
    abi_hex: &str,
    so_hex: &str,
    symbol_name: &str,
    symbol_code: &[u8],
) -> Result<(Vec<u8>, String), String> {
    let art_hex = blake3_hex(symbol_code);
    let claim_hex = blake3_hex(format!("conformance-v1:claim:{symbol_name}").as_bytes());
    let mut receipt = ReleaseReceiptDoc {
        schema: RELEASE_RECEIPT_SCHEMA.to_string(),
        subject_kind: "store_world".to_string(),
        trust_model: RELEASE_TRUST_MODEL.to_string(),
        artifact_blake3: art_hex.clone(),
        claim_id: claim_hex.clone(),
        source_closure_blake3: blake3_hex(b"conformance-v1:source-closure"),
        base_closure_blake3: blake3_hex(b"conformance-v1:base-closure"),
        export_blake3: blake3_hex(b"conformance-v1:export"),
        lean_binary_sha256: bins.lean.sha256.clone(),
        libleanshared_sha256: bins.libleanshared.sha256.clone(),
        leanexport_sha256: bins.leanexport.sha256.clone(),
        nanoda_sha256: bins.nanoda_bin.sha256.clone(),
        nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        con_ron_sha256: bins.con_ron.sha256.clone(),
        con_ron_declarations_checked: 1,
        leanchecker_paranoid_sha256: bins.leanchecker_paranoid.sha256.clone(),
        axioms: Vec::new(),
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = compute_release_receipt_blake3(&receipt);
    let receipt_b3 = receipt.receipt_blake3.clone();
    let entry = SymbolReceiptEntryDoc {
        symbol_name: symbol_name.to_string(),
        spec_id: pkg_spec_hex.to_string(),
        abi_id: abi_hex.to_string(),
        artifact_blake3: art_hex,
        stmt_blake3: blake3_hex(b"conformance-v1:stmt"),
        claim_id: claim_hex,
        independent_kernel_verified: true,
        release_receipt_blake3: receipt_b3,
        release_receipt: receipt,
        lms_receipt_signature_hex: None,
    };
    let entries = vec![entry];
    let bundle_b3 = compute_symbol_receipt_bundle_blake3(
        SYMBOL_RECEIPT_BUNDLE_SCHEMA,
        pkg_spec_hex,
        contract_hex,
        abi_hex,
        so_hex,
        &entries,
    );
    let bundle = SymbolReceiptBundleDoc {
        schema: SYMBOL_RECEIPT_BUNDLE_SCHEMA.to_string(),
        spec_id: pkg_spec_hex.to_string(),
        contract_id: contract_hex.to_string(),
        abi_id: abi_hex.to_string(),
        so_blake3: so_hex.to_string(),
        bundle_blake3: bundle_b3.clone(),
        signature_kind: "none".to_string(),
        lms_signature_hex: String::new(),
        symbols: entries,
    };
    let raw = serde_json::to_string(&bundle)
        .map_err(|e| format!("failed to serialize symbol receipt bundle: {e}"))?;
    Ok((raw.into_bytes(), bundle_b3))
}

fn to_pretty_json<T: Serialize>(value: &T) -> Result<String, String> {
    let mut s =
        serde_json::to_string_pretty(value).map_err(|e| format!("JSON serialize failed: {e}"))?;
    s.push('\n');
    Ok(s)
}

fn to_compact_json<T: Serialize>(value: &T) -> Result<String, String> {
    serde_json::to_string(value).map_err(|e| format!("compact JSON serialize failed: {e}"))
}

/// Generate the entire `.npkg` conformance suite v1 deterministically in memory.
pub fn generate_suite(repo: &Path) -> Result<GeneratedNpkgSuite, String> {
    let pins_path = repo.join("pins").join("verifier-toolchain.json");
    let pins_raw = fs::read_to_string(&pins_path)
        .map_err(|e| format!("failed to read {}: {e}", pins_path.display()))?;
    let toolchain_pins: ToolchainPinsFile = serde_json::from_str(&pins_raw)
        .map_err(|e| format!("failed to parse {}: {e}", pins_path.display()))?;

    // Real SysV x86_64 and AAPCS64 machine bytes
    let x86_add: &[u8] = &[0x89, 0xF8, 0x01, 0xF0, 0xC3]; // mov eax, edi; add eax, esi; ret
    let x86_sub: &[u8] = &[0x89, 0xF8, 0x29, 0xF0, 0xC3]; // mov eax, edi; sub eax, esi; ret
    let arm_add: &[u8] = &[0x00, 0x00, 0x01, 0x0B, 0xC0, 0x03, 0x5F, 0xD6]; // add w0, w0, w1; ret

    // ------------------------------------------------------------------
    // Fixture 1: v1_single_isa.npkg (2 symbols, real ET_DYN ELF64, no witness)
    // ------------------------------------------------------------------
    let v1_spec = b3(b"noble-conformance-v1/single-isa/spec");
    let v1_contract = b3(b"noble-conformance-v1/single-isa/contract");
    let v1_abi = b3(b"noble-conformance-v1/single-isa/abi");
    let v1_spec_hex = hex_encode(&v1_spec);
    let v1_contract_hex = hex_encode(&v1_contract);
    let v1_abi_hex = hex_encode(&v1_abi);

    let (v1_so, v1_text) =
        build_compact_et_dyn(&[("noble_add_u32", x86_add), ("noble_sub_u32", x86_sub)])?;
    let v1_syms = vec![
        make_symtab_entry("noble_add_u32", 0, x86_add.len() as u32, 0, "x86_64-baseline")?,
        make_symtab_entry(
            "noble_sub_u32",
            x86_add.len() as u32,
            x86_sub.len() as u32,
            0,
            "x86_64-baseline",
        )?,
    ];
    let v1_meta_str = to_compact_json(&NpkgMetadataV1 {
        schema: "npkg-metadata/v1".to_string(),
        package_name: "libnoble_conformance_v1.so".to_string(),
        spec_id: v1_spec_hex.clone(),
        contract_id: v1_contract_hex.clone(),
        abi_id: v1_abi_hex.clone(),
        text_vaddr: COMPACT_TEXT_VADDR,
    })?;
    let v1_meta = v1_meta_str.as_bytes();
    let (v1_bytes, v1_offs) = build_npkg_container(&NpkgContainerSpec {
        magic: &NPKG_MAGIC,
        version: NPKG_VERSION,
        extra_flags: 0,
        spec_id: &v1_spec,
        contract_id: &v1_contract,
        abi_id: &v1_abi,
        sym_entries: &v1_syms,
        metadata: v1_meta,
        exec_text: &v1_text,
        payload: &v1_so,
        witness: b"",
    })?;

    // ------------------------------------------------------------------
    // Fixture 2: v2_fat_multi_isa.npkg (NFAT x86_64-baseline + aarch64-neon)
    // ------------------------------------------------------------------
    let v2_spec = b3(b"noble-conformance-v1/fat-multi-isa/spec");
    let v2_contract = b3(b"noble-conformance-v1/fat-multi-isa/contract");
    let v2_abi = b3(b"noble-conformance-v1/fat-multi-isa/abi");
    let v2_spec_hex = hex_encode(&v2_spec);
    let v2_contract_hex = hex_encode(&v2_contract);
    let v2_abi_hex = hex_encode(&v2_abi);

    let mut v2_exec_bytes = vec![0u8; 16 + arm_add.len()];
    copy_slice(&mut v2_exec_bytes, 0, x86_add)?;
    copy_slice(&mut v2_exec_bytes, 16, arm_add)?;
    let v2_syms = vec![
        make_symtab_entry("noble_add_u32", 0, x86_add.len() as u32, 0, "x86_64-baseline")?,
        make_symtab_entry("noble_add_u32", 16, arm_add.len() as u32, 0, "aarch64-neon")?,
    ];
    let (v2_x86_so, _) = build_compact_et_dyn(&[("noble_add_u32", x86_add)])?;
    let v2_nfat = build_nfat_payload(&[(3, &v2_x86_so), (4, arm_add)])?;
    let v2_meta_str = to_compact_json(&NpkgFatMetadataV1 {
        schema: "npkg-fat-metadata/v1".to_string(),
        package_name: "libnoble_conformance_fat.npkg".to_string(),
        spec_id: v2_spec_hex.clone(),
        contract_id: v2_contract_hex.clone(),
        abi_id: v2_abi_hex.clone(),
    })?;
    let (v2_bytes, v2_offs) = build_npkg_container(&NpkgContainerSpec {
        magic: &NPKG_MAGIC_V2,
        version: NPKG_VERSION_V2,
        extra_flags: NPKG_FLAG_FAT_MULTI_ISA,
        spec_id: &v2_spec,
        contract_id: &v2_contract,
        abi_id: &v2_abi,
        sym_entries: &v2_syms,
        metadata: v2_meta_str.as_bytes(),
        exec_text: &v2_exec_bytes,
        payload: &v2_nfat,
        witness: b"",
    })?;

    // ------------------------------------------------------------------
    // Fixture 3: v1_with_witness.npkg (1 symbol + symbol-receipt-bundle/v1)
    // ------------------------------------------------------------------
    let vw_spec = b3(b"noble-conformance-v1/v1-witness/spec");
    let vw_contract = b3(b"noble-conformance-v1/v1-witness/contract");
    let vw_abi = b3(b"noble-conformance-v1/v1-witness/abi");
    let vw_spec_hex = hex_encode(&vw_spec);
    let vw_contract_hex = hex_encode(&vw_contract);
    let vw_abi_hex = hex_encode(&vw_abi);

    let (vw_so, vw_text) = build_compact_et_dyn(&[("noble_add_u32", x86_add)])?;
    let (vw_witness, vw_bundle_b3) = build_symbol_receipt_bundle(
        &toolchain_pins.binaries,
        &vw_spec_hex,
        &vw_contract_hex,
        &vw_abi_hex,
        &blake3_hex(&vw_so),
        "noble_add_u32",
        x86_add,
    )?;
    let vw_raw_witness_b3 = blake3_hex(&vw_witness);
    if vw_bundle_b3 == vw_raw_witness_b3 {
        return Err("vw_bundle_b3 must differ from raw witness blake3".to_string());
    }
    let vw_syms = vec![make_symtab_entry(
        "noble_add_u32",
        0,
        x86_add.len() as u32,
        0,
        "x86_64-baseline",
    )?];
    let vw_meta_str = to_compact_json(&NpkgMetadataV1 {
        schema: "npkg-metadata/v1".to_string(),
        package_name: "libnoble_conformance_witness.so".to_string(),
        spec_id: vw_spec_hex.clone(),
        contract_id: vw_contract_hex.clone(),
        abi_id: vw_abi_hex.clone(),
        text_vaddr: COMPACT_TEXT_VADDR,
    })?;
    let (vw_bytes, vw_offs) = build_npkg_container(&NpkgContainerSpec {
        magic: &NPKG_MAGIC,
        version: NPKG_VERSION,
        extra_flags: 0,
        spec_id: &vw_spec,
        contract_id: &vw_contract,
        abi_id: &vw_abi,
        sym_entries: &vw_syms,
        metadata: vw_meta_str.as_bytes(),
        exec_text: &vw_text,
        payload: &vw_so,
        witness: &vw_witness,
    })?;

    // Self-check every generated fixture against `#![no_std]` noble-verify-core.
    verify_npkg_structural_bytes(&v1_bytes)
        .map_err(|e| format!("v1_single_isa failed structural verify: {e}"))?;
    verify_npkg_container_bytes(
        &v1_bytes,
        &NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: v1_spec,
            expected_exec_text_blake3: b3(&v1_text),
            expected_artifact_blake3: Some(b3(&v1_so)),
        },
    )
    .map_err(|e| format!("v1_single_isa failed keyless pin verify: {e}"))?;

    verify_npkg_structural_bytes(&v2_bytes)
        .map_err(|e| format!("v2_fat_multi_isa failed structural verify: {e}"))?;
    verify_npkg_container_bytes(
        &v2_bytes,
        &NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: v2_spec,
            expected_exec_text_blake3: b3(&v2_exec_bytes),
            expected_artifact_blake3: Some(b3(&v2_nfat)),
        },
    )
    .map_err(|e| format!("v2_fat_multi_isa failed keyless pin verify: {e}"))?;

    verify_npkg_structural_bytes(&vw_bytes)
        .map_err(|e| format!("v1_with_witness failed structural verify: {e}"))?;
    verify_npkg_container_bytes(
        &vw_bytes,
        &NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: vw_spec,
            expected_exec_text_blake3: b3(&vw_text),
            expected_artifact_blake3: Some(b3(&vw_so)),
        },
    )
    .map_err(|e| format!("v1_with_witness failed keyless pin verify: {e}"))?;

    let total_fixture_bytes = v1_bytes.len() + v2_bytes.len() + vw_bytes.len();
    if total_fixture_bytes >= MAX_TOTAL_FIXTURE_BYTES {
        return Err(format!(
            "fixtures exceed 32 KiB budget: {total_fixture_bytes} B >= {MAX_TOTAL_FIXTURE_BYTES} B"
        ));
    }

    let fixtures = vec![
        ("v1_single_isa.npkg".to_string(), v1_bytes),
        ("v2_fat_multi_isa.npkg".to_string(), v2_bytes.clone()),
        ("v1_with_witness.npkg".to_string(), vw_bytes),
    ];

    // ------------------------------------------------------------------
    // Manifests (16)
    // ------------------------------------------------------------------
    let x86_add_b3 = blake3_hex(x86_add);
    let x86_sub_b3 = blake3_hex(x86_sub);
    let arm_add_b3 = blake3_hex(arm_add);

    let manifests = vec![
        (
            "v1_single_isa_valid.json".to_string(),
            to_pretty_json(&PinnedManifestV2 {
                schema: "noble-pinned-spec-manifest/v2",
                witness: Some("none"),
                symbol_receipts_blake3: None,
                abi_id: v1_abi_hex.clone(),
                contract_id: v1_contract_hex.clone(),
                symbols: OrderedMap(vec![
                    (
                        "noble_add_u32".to_string(),
                        ManifestSymbolPin {
                            spec_id: None,
                            artifact_blake3: x86_add_b3.clone(),
                            exec_offset: 0,
                        },
                    ),
                    (
                        "noble_sub_u32".to_string(),
                        ManifestSymbolPin {
                            spec_id: None,
                            artifact_blake3: x86_sub_b3.clone(),
                            exec_offset: x86_add.len(),
                        },
                    ),
                ]),
            })?,
        ),
        (
            "v2_fat_x86_64_valid.json".to_string(),
            to_pretty_json(&PinnedManifestV2 {
                schema: "noble-pinned-spec-manifest/v2",
                witness: Some("none"),
                symbol_receipts_blake3: None,
                abi_id: v2_abi_hex.clone(),
                contract_id: v2_contract_hex.clone(),
                symbols: OrderedMap(vec![(
                    "noble_add_u32".to_string(),
                    ManifestSymbolPin {
                        spec_id: None,
                        artifact_blake3: x86_add_b3.clone(),
                        exec_offset: 0,
                    },
                )]),
            })?,
        ),
        (
            "v2_fat_aarch64_valid.json".to_string(),
            to_pretty_json(&PinnedManifestV2 {
                schema: "noble-pinned-spec-manifest/v2",
                witness: Some("none"),
                symbol_receipts_blake3: None,
                abi_id: v2_abi_hex.clone(),
                contract_id: v2_contract_hex.clone(),
                symbols: OrderedMap(vec![(
                    "noble_add_u32".to_string(),
                    ManifestSymbolPin {
                        spec_id: None,
                        artifact_blake3: arm_add_b3.clone(),
                        exec_offset: 16,
                    },
                )]),
            })?,
        ),
        (
            "v1_witness_default_valid.json".to_string(),
            to_pretty_json(&PinnedManifestV2 {
                schema: "noble-pinned-spec-manifest/v2",
                witness: None,
                symbol_receipts_blake3: None,
                abi_id: vw_abi_hex.clone(),
                contract_id: vw_contract_hex.clone(),
                symbols: OrderedMap(vec![(
                    "noble_add_u32".to_string(),
                    ManifestSymbolPin {
                        spec_id: Some(vw_spec_hex.clone()),
                        artifact_blake3: x86_add_b3.clone(),
                        exec_offset: 0,
                    },
                )]),
            })?,
        ),
        (
            "v1_symbol_receipts_bundle_digest.json".to_string(),
            to_pretty_json(&PinnedManifestV2 {
                schema: "noble-pinned-spec-manifest/v2",
                witness: Some("symbol_receipts"),
                symbol_receipts_blake3: Some(vw_bundle_b3),
                abi_id: vw_abi_hex.clone(),
                contract_id: vw_contract_hex.clone(),
                symbols: OrderedMap(vec![(
                    "noble_add_u32".to_string(),
                    ManifestSymbolPin {
                        spec_id: Some(vw_spec_hex.clone()),
                        artifact_blake3: x86_add_b3.clone(),
                        exec_offset: 0,
                    },
                )]),
            })?,
        ),
        (
            "v1_symbol_receipts_raw_digest.json".to_string(),
            to_pretty_json(&PinnedManifestV2 {
                schema: "noble-pinned-spec-manifest/v2",
                witness: Some("symbol_receipts"),
                symbol_receipts_blake3: Some(vw_raw_witness_b3),
                abi_id: vw_abi_hex.clone(),
                contract_id: vw_contract_hex.clone(),
                symbols: OrderedMap(vec![(
                    "noble_add_u32".to_string(),
                    ManifestSymbolPin {
                        spec_id: Some(vw_spec_hex.clone()),
                        artifact_blake3: x86_add_b3.clone(),
                        exec_offset: 0,
                    },
                )]),
            })?,
        ),
        (
            "neg_v1_spec_only.json".to_string(),
            to_pretty_json(&PinnedManifestV1 {
                schema: "noble-pinned-spec-manifest/v1",
                symbols: OrderedMap(vec![
                    ("noble_add_u32".to_string(), v1_spec_hex.clone()),
                    ("noble_sub_u32".to_string(), v1_spec_hex.clone()),
                ]),
            })?,
        ),
        (
            "neg_missing_symbol.json".to_string(),
            to_pretty_json(&PinnedManifestV2 {
                schema: "noble-pinned-spec-manifest/v2",
                witness: Some("none"),
                symbol_receipts_blake3: None,
                abi_id: v1_abi_hex.clone(),
                contract_id: v1_contract_hex.clone(),
                symbols: OrderedMap(vec![
                    (
                        "noble_add_u32".to_string(),
                        ManifestSymbolPin {
                            spec_id: None,
                            artifact_blake3: x86_add_b3.clone(),
                            exec_offset: 0,
                        },
                    ),
                    (
                        "noble_sub_u32".to_string(),
                        ManifestSymbolPin {
                            spec_id: None,
                            artifact_blake3: x86_sub_b3.clone(),
                            exec_offset: x86_add.len(),
                        },
                    ),
                    (
                        "noble_missing_fn".to_string(),
                        ManifestSymbolPin {
                            spec_id: None,
                            artifact_blake3: x86_add_b3.clone(),
                            exec_offset: 0,
                        },
                    ),
                ]),
            })?,
        ),
        (
            "neg_extra_unpinned_symbol.json".to_string(),
            to_pretty_json(&PinnedManifestV2 {
                schema: "noble-pinned-spec-manifest/v2",
                witness: Some("none"),
                symbol_receipts_blake3: None,
                abi_id: v1_abi_hex.clone(),
                contract_id: v1_contract_hex.clone(),
                symbols: OrderedMap(vec![(
                    "noble_add_u32".to_string(),
                    ManifestSymbolPin {
                        spec_id: None,
                        artifact_blake3: x86_add_b3.clone(),
                        exec_offset: 0,
                    },
                )]),
            })?,
        ),
        (
            "neg_wrong_exec_offset.json".to_string(),
            to_pretty_json(&PinnedManifestV2 {
                schema: "noble-pinned-spec-manifest/v2",
                witness: Some("none"),
                symbol_receipts_blake3: None,
                abi_id: v1_abi_hex.clone(),
                contract_id: v1_contract_hex.clone(),
                symbols: OrderedMap(vec![
                    (
                        "noble_add_u32".to_string(),
                        ManifestSymbolPin {
                            spec_id: None,
                            artifact_blake3: x86_add_b3.clone(),
                            exec_offset: 0,
                        },
                    ),
                    (
                        "noble_sub_u32".to_string(),
                        ManifestSymbolPin {
                            spec_id: None,
                            artifact_blake3: x86_sub_b3.clone(),
                            exec_offset: 16,
                        },
                    ),
                ]),
            })?,
        ),
        (
            "neg_wrong_artifact_blake3.json".to_string(),
            to_pretty_json(&PinnedManifestV2 {
                schema: "noble-pinned-spec-manifest/v2",
                witness: Some("none"),
                symbol_receipts_blake3: None,
                abi_id: v1_abi_hex.clone(),
                contract_id: v1_contract_hex.clone(),
                symbols: OrderedMap(vec![
                    (
                        "noble_add_u32".to_string(),
                        ManifestSymbolPin {
                            spec_id: None,
                            artifact_blake3: flip_first_hex_nibble(&x86_add_b3)?,
                            exec_offset: 0,
                        },
                    ),
                    (
                        "noble_sub_u32".to_string(),
                        ManifestSymbolPin {
                            spec_id: None,
                            artifact_blake3: x86_sub_b3.clone(),
                            exec_offset: x86_add.len(),
                        },
                    ),
                ]),
            })?,
        ),
        (
            "neg_wrong_spec_id.json".to_string(),
            to_pretty_json(&PinnedManifestV2 {
                schema: "noble-pinned-spec-manifest/v2",
                witness: None,
                symbol_receipts_blake3: None,
                abi_id: vw_abi_hex.clone(),
                contract_id: vw_contract_hex.clone(),
                symbols: OrderedMap(vec![(
                    "noble_add_u32".to_string(),
                    ManifestSymbolPin {
                        spec_id: Some(flip_first_hex_nibble(&vw_spec_hex)?),
                        artifact_blake3: x86_add_b3.clone(),
                        exec_offset: 0,
                    },
                )]),
            })?,
        ),
        (
            "neg_symbol_receipts_empty_witness.json".to_string(),
            to_pretty_json(&PinnedManifestV2 {
                schema: "noble-pinned-spec-manifest/v2",
                witness: Some("symbol_receipts"),
                symbol_receipts_blake3: Some(blake3_hex(b"expected-non-empty-receipts")),
                abi_id: v1_abi_hex.clone(),
                contract_id: v1_contract_hex.clone(),
                symbols: OrderedMap(vec![
                    (
                        "noble_add_u32".to_string(),
                        ManifestSymbolPin {
                            spec_id: Some(v1_spec_hex.clone()),
                            artifact_blake3: x86_add_b3.clone(),
                            exec_offset: 0,
                        },
                    ),
                    (
                        "noble_sub_u32".to_string(),
                        ManifestSymbolPin {
                            spec_id: Some(v1_spec_hex.clone()),
                            artifact_blake3: x86_sub_b3.clone(),
                            exec_offset: x86_add.len(),
                        },
                    ),
                ]),
            })?,
        ),
        (
            "neg_symbol_receipts_bad_digest.json".to_string(),
            to_pretty_json(&PinnedManifestV2 {
                schema: "noble-pinned-spec-manifest/v2",
                witness: Some("symbol_receipts"),
                symbol_receipts_blake3: Some("ff".repeat(32)),
                abi_id: vw_abi_hex.clone(),
                contract_id: vw_contract_hex.clone(),
                symbols: OrderedMap(vec![(
                    "noble_add_u32".to_string(),
                    ManifestSymbolPin {
                        spec_id: Some(vw_spec_hex.clone()),
                        artifact_blake3: x86_add_b3.clone(),
                        exec_offset: 0,
                    },
                )]),
            })?,
        ),
        (
            "neg_witness_none_with_nonempty_witness.json".to_string(),
            to_pretty_json(&PinnedManifestV2 {
                schema: "noble-pinned-spec-manifest/v2",
                witness: Some("none"),
                symbol_receipts_blake3: None,
                abi_id: vw_abi_hex.clone(),
                contract_id: vw_contract_hex.clone(),
                symbols: OrderedMap(vec![(
                    "noble_add_u32".to_string(),
                    ManifestSymbolPin {
                        spec_id: None,
                        artifact_blake3: x86_add_b3.clone(),
                        exec_offset: 0,
                    },
                )]),
            })?,
        ),
        (
            "neg_duplicate_key.json".to_string(),
            format!(
                "{{\"schema\":\"noble-pinned-spec-manifest/v2\",\"schema\":\"noble-pinned-spec-manifest/v2\",\
\"witness\":\"none\",\"symbols\":{{\"noble_add_u32\":{{\"artifact_blake3\":\"{x86_add_b3}\",\"exec_offset\":0}},\
\"noble_sub_u32\":{{\"artifact_blake3\":\"{x86_sub_b3}\",\"exec_offset\":5}}}}}}\n"
            ),
        ),
    ];

    // ------------------------------------------------------------------
    // Conformance Vectors (46: 5 positive + 41 negative)
    // ------------------------------------------------------------------
    let all_five = vec![
        "noble-verify-core",
        "noble-witness-check",
        "sdk-python",
        "sdk-bun",
        "sdk-go",
    ];
    let hosted_four = vec!["noble-witness-check", "sdk-python", "sdk-bun", "sdk-go"];

    let v1_pin = VerifyCorePin {
        spec_id: v1_spec_hex.clone(),
        exec_text_blake3: blake3_hex(&v1_text),
        artifact_blake3: blake3_hex(&v1_so),
    };
    let v2_pin = VerifyCorePin {
        spec_id: v2_spec_hex.clone(),
        exec_text_blake3: blake3_hex(&v2_exec_bytes),
        artifact_blake3: blake3_hex(&v2_nfat),
    };
    let vw_pin = VerifyCorePin {
        spec_id: vw_spec_hex.clone(),
        exec_text_blake3: blake3_hex(&vw_text),
        artifact_blake3: blake3_hex(&vw_so),
    };

    let dup_meta_json = format!(
        "{{\"schema\":\"npkg-metadata/v1\",\"schema\":\"npkg-metadata/v1\",\
\"spec_id\":\"{v1_spec_hex}\",\"contract_id\":\"{v1_contract_hex}\",\"abi_id\":\"{v1_abi_hex}\"}}"
    );
    if dup_meta_json.len() > v1_meta.len() {
        return Err("dup_meta_json must fit inside v1_meta".to_string());
    }

    let bad_id_meta_json = to_compact_json(&NpkgMetadataV1 {
        schema: "npkg-metadata/v1".to_string(),
        package_name: "libnoble_conformance_v1.so".to_string(),
        spec_id: flip_first_hex_nibble(&v1_spec_hex)?,
        contract_id: v1_contract_hex.clone(),
        abi_id: v1_abi_hex.clone(),
        text_vaddr: COMPACT_TEXT_VADDR,
    })?;
    if bad_id_meta_json.len() != v1_meta.len() {
        return Err("bad_id_meta_json must match v1_meta length".to_string());
    }

    let bad_contract_meta_json = to_compact_json(&NpkgMetadataV1 {
        schema: "npkg-metadata/v1".to_string(),
        package_name: "libnoble_conformance_v1.so".to_string(),
        spec_id: v1_spec_hex.clone(),
        contract_id: flip_first_hex_nibble(&v1_contract_hex)?,
        abi_id: v1_abi_hex.clone(),
        text_vaddr: COMPACT_TEXT_VADDR,
    })?;
    if bad_contract_meta_json.len() != v1_meta.len() {
        return Err("bad_contract_meta_json must match v1_meta length".to_string());
    }

    let bad_abi_meta_json = to_compact_json(&NpkgMetadataV1 {
        schema: "npkg-metadata/v1".to_string(),
        package_name: "libnoble_conformance_v1.so".to_string(),
        spec_id: v1_spec_hex.clone(),
        contract_id: v1_contract_hex.clone(),
        abi_id: flip_first_hex_nibble(&v1_abi_hex)?,
        text_vaddr: COMPACT_TEXT_VADDR,
    })?;
    if bad_abi_meta_json.len() != v1_meta.len() {
        return Err("bad_abi_meta_json must match v1_meta length".to_string());
    }

    // NFAT geometry for v2_fat_multi_isa.npkg mutations
    let nfat_dir_end = NFAT_PAYLOAD_HEADER_SIZE + 2 * NFAT_SLICE_RECORD_SIZE;
    let nfat_slice0_off = align_up(nfat_dir_end, 16);
    let nfat_slice0_end = nfat_slice0_off + v2_x86_so.len();
    let nfat_slice1_off = align_up(nfat_slice0_end, 16);
    if nfat_slice1_off <= nfat_slice0_end {
        return Err("v2_nfat must have inter-slice zero padding".to_string());
    }
    let nfat_inter_slice_pad_abs_off = v2_offs.payload_off + nfat_slice0_end;
    if v2_bytes.get(nfat_inter_slice_pad_abs_off).copied() != Some(0) {
        return Err("expected zero byte at nfat_inter_slice_pad_abs_off".to_string());
    }

    let overlap_slice_bytes = v2_nfat
        .get(nfat_slice0_off..nfat_slice0_off + 8)
        .ok_or_else(|| "v2_nfat slice 0 shorter than 8 bytes".to_string())?;
    let mut overlap_rec1_patch_bytes = Vec::with_capacity(56);
    overlap_rec1_patch_bytes.extend_from_slice(&(nfat_slice0_off as u64).to_le_bytes());
    overlap_rec1_patch_bytes.extend_from_slice(&(overlap_slice_bytes.len() as u64).to_le_bytes());
    overlap_rec1_patch_bytes.extend_from_slice(&0u64.to_le_bytes());
    overlap_rec1_patch_bytes.extend_from_slice(&b3(overlap_slice_bytes));
    let overlap_rec1_patch = hex_encode(&overlap_rec1_patch_bytes);

    let mut swapped_nfat_records = Vec::with_capacity(2 * NFAT_SLICE_RECORD_SIZE);
    swapped_nfat_records.extend_from_slice(
        &v2_nfat[NFAT_PAYLOAD_HEADER_SIZE + NFAT_SLICE_RECORD_SIZE
            ..NFAT_PAYLOAD_HEADER_SIZE + 2 * NFAT_SLICE_RECORD_SIZE],
    );
    swapped_nfat_records.extend_from_slice(
        &v2_nfat[NFAT_PAYLOAD_HEADER_SIZE..NFAT_PAYLOAD_HEADER_SIZE + NFAT_SLICE_RECORD_SIZE],
    );
    let swapped_nfat_records_hex = hex_encode(&swapped_nfat_records);

    let rec1_off_bytes: [u8; 8] = v2_nfat[NFAT_PAYLOAD_HEADER_SIZE + NFAT_SLICE_RECORD_SIZE + 8
        ..NFAT_PAYLOAD_HEADER_SIZE + NFAT_SLICE_RECORD_SIZE + 16]
        .try_into()
        .map_err(|_| "failed to read rec1 slice offset".to_string())?;
    let rec1_slice_off = u64::from_le_bytes(rec1_off_bytes);
    let mut unaligned_rec1_bytes = Vec::with_capacity(NFAT_SLICE_RECORD_SIZE);
    unaligned_rec1_bytes.extend_from_slice(&4u32.to_le_bytes());
    unaligned_rec1_bytes.extend_from_slice(&0u32.to_le_bytes());
    unaligned_rec1_bytes.extend_from_slice(&(rec1_slice_off + 4).to_le_bytes());
    unaligned_rec1_bytes.extend_from_slice(&4u64.to_le_bytes());
    unaligned_rec1_bytes.extend_from_slice(&0u64.to_le_bytes());
    unaligned_rec1_bytes.extend_from_slice(&b3(&arm_add[4..8]));
    let unaligned_rec1_hex = hex_encode(&unaligned_rec1_bytes);

    let vectors = vec![
        // --- Positive vectors (5) ---
        ConformanceVectorDoc {
            id: "pos_01_v1_single_isa_valid",
            category: "positive",
            description: "Valid v1 single-ISA .npkg (2 symbols, real ET_DYN ELF64) with exact v2 manifest pin (witness=none)",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/v1_single_isa_valid.json",
            target_isa: None,
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: Some(v1_pin.clone()),
            expected_accept: true,
            applicable_verifiers: all_five.clone(),
            expected_error_class: None,
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "pos_02_v2_fat_multi_isa_x86_64_valid",
            category: "positive",
            description: "Valid v2 multi-ISA fat .npkg (NFAT x86_64-baseline + aarch64-neon) selecting x86_64-baseline (5/5 verifiers agree)",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_x86_64_valid.json",
            target_isa: Some("x86_64-baseline"),
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: Some(v2_pin.clone()),
            expected_accept: true,
            applicable_verifiers: all_five.clone(),
            expected_error_class: None,
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "pos_03_v2_fat_multi_isa_aarch64_valid",
            category: "positive",
            description: "Valid v2 multi-ISA fat .npkg (NFAT x86_64-baseline + aarch64-neon) selecting aarch64-neon (5/5 verifiers agree)",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_aarch64_valid.json",
            target_isa: Some("aarch64-neon"),
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: Some(v2_pin.clone()),
            expected_accept: true,
            applicable_verifiers: all_five.clone(),
            expected_error_class: None,
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "pos_04_v1_witness_default_receipts_valid",
            category: "positive",
            description: "Valid v1 .npkg with non-empty noble-symbol-receipt-bundle/v1 witness under default v2 receipts policy (5/5 verifiers agree)",
            npkg_file: "fixtures/v1_with_witness.npkg",
            manifest_file: "manifests/v1_witness_default_valid.json",
            target_isa: None,
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: Some(vw_pin.clone()),
            expected_accept: true,
            applicable_verifiers: all_five.clone(),
            expected_error_class: None,
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "pos_05_v1_symbol_receipts_bundle_digest",
            category: "positive",
            description: "Valid v1 .npkg with witness=symbol_receipts pinning canonical structured bundle_blake3 (noble-symbol-receipt-bundle-digest/v1; 5/5 verifiers agree)",
            npkg_file: "fixtures/v1_with_witness.npkg",
            manifest_file: "manifests/v1_symbol_receipts_bundle_digest.json",
            target_isa: None,
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: Some(vw_pin.clone()),
            expected_accept: true,
            applicable_verifiers: all_five.clone(),
            expected_error_class: None,
            verifier_divergences: BTreeMap::new(),
        },
        // --- Adversarial fail-closed negative controls (41) ---
        ConformanceVectorDoc {
            id: "neg_01_flip_1bit_exec_text",
            category: "negative",
            description: "1-bit flip inside .text executable payload section",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/v1_single_isa_valid.json",
            target_isa: None,
            mutation: Some(NpkgMutation::XorByte {
                offset: v1_offs.exec_text_off,
                mask: 1,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: Some(v1_pin.clone()),
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("section_hash_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_02_flip_1bit_header",
            category: "negative",
            description: "1-bit flip inside 512-byte .npkg header (spec_id byte 20)",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/v1_single_isa_valid.json",
            target_isa: None,
            mutation: Some(NpkgMutation::XorByte {
                offset: 20,
                mask: 1,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: Some(v1_pin.clone()),
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("header_hash_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_03_flip_1bit_nfat_directory",
            category: "negative",
            description: "1-bit flip inside NFAT slice directory record (second ISA entry hash)",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_x86_64_valid.json",
            target_isa: Some("x86_64-baseline"),
            mutation: Some(NpkgMutation::XorByte {
                offset: v2_offs.payload_off
                    + NFAT_PAYLOAD_HEADER_SIZE
                    + NFAT_SLICE_RECORD_SIZE
                    + 32,
                mask: 1,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: Some(v2_pin.clone()),
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("section_hash_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_04_flip_1bit_nfat_second_isa_slice",
            category: "negative",
            description: "1-bit flip inside NFAT second ISA slice (aarch64-neon) with recomputed outer payload/header hashes -> inner NFAT slice BLAKE3 mismatch",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_x86_64_valid.json",
            target_isa: Some("x86_64-baseline"),
            mutation: Some(NpkgMutation::XorByteRehashOuterPayload {
                offset: v2_offs.total_len - 1,
                mask: 1,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: Some(v2_pin),
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("slice_hash_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_05_v1_spec_only_manifest_rejected",
            category: "negative",
            description: "Spec-only noble-pinned-spec-manifest/v1 MUST be rejected fail-closed",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/neg_v1_spec_only.json",
            target_isa: None,
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("v1_manifest_rejected"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_06_missing_required_symbol_in_npkg",
            category: "negative",
            description: "Manifest pins a required symbol (noble_missing_fn) absent from .npkg",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/neg_missing_symbol.json",
            target_isa: None,
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("symbol_bijection_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_07_extra_unpinned_symbol_in_npkg",
            category: "negative",
            description: ".npkg exports extra unpinned symbol (noble_sub_u32), violating symbol-set bijection",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/neg_extra_unpinned_symbol.json",
            target_isa: None,
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("symbol_bijection_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_08_wrong_exec_offset_in_manifest",
            category: "negative",
            description: "Manifest pins wrong exec_offset (16 instead of 5) for noble_sub_u32",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/neg_wrong_exec_offset.json",
            target_isa: None,
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("pin_offset_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_09_wrong_artifact_blake3_in_manifest",
            category: "negative",
            description: "Wrong artifact_blake3 pin (1 nibble flipped in manifest / keyless pin)",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/neg_wrong_artifact_blake3.json",
            target_isa: None,
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: Some(VerifyCorePin {
                spec_id: v1_spec_hex,
                exec_text_blake3: blake3_hex(&v1_text),
                artifact_blake3: flip_first_hex_nibble(&blake3_hex(&v1_so))?,
            }),
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("pin_artifact_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_10_wrong_spec_id_in_manifest",
            category: "negative",
            description: "Wrong spec_id pin (1 nibble flipped in manifest / keyless pin)",
            npkg_file: "fixtures/v1_with_witness.npkg",
            manifest_file: "manifests/neg_wrong_spec_id.json",
            target_isa: None,
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: Some(VerifyCorePin {
                spec_id: flip_first_hex_nibble(&vw_spec_hex)?,
                exec_text_blake3: blake3_hex(&vw_text),
                artifact_blake3: blake3_hex(&vw_so),
            }),
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("pin_spec_id_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_11_fat_npkg_without_target_isa",
            category: "negative",
            description: "Fat multi-ISA .npkg loaded without explicit target_isa",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_x86_64_valid.json",
            target_isa: None,
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("target_isa_required"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_12_fat_npkg_nonexistent_target_isa",
            category: "negative",
            description: "Wrong/nonexistent target_isa (wasm32) requested on x86_64+aarch64 fat .npkg -> E_NPKG_ISA_SLICE_NOT_FOUND",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_x86_64_valid.json",
            target_isa: Some("wasm32"),
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("isa_slice_not_found"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_13_unpinned_symbol_lookup_after_auth",
            category: "negative",
            description: "Unpinned symbol lookup attempt (unpinned_smuggled_fn) after authenticated load",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/v1_single_isa_valid.json",
            target_isa: None,
            mutation: None,
            post_auth_lookup_symbol: Some("unpinned_smuggled_fn"),
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("unpinned_symbol_lookup"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_14_symbol_receipts_empty_witness",
            category: "negative",
            description: "Manifest specifies witness=symbol_receipts against container with witness_len == 0",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/neg_symbol_receipts_empty_witness.json",
            target_isa: None,
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("witness_missing"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_15_symbol_receipts_tampered_witness_bytes",
            category: "negative",
            description: "1-bit flip inside container witness section bytes -> container section BLAKE3 mismatch",
            npkg_file: "fixtures/v1_with_witness.npkg",
            manifest_file: "manifests/v1_witness_default_valid.json",
            target_isa: None,
            mutation: Some(NpkgMutation::XorByte {
                offset: vw_offs.total_len - 2,
                mask: 1,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: Some(vw_pin),
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("section_hash_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_16_symbol_receipts_blake3_mismatch",
            category: "negative",
            description: "witness=symbol_receipts with mismatched symbol_receipts_blake3 pin against intact witness container",
            npkg_file: "fixtures/v1_with_witness.npkg",
            manifest_file: "manifests/neg_symbol_receipts_bad_digest.json",
            target_isa: None,
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("witness_hash_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_17_duplicate_json_key_in_manifest",
            category: "negative",
            description: "Duplicate JSON key (schema) in noble-pinned-spec-manifest/v2",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/neg_duplicate_key.json",
            target_isa: None,
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("duplicate_json_key"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_18_truncated_npkg_lt_512",
            category: "negative",
            description: "Truncated .npkg container (< 512-byte header: 256 bytes)",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/v1_single_isa_valid.json",
            target_isa: None,
            mutation: Some(NpkgMutation::Truncate { len: 256 }),
            post_auth_lookup_symbol: None,
            verify_core_pin: Some(v1_pin.clone()),
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("too_short"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_19_trailing_garbage_appended",
            category: "negative",
            description: "4 trailing garbage bytes (0xdeadbeef) appended after end of valid .npkg",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/v1_single_isa_valid.json",
            target_isa: None,
            mutation: Some(NpkgMutation::AppendHex {
                bytes_hex: "deadbeef".to_string(),
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: Some(v1_pin.clone()),
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("length_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_20_bad_magic_bytes",
            category: "negative",
            description: "Invalid .npkg header magic bytes (NOPE instead of NPKG)",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/v1_single_isa_valid.json",
            target_isa: None,
            mutation: Some(NpkgMutation::OverwriteHex {
                offset: 0,
                bytes_hex: "4e4f5045".to_string(),
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: Some(v1_pin.clone()),
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("bad_magic"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_21_zero_padding_gap_tamper",
            category: "negative",
            description: "1-bit flip in zero-padding gap immediately preceding exec_text (offset 4095)",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/v1_single_isa_valid.json",
            target_isa: None,
            mutation: Some(NpkgMutation::XorByte {
                offset: v1_offs.exec_text_off - 1,
                mask: 1,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: Some(v1_pin),
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("padding_tamper"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_22_symbol_receipts_raw_section_digest_rejected",
            category: "negative",
            description: "witness=symbol_receipts pinning raw BLAKE3(witness_bytes) instead of structured bundle_blake3 MUST be rejected fail-closed (D1 closed)",
            npkg_file: "fixtures/v1_with_witness.npkg",
            manifest_file: "manifests/v1_symbol_receipts_raw_digest.json",
            target_isa: None,
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("witness_hash_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_23_witness_none_rejects_nonempty_witness",
            category: "negative",
            description: "manifest witness=none against container carrying non-empty witness section MUST fail closed (D3 closed)",
            npkg_file: "fixtures/v1_with_witness.npkg",
            manifest_file: "manifests/neg_witness_none_with_nonempty_witness.json",
            target_isa: None,
            mutation: None,
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("unexpected_witness"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_24_metadata_duplicate_json_key_rejected",
            category: "negative",
            description: "Duplicate JSON key inside .npkg metadata section (with recomputed metadata/header BLAKE3) MUST fail closed (D3 closed)",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/v1_single_isa_valid.json",
            target_isa: None,
            mutation: Some(NpkgMutation::OverwriteMetadataRehash {
                metadata_json: dup_meta_json,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("duplicate_json_key"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_25_metadata_spec_id_mismatch_rejected",
            category: "negative",
            description: "Mismatched spec_id inside .npkg metadata JSON vs container header (with recomputed metadata/header BLAKE3) MUST fail closed (D3 closed)",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/v1_single_isa_valid.json",
            target_isa: None,
            mutation: Some(NpkgMutation::OverwriteMetadataRehash {
                metadata_json: bad_id_meta_json,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("metadata_id_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_26_metadata_missing_required_ids_rejected",
            category: "negative",
            description: "Missing spec_id/contract_id/abi_id inside .npkg metadata JSON (with recomputed metadata/header BLAKE3) MUST fail closed across all 4 hosted verifiers",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/v1_single_isa_valid.json",
            target_isa: None,
            mutation: Some(NpkgMutation::OverwriteMetadataRehash {
                metadata_json: "{\"schema\":\"npkg-metadata/v1\",\"package_name\":\"missing_ids.so\"}"
                    .to_string(),
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("invalid_metadata"),
            verifier_divergences: BTreeMap::new(),
        },
        // --- Wave 53 Track D2 P0/P1 & NFAT/ELF structural edge cases (15) ---
        ConformanceVectorDoc {
            id: "neg_27_fat_corrupted_elf_stub_rejected",
            category: "negative",
            description: "Corrupted \\x7fELF NFAT slice (EI_CLASS=0xff) with recomputed valid NFAT slice + outer payload + header BLAKE3 MUST fail closed",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_x86_64_valid.json",
            target_isa: Some("x86_64-baseline"),
            mutation: Some(NpkgMutation::OverwriteNfatSliceHexRehash {
                slice_index: 0,
                slice_rel_offset: 4,
                bytes_hex: "ff".to_string(),
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("invalid_elf_slice"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_28_fat_split_brain_elf_exec_text_rejected",
            category: "negative",
            description: "Split-brain ELF NFAT slice: mutated PF_X byte in slice 0 with recomputed valid NFAT + outer hashes while exec_text unchanged MUST fail closed",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_x86_64_valid.json",
            target_isa: Some("x86_64-baseline"),
            mutation: Some(NpkgMutation::OverwriteNfatSliceHexRehash {
                slice_index: 0,
                slice_rel_offset: COMPACT_TEXT_FOFF,
                bytes_hex: format!("{:02x}", x86_add[0] ^ 1),
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("exec_text_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_29_fat_split_brain_raw_isa_exec_text_rejected",
            category: "negative",
            description: "Split-brain raw ISA NFAT slice: mutated aarch64-neon slice 1 with recomputed valid NFAT + outer hashes while exec_text unchanged MUST fail closed",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_aarch64_valid.json",
            target_isa: Some("aarch64-neon"),
            mutation: Some(NpkgMutation::OverwriteNfatSliceHexRehash {
                slice_index: 1,
                slice_rel_offset: 0,
                bytes_hex: format!("{:02x}", arm_add[0] ^ 0xFF),
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("exec_text_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_30_nfat_duplicate_isa_wire_id_rejected",
            category: "negative",
            description: "Duplicate x86_64-baseline wire_id (3) in NFAT slice directory with valid outer payload/header hashes MUST fail closed across all 5 verifiers",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_x86_64_valid.json",
            target_isa: Some("x86_64-baseline"),
            mutation: Some(NpkgMutation::OverwriteHexRehashOuterPayload {
                offset: v2_offs.payload_off + NFAT_PAYLOAD_HEADER_SIZE + NFAT_SLICE_RECORD_SIZE,
                bytes_hex: "03000000".to_string(),
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("duplicate_isa_profile"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_31_nfat_nonzero_inter_slice_padding_rejected",
            category: "negative",
            description: "Non-zero padding byte between NFAT slices 0 and 1 with valid inner slice + outer payload/header hashes MUST fail closed across all 5 verifiers",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_x86_64_valid.json",
            target_isa: Some("x86_64-baseline"),
            mutation: Some(NpkgMutation::XorByteRehashOuterPayload {
                offset: nfat_inter_slice_pad_abs_off,
                mask: 1,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("padding_tamper"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_32_nfat_overlapping_slices_rejected",
            category: "negative",
            description: "NFAT slice 1 overlaps slice 0 in directory with recomputed valid slice + outer payload/header hashes MUST fail closed across all 5 verifiers",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_x86_64_valid.json",
            target_isa: Some("x86_64-baseline"),
            mutation: Some(NpkgMutation::OverwriteHexRehashOuterPayload {
                offset: v2_offs.payload_off + NFAT_PAYLOAD_HEADER_SIZE + NFAT_SLICE_RECORD_SIZE + 8,
                bytes_hex: overlap_rec1_patch,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("overlap"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_33_nfat_zero_slices_rejected",
            category: "negative",
            description: "NFAT directory declaring slice_count == 0 with recomputed valid outer payload/header hashes MUST fail closed across all 5 verifiers",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_x86_64_valid.json",
            target_isa: Some("x86_64-baseline"),
            mutation: Some(NpkgMutation::OverwriteHexRehashOuterPayload {
                offset: v2_offs.payload_off + 8,
                bytes_hex: "00000000".to_string(),
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("invalid_fat"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_34_metadata_contract_id_mismatch_rejected",
            category: "negative",
            description: "Mismatched contract_id inside .npkg metadata JSON vs container header (with recomputed metadata/header BLAKE3) MUST fail closed",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/v1_single_isa_valid.json",
            target_isa: None,
            mutation: Some(NpkgMutation::OverwriteMetadataRehash {
                metadata_json: bad_contract_meta_json,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("metadata_id_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_35_metadata_abi_id_mismatch_rejected",
            category: "negative",
            description: "Mismatched abi_id inside .npkg metadata JSON vs container header (with recomputed metadata/header BLAKE3) MUST fail closed",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/v1_single_isa_valid.json",
            target_isa: None,
            mutation: Some(NpkgMutation::OverwriteMetadataRehash {
                metadata_json: bad_abi_meta_json,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("metadata_id_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_36_fat_unsupported_elf_machine_rejected",
            category: "negative",
            description: "Unsupported ELF64 e_machine (EM_AARCH64=183 instead of EM_X86_64=62) in NFAT ELF slice with valid recomputed hashes MUST fail closed (parse_elf64_header enforces EM_X86_64)",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_x86_64_valid.json",
            target_isa: Some("x86_64-baseline"),
            mutation: Some(NpkgMutation::OverwriteNfatSliceHexRehash {
                slice_index: 0,
                slice_rel_offset: 18,
                bytes_hex: "b700".to_string(),
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four.clone(),
            expected_error_class: Some("invalid_elf_slice"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_37_single_isa_split_brain_elf_exec_text_rejected",
            category: "negative",
            description: "Split-brain single-ISA ELF payload: mutated PF_X byte with recomputed outer payload/header hashes while exec_text unchanged MUST fail closed",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/v1_single_isa_valid.json",
            target_isa: None,
            mutation: Some(NpkgMutation::XorByteRehashOuterPayload {
                offset: v1_offs.payload_off + COMPACT_TEXT_FOFF,
                mask: 1,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: hosted_four,
            expected_error_class: Some("exec_text_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_38_v2_missing_fat_flag_rejected",
            category: "negative",
            description: ".npkg v2 header with NPKG_FLAG_FAT_MULTI_ISA cleared and recomputed header BLAKE3 MUST fail closed across all 5 verifiers",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_x86_64_valid.json",
            target_isa: Some("x86_64-baseline"),
            mutation: Some(NpkgMutation::XorHeaderRehash {
                offset: 12,
                mask: NPKG_FLAG_FAT_MULTI_ISA,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("flag_mismatch"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_39_nonzero_header_reserved_rejected",
            category: "negative",
            description: "Non-zero header reserved_zero byte (offset 248) with recomputed header BLAKE3 MUST fail closed across all 5 verifiers",
            npkg_file: "fixtures/v1_single_isa.npkg",
            manifest_file: "manifests/v1_single_isa_valid.json",
            target_isa: None,
            mutation: Some(NpkgMutation::XorHeaderRehash {
                offset: 248,
                mask: 1,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("nonzero_reserved"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_40_nfat_out_of_order_slices_rejected",
            category: "negative",
            description: "Swapped NFAT directory entries (descending slice offsets with valid per-slice and outer BLAKE3 hashes) MUST fail closed across all 5 verifiers",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_x86_64_valid.json",
            target_isa: Some("x86_64-baseline"),
            mutation: Some(NpkgMutation::OverwriteHexRehashOuterPayload {
                offset: v2_offs.payload_off + NFAT_PAYLOAD_HEADER_SIZE,
                bytes_hex: swapped_nfat_records_hex,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("overlap"),
            verifier_divergences: BTreeMap::new(),
        },
        ConformanceVectorDoc {
            id: "neg_41_nfat_unaligned_slice_offset_rejected",
            category: "negative",
            description: "NFAT slice offset not 8-byte aligned (sl_off % 8 == 4 with valid slice and outer BLAKE3 hashes) MUST fail closed across all 5 verifiers",
            npkg_file: "fixtures/v2_fat_multi_isa.npkg",
            manifest_file: "manifests/v2_fat_aarch64_valid.json",
            target_isa: Some("aarch64-neon"),
            mutation: Some(NpkgMutation::OverwriteHexRehashOuterPayload {
                offset: v2_offs.payload_off + NFAT_PAYLOAD_HEADER_SIZE + NFAT_SLICE_RECORD_SIZE,
                bytes_hex: unaligned_rec1_hex,
            }),
            post_auth_lookup_symbol: None,
            verify_core_pin: None,
            expected_accept: false,
            applicable_verifiers: all_five.clone(),
            expected_error_class: Some("unaligned_section"),
            verifier_divergences: BTreeMap::new(),
        },
    ];

    let vector_count = vectors.len();
    let suite_doc = ConformanceSuiteDoc {
        schema: "noble-npkg-conformance-vectors/v1",
        scope_card_boundary: "Per docs/SCOPE_CARD.md: noble-verify-core (#![no_std]) authenticates whole-container structure, NFAT multi-ISA slices, and whole-text keyless BLAKE3 / LMS / HSS pins; hosted verifiers (noble-witness-check, sdk-python, sdk-bun, sdk-go) additionally enforce noble-pinned-spec-manifest/v2 per-symbol exact code & offset pins, canonical noble-symbol-receipt-bundle-digest/v1 witness verification, strict metadata JSON, and symbol-set bijection. Keyless pin verification yields trust_level=authenticated_pinned_code (lean_proof_replayed=false), NOT Lean 4.35 proof replay.",
        verifiers: all_five,
        fixtures_total_bytes: total_fixture_bytes,
        known_divergences: Vec::new(),
        vectors,
    };
    let vectors_json = to_pretty_json(&suite_doc)?;

    Ok(GeneratedNpkgSuite {
        fixtures,
        manifests,
        vectors_json,
        vector_count,
        total_fixture_bytes,
    })
}

fn check_matches_disk(suite: &GeneratedNpkgSuite, suite_dir: &Path) -> Result<(), String> {
    let fixtures_dir = suite_dir.join("fixtures");
    let manifests_dir = suite_dir.join("manifests");
    let vectors_path = suite_dir.join("conformance_vectors.json");

    for (name, expected) in &suite.fixtures {
        let path = fixtures_dir.join(name);
        let actual = fs::read(&path)
            .map_err(|e| format!("missing/unreadable fixture {}: {e}", path.display()))?;
        if actual != *expected {
            return Err(format!(
                "fixture {} differs from deterministic generator (disk {} B vs generated {} B)",
                path.display(),
                actual.len(),
                expected.len()
            ));
        }
    }
    for (name, expected) in &suite.manifests {
        let path = manifests_dir.join(name);
        let actual = fs::read_to_string(&path)
            .map_err(|e| format!("missing/unreadable manifest {}: {e}", path.display()))?;
        if actual != *expected {
            return Err(format!(
                "manifest {} differs from deterministic generator",
                path.display()
            ));
        }
    }
    let actual_vectors = fs::read_to_string(&vectors_path)
        .map_err(|e| format!("missing/unreadable {}: {e}", vectors_path.display()))?;
    if actual_vectors != suite.vectors_json {
        return Err(format!(
            "{} differs from deterministic generator",
            vectors_path.display()
        ));
    }
    Ok(())
}

fn write_to_disk(suite: &GeneratedNpkgSuite, suite_dir: &Path) -> Result<(), String> {
    let fixtures_dir = suite_dir.join("fixtures");
    let manifests_dir = suite_dir.join("manifests");
    fs::create_dir_all(&fixtures_dir)
        .map_err(|e| format!("failed to create {}: {e}", fixtures_dir.display()))?;
    fs::create_dir_all(&manifests_dir)
        .map_err(|e| format!("failed to create {}: {e}", manifests_dir.display()))?;

    for (name, bytes) in &suite.fixtures {
        let path = fixtures_dir.join(name);
        fs::write(&path, bytes)
            .map_err(|e| format!("failed to write {}: {e}", path.display()))?;
    }
    for (name, text) in &suite.manifests {
        let path = manifests_dir.join(name);
        fs::write(&path, text)
            .map_err(|e| format!("failed to write {}: {e}", path.display()))?;
    }
    let vectors_path = suite_dir.join("conformance_vectors.json");
    fs::write(&vectors_path, &suite.vectors_json)
        .map_err(|e| format!("failed to write {}: {e}", vectors_path.display()))?;
    Ok(())
}

pub fn run(args: &[String]) -> Result<(), String> {
    let mut check_only = false;
    let mut out_dir_override: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print!("{}", usage());
                return Ok(());
            }
            "--check" => {
                check_only = true;
                i += 1;
            }
            "--out-dir" => {
                let Some(val) = args.get(i + 1) else {
                    return Err("--out-dir requires a path argument".to_string());
                };
                out_dir_override = Some(PathBuf::from(val));
                i += 2;
            }
            other => {
                return Err(format!(
                    "unknown argument `{other}` for generate-npkg-fixtures\n\n{}",
                    usage()
                ));
            }
        }
    }

    let root = repo_root()?;
    let suite_dir =
        out_dir_override.unwrap_or_else(|| root.join("tests").join("npkg-conformance-v1"));
    let suite = generate_suite(&root)?;

    if check_only {
        check_matches_disk(&suite, &suite_dir)?;
        println!(
            "PASS: {} npkg fixtures ({} B < {} B), {} manifests, and {} conformance vectors match disk byte-for-byte.",
            suite.fixtures.len(),
            suite.total_fixture_bytes,
            MAX_TOTAL_FIXTURE_BYTES,
            suite.manifests.len(),
            suite.vector_count,
        );
    } else {
        write_to_disk(&suite, &suite_dir)?;
        println!(
            "Generated {} conformance vectors; fixtures total = {} bytes (< {} B).",
            suite.vector_count, suite.total_fixture_bytes, MAX_TOTAL_FIXTURE_BYTES
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generated_npkg_suite_matches_committed_files_byte_for_byte() {
        let root = repo_root().expect("repo_root");
        let suite = generate_suite(&root).expect("generate_suite");
        assert_eq!(suite.fixtures.len(), 3);
        assert_eq!(suite.manifests.len(), 16);
        assert_eq!(suite.vector_count, 46);
        assert!(suite.total_fixture_bytes < MAX_TOTAL_FIXTURE_BYTES);
        let committed_dir = root.join("tests").join("npkg-conformance-v1");
        check_matches_disk(&suite, &committed_dir)
            .expect("generated npkg fixtures/manifests/vectors must match committed files byte-for-byte");
    }

    #[test]
    fn npkg_generation_is_deterministic() {
        let root = repo_root().expect("repo_root");
        let a = generate_suite(&root).expect("first generation");
        let b = generate_suite(&root).expect("second generation");
        assert_eq!(a.fixtures, b.fixtures);
        assert_eq!(a.manifests, b.manifests);
        assert_eq!(a.vectors_json, b.vectors_json);
    }
}
