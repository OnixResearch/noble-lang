#![forbid(unsafe_code)]
//! Deterministic Cross-Language 5-Verifier `.npkg` Differential Fuzzer.
//!
//! Replaces `tests/npkg-conformance-v1/diff_fuzz_5_verifiers.py`.
//! Generates seeded (`--seed 53 --cases 250`) valid and adversarially mutated
//! `.npkg` v1/v2 containers + `noble-pinned-spec-manifest/v2` manifests across
//! all 45 mutation/adversarial strategies and executes ALL 5 independent verifiers:
//!   1. `sdk-python` (`examples/sdk-python/noble_npkg.py`)
//!   2. `sdk-bun` (`examples/sdk-bun/noble_npkg.ts` via Bun batch runner)
//!   3. `sdk-go` (`examples/sdk-go/npkg.go` via `go test -run ^TestDiffFuzzBatch$`)
//!   4. `noble-witness-check` (compiled release binary `verify-npkg`)
//!   5. `noble-verify-core` (`#![no_std]` Rust core structural parity & panic-freedom)
//!
//! Enforces:
//!   - 100% accept/reject agreement across all 4 hosted verifiers (`0` divergences)
//!   - 100% structural parity with `#![no_std]` `noble-verify-core` on positive + structural cases
//!   - `0` panics, crashes, or unhandled tracebacks across ALL 5 verifiers
//!   - `0` false accepts on mutated inputs; `0` false rejects on valid positive controls

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::thread;
use std::time::Instant;

use noble_verify_core::{
    verify_npkg_structural_bytes, NPKG_FLAG_ELF_EXEC, NPKG_FLAG_FAT_MULTI_ISA,
    NPKG_HEADER_HASH_COVERED,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::util::{find_in_path, hex_encode, repo_root, run_capture, run_status, TempDirGuard};

const COMPACT_TEXT_FOFF: usize = 0x240;

#[derive(Clone, Debug)]
struct BaseFixture {
    name: &'static str,
    npkg_bytes: Vec<u8>,
    manifest_json: String,
    target_isa: Option<&'static str>,
    is_fat: bool,
    has_witness: bool,
}

#[derive(Clone, Debug)]
pub struct FuzzCase {
    pub case_id: String,
    pub strategy: &'static str,
    pub base_name: &'static str,
    pub npkg_bytes: Vec<u8>,
    pub manifest_json: String,
    pub target_isa: Option<String>,
    pub expect_accept: bool,
    pub verify_core_expect_accept: Option<bool>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Strategy {
    // Structural container / header / padding / symtab / NFAT mutations (24; ALL 5 reject)
    FlipHeaderByte,
    FlipHeaderHashByte,
    FlipHeaderReservedRehash,
    FlipHeaderFlagsRehash,
    FlipSectionByte,
    FlipZeroPaddingGap,
    TruncateRandom,
    AppendRandomBytes,
    CorruptMagicBytes,
    CorruptVersionRehash,
    NfatCorruptMagicRehash,
    NfatBadSliceCountRehash,
    NfatDuplicateWireIdRehash,
    NfatUnknownWireIdRehash,
    NfatNonzeroReservedRehash,
    NfatInterSlicePaddingRehash,
    NfatSliceHashMismatchRehash,
    NfatOverlappingSlicesRehash,
    NfatOutOfOrderSlicesRehash,
    NfatUnalignedSliceOffsetRehash,
    NfatSliceOobRehash,
    SymtabBadReservedRehash,
    SymtabOobSpanRehash,
    RandomGarbageNpkg,
    // ELF64 & split-brain mutations (7; all 4 hosted reject, verify-core panic-free)
    FatCorruptElfHeaderRehash,
    FatSplitBrainElfPfxRehash,
    FatSplitBrainRawIsaRehash,
    SingleIsaSplitBrainElfPfxRehash,
    SingleIsaCorruptElfMachineRehash,
    SingleIsaElfWxViolationRehash,
    SingleIsaElfExecStackRehash,
    // Metadata, manifest & witness mutations (14; all 4 hosted reject, verify-core panic-free)
    MetadataCorruptIdRehash,
    MetadataDuplicateKeyRehash,
    MetadataWrongTextVaddrRehash,
    ManifestFlipArtifactB3,
    ManifestWrongExecOffset,
    ManifestFlipAbiOrContract,
    ManifestV1Downgrade,
    ManifestDuplicateKey,
    ManifestUnknownField,
    ManifestCorruptJsonSyntax,
    ManifestExtraOrMissingSymbol,
    ManifestWrongTargetIsa,
    ManifestBadWitnessPolicy,
    WitnessBundleTamperRehash,
}

impl Strategy {
    const ALL: [Self; 45] = [
        Self::FlipHeaderByte,
        Self::FlipHeaderHashByte,
        Self::FlipHeaderReservedRehash,
        Self::FlipHeaderFlagsRehash,
        Self::FlipSectionByte,
        Self::FlipZeroPaddingGap,
        Self::TruncateRandom,
        Self::AppendRandomBytes,
        Self::CorruptMagicBytes,
        Self::CorruptVersionRehash,
        Self::NfatCorruptMagicRehash,
        Self::NfatBadSliceCountRehash,
        Self::NfatDuplicateWireIdRehash,
        Self::NfatUnknownWireIdRehash,
        Self::NfatNonzeroReservedRehash,
        Self::NfatInterSlicePaddingRehash,
        Self::NfatSliceHashMismatchRehash,
        Self::NfatOverlappingSlicesRehash,
        Self::NfatOutOfOrderSlicesRehash,
        Self::NfatUnalignedSliceOffsetRehash,
        Self::NfatSliceOobRehash,
        Self::SymtabBadReservedRehash,
        Self::SymtabOobSpanRehash,
        Self::RandomGarbageNpkg,
        Self::FatCorruptElfHeaderRehash,
        Self::FatSplitBrainElfPfxRehash,
        Self::FatSplitBrainRawIsaRehash,
        Self::SingleIsaSplitBrainElfPfxRehash,
        Self::SingleIsaCorruptElfMachineRehash,
        Self::SingleIsaElfWxViolationRehash,
        Self::SingleIsaElfExecStackRehash,
        Self::MetadataCorruptIdRehash,
        Self::MetadataDuplicateKeyRehash,
        Self::MetadataWrongTextVaddrRehash,
        Self::ManifestFlipArtifactB3,
        Self::ManifestWrongExecOffset,
        Self::ManifestFlipAbiOrContract,
        Self::ManifestV1Downgrade,
        Self::ManifestDuplicateKey,
        Self::ManifestUnknownField,
        Self::ManifestCorruptJsonSyntax,
        Self::ManifestExtraOrMissingSymbol,
        Self::ManifestWrongTargetIsa,
        Self::ManifestBadWitnessPolicy,
        Self::WitnessBundleTamperRehash,
    ];

    const fn name(self) -> &'static str {
        match self {
            Self::FlipHeaderByte => "flip_header_byte",
            Self::FlipHeaderHashByte => "flip_header_hash_byte",
            Self::FlipHeaderReservedRehash => "flip_header_reserved_rehash",
            Self::FlipHeaderFlagsRehash => "flip_header_flags_rehash",
            Self::FlipSectionByte => "flip_section_byte",
            Self::FlipZeroPaddingGap => "flip_zero_padding_gap",
            Self::TruncateRandom => "truncate_random",
            Self::AppendRandomBytes => "append_random_bytes",
            Self::CorruptMagicBytes => "corrupt_magic_bytes",
            Self::CorruptVersionRehash => "corrupt_version_rehash",
            Self::NfatCorruptMagicRehash => "nfat_corrupt_magic_rehash",
            Self::NfatBadSliceCountRehash => "nfat_bad_slice_count_rehash",
            Self::NfatDuplicateWireIdRehash => "nfat_duplicate_wire_id_rehash",
            Self::NfatUnknownWireIdRehash => "nfat_unknown_wire_id_rehash",
            Self::NfatNonzeroReservedRehash => "nfat_nonzero_reserved_rehash",
            Self::NfatInterSlicePaddingRehash => "nfat_inter_slice_padding_rehash",
            Self::NfatSliceHashMismatchRehash => "nfat_slice_hash_mismatch_rehash",
            Self::NfatOverlappingSlicesRehash => "nfat_overlapping_slices_rehash",
            Self::NfatOutOfOrderSlicesRehash => "nfat_out_of_order_slices_rehash",
            Self::NfatUnalignedSliceOffsetRehash => "nfat_unaligned_slice_offset_rehash",
            Self::NfatSliceOobRehash => "nfat_slice_oob_rehash",
            Self::SymtabBadReservedRehash => "symtab_bad_reserved_rehash",
            Self::SymtabOobSpanRehash => "symtab_oob_span_rehash",
            Self::RandomGarbageNpkg => "random_garbage_npkg",
            Self::FatCorruptElfHeaderRehash => "fat_corrupt_elf_header_rehash",
            Self::FatSplitBrainElfPfxRehash => "fat_split_brain_elf_pfx_rehash",
            Self::FatSplitBrainRawIsaRehash => "fat_split_brain_raw_isa_rehash",
            Self::SingleIsaSplitBrainElfPfxRehash => "single_isa_split_brain_elf_pfx_rehash",
            Self::SingleIsaCorruptElfMachineRehash => "single_isa_corrupt_elf_machine_rehash",
            Self::SingleIsaElfWxViolationRehash => "single_isa_elf_wx_violation_rehash",
            Self::SingleIsaElfExecStackRehash => "single_isa_elf_exec_stack_rehash",
            Self::MetadataCorruptIdRehash => "metadata_corrupt_id_rehash",
            Self::MetadataDuplicateKeyRehash => "metadata_duplicate_key_rehash",
            Self::MetadataWrongTextVaddrRehash => "metadata_wrong_text_vaddr_rehash",
            Self::ManifestFlipArtifactB3 => "manifest_flip_artifact_b3",
            Self::ManifestWrongExecOffset => "manifest_wrong_exec_offset",
            Self::ManifestFlipAbiOrContract => "manifest_flip_abi_or_contract",
            Self::ManifestV1Downgrade => "manifest_v1_downgrade",
            Self::ManifestDuplicateKey => "manifest_duplicate_key",
            Self::ManifestUnknownField => "manifest_unknown_field",
            Self::ManifestCorruptJsonSyntax => "manifest_corrupt_json_syntax",
            Self::ManifestExtraOrMissingSymbol => "manifest_extra_or_missing_symbol",
            Self::ManifestWrongTargetIsa => "manifest_wrong_target_isa",
            Self::ManifestBadWitnessPolicy => "manifest_bad_witness_policy",
            Self::WitnessBundleTamperRehash => "witness_bundle_tamper_rehash",
        }
    }
}

/// Deterministic zero-dependency SplitMix64 PRNG.
struct DetRng {
    state: u64,
}

impl DetRng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn gen_range(&mut self, upper: usize) -> usize {
        if upper <= 1 {
            return 0;
        }
        (self.next_u64() as usize) % upper
    }

    fn gen_range_bounds(&mut self, lo: usize, hi: usize) -> usize {
        if hi <= lo {
            return lo;
        }
        lo + self.gen_range(hi - lo)
    }

    fn gen_range_inclusive(&mut self, lo: usize, hi: usize) -> usize {
        if hi <= lo {
            return lo;
        }
        lo + self.gen_range(hi - lo + 1)
    }

    fn next_f64(&mut self) -> f64 {
        let bits = self.next_u64() >> 11;
        (bits as f64) * (1.0 / ((1u64 << 53) as f64))
    }

    fn choose<'a, T>(&mut self, slice: &'a [T]) -> Result<&'a T, String> {
        if slice.is_empty() {
            return Err("DetRng::choose called on empty slice".to_string());
        }
        let idx = self.gen_range(slice.len());
        slice
            .get(idx)
            .ok_or_else(|| "DetRng::choose index out of bounds".to_string())
    }
}

#[derive(Serialize)]
struct BatchCaseRecord {
    id: String,
    npkg_path: String,
    manifest_path: String,
    target_isa: Option<String>,
}

#[derive(Clone, Debug, Deserialize)]
struct VerifierVerdict {
    id: String,
    accepted: bool,
    panicked: bool,
    #[serde(default)]
    code: String,
    #[serde(default)]
    message: String,
}

fn usage() -> &'static str {
    "\
Usage: cargo xtask diff-fuzz-5-verifiers [--seed <N>] [--cases <N>] [--verbose]

5-Verifier Cross-Language .npkg Differential Fuzzer:
  --seed <N>   Deterministic PRNG seed (default: 53)
  --cases <N>  Number of cases to generate (default: 250; >= 50 guarantees all 45 strategies)
  --verbose    Print per-strategy summary
  -h, --help   Show this help message
"
}

fn b3(data: &[u8]) -> [u8; 32] {
    *blake3::hash(data).as_bytes()
}

fn read_u32_le(buf: &[u8], off: usize) -> Result<u32, String> {
    let bytes: [u8; 4] = buf
        .get(off..off + 4)
        .ok_or_else(|| format!("read_u32_le out of bounds at {off}"))?
        .try_into()
        .map_err(|_| "read_u32_le slice conversion failed".to_string())?;
    Ok(u32::from_le_bytes(bytes))
}

fn read_u64_le(buf: &[u8], off: usize) -> Result<u64, String> {
    let bytes: [u8; 8] = buf
        .get(off..off + 8)
        .ok_or_else(|| format!("read_u64_le out of bounds at {off}"))?
        .try_into()
        .map_err(|_| "read_u64_le slice conversion failed".to_string())?;
    Ok(u64::from_le_bytes(bytes))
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

fn flip_hex_char(hex_str: &str, rng: &mut DetRng) -> Result<String, String> {
    let bytes = hex_str.as_bytes();
    if bytes.is_empty() {
        return Err("cannot flip hex char in empty string".to_string());
    }
    let idx = rng.gen_range(bytes.len());
    let mut out = bytes.to_vec();
    out[idx] = if out[idx] == b'0' { b'1' } else { b'0' };
    String::from_utf8(out).map_err(|e| format!("utf8 error flipping hex char: {e}"))
}

fn rehash_header(buf: &mut [u8]) -> Result<(), String> {
    let hdr = buf
        .get(..NPKG_HEADER_HASH_COVERED)
        .ok_or_else(|| "buffer shorter than NPKG_HEADER_HASH_COVERED".to_string())?;
    let digest = b3(hdr);
    copy_slice(buf, 480, &digest)
}

fn rehash_payload_and_header(buf: &mut [u8]) -> Result<(), String> {
    let pay_off = read_u64_le(buf, 176)? as usize;
    let pay_len = read_u64_le(buf, 184)? as usize;
    let payload = buf
        .get(pay_off..pay_off + pay_len)
        .ok_or_else(|| "payload slice out of bounds during rehash".to_string())?;
    let pay_b3 = b3(payload);
    copy_slice(buf, 112, &pay_b3)?;
    copy_slice(buf, 320, &pay_b3)?;
    rehash_header(buf)
}

fn rehash_section_and_header(
    buf: &mut [u8],
    off_field: usize,
    hash_field: usize,
    is_symtab: bool,
) -> Result<(), String> {
    let (sec_off, sec_len) = if is_symtab {
        let sym_off = read_u64_le(buf, 144)? as usize;
        let sym_cnt = read_u32_le(buf, 152)? as usize;
        let sym_esz = read_u32_le(buf, 156)? as usize;
        (sym_off, sym_cnt * sym_esz)
    } else {
        (
            read_u64_le(buf, off_field)? as usize,
            read_u64_le(buf, off_field + 8)? as usize,
        )
    };
    let slice = buf
        .get(sec_off..sec_off + sec_len)
        .ok_or_else(|| "section slice out of bounds during rehash".to_string())?;
    let sec_b3 = b3(slice);
    copy_slice(buf, hash_field, &sec_b3)?;
    rehash_header(buf)
}

fn rehash_nfat_slice_and_outer(buf: &mut [u8], slice_idx: usize) -> Result<(), String> {
    let pay_off = read_u64_le(buf, 176)? as usize;
    let rec = pay_off + 16 + slice_idx * 64;
    let s_off = read_u64_le(buf, rec + 8)? as usize;
    let s_len = read_u64_le(buf, rec + 16)? as usize;
    let slice = buf
        .get(pay_off + s_off..pay_off + s_off + s_len)
        .ok_or_else(|| "nfat slice out of bounds during rehash".to_string())?;
    let s_b3 = b3(slice);
    copy_slice(buf, rec + 32, &s_b3)?;
    rehash_payload_and_header(buf)
}

fn section_spans(buf: &[u8]) -> Result<Vec<(usize, usize, &'static str)>, String> {
    let sym_off = read_u64_le(buf, 144)? as usize;
    let sym_cnt = read_u32_le(buf, 152)? as usize;
    let sym_esz = read_u32_le(buf, 156)? as usize;
    let meta_off = read_u64_le(buf, 160)? as usize;
    let meta_len = read_u64_le(buf, 168)? as usize;
    let pay_off = read_u64_le(buf, 176)? as usize;
    let pay_len = read_u64_le(buf, 184)? as usize;
    let exec_off = read_u64_le(buf, 192)? as usize;
    let exec_len = read_u64_le(buf, 200)? as usize;
    let wit_off = read_u64_le(buf, 208)? as usize;
    let wit_len = read_u64_le(buf, 216)? as usize;
    let app_off = read_u64_le(buf, 224)? as usize;
    let app_len = read_u64_le(buf, 232)? as usize;

    let mut spans = vec![(0usize, 512usize, "header")];
    for (off, len, name) in [
        (sym_off, sym_cnt * sym_esz, "symtab"),
        (meta_off, meta_len, "metadata"),
        (exec_off, exec_len, "exec_text"),
        (pay_off, pay_len, "payload"),
        (wit_off, wit_len, "witness"),
        (app_off, app_len, "approval"),
    ] {
        if len > 0 {
            spans.push((off, off + len, name));
        }
    }
    spans.sort_by_key(|&(start, end, _)| (start, end));
    Ok(spans)
}

fn zero_gap_offsets(buf: &[u8]) -> Result<Vec<usize>, String> {
    let mut gaps = BTreeSet::new();
    let spans = section_spans(buf)?;
    let mut cursor = 0usize;
    for (start, end, _) in spans {
        if start > cursor {
            gaps.insert(cursor);
            gaps.insert((cursor + start) / 2);
            gaps.insert(start - 1);
        }
        cursor = end;
    }
    Ok(gaps.into_iter().collect())
}

fn load_base_fixtures(suite_dir: &Path) -> Result<Vec<BaseFixture>, String> {
    let read_bin = |rel: &str| -> Result<Vec<u8>, String> {
        let p = suite_dir.join(rel);
        fs::read(&p).map_err(|e| format!("failed to read {}: {e}", p.display()))
    };
    let read_txt = |rel: &str| -> Result<String, String> {
        let p = suite_dir.join(rel);
        fs::read_to_string(&p).map_err(|e| format!("failed to read {}: {e}", p.display()))
    };

    let v1 = read_bin("fixtures/v1_single_isa.npkg")?;
    let v2 = read_bin("fixtures/v2_fat_multi_isa.npkg")?;
    let vw = read_bin("fixtures/v1_with_witness.npkg")?;

    Ok(vec![
        BaseFixture {
            name: "v1_single_isa",
            npkg_bytes: v1,
            manifest_json: read_txt("manifests/v1_single_isa_valid.json")?,
            target_isa: None,
            is_fat: false,
            has_witness: false,
        },
        BaseFixture {
            name: "v2_fat_x86_64",
            npkg_bytes: v2.clone(),
            manifest_json: read_txt("manifests/v2_fat_x86_64_valid.json")?,
            target_isa: Some("x86_64-baseline"),
            is_fat: true,
            has_witness: false,
        },
        BaseFixture {
            name: "v2_fat_aarch64",
            npkg_bytes: v2,
            manifest_json: read_txt("manifests/v2_fat_aarch64_valid.json")?,
            target_isa: Some("aarch64-neon"),
            is_fat: true,
            has_witness: false,
        },
        BaseFixture {
            name: "v1_witness_default",
            npkg_bytes: vw.clone(),
            manifest_json: read_txt("manifests/v1_witness_default_valid.json")?,
            target_isa: None,
            is_fat: false,
            has_witness: true,
        },
        BaseFixture {
            name: "v1_witness_bundle_pin",
            npkg_bytes: vw,
            manifest_json: read_txt("manifests/v1_symbol_receipts_bundle_digest.json")?,
            target_isa: None,
            is_fat: false,
            has_witness: true,
        },
    ])
}

fn generate_case(idx: usize, rng: &mut DetRng, bases: &[BaseFixture]) -> Result<FuzzCase, String> {
    let cid = format!("fuzz_{idx:04}");
    // First 5 cases cover every valid base fixture deterministically;
    // next 45 cases cover every adversarial strategy deterministically;
    // remaining cases mix ~8% random positive controls with random mutations.
    if idx < bases.len() || (idx >= bases.len() + Strategy::ALL.len() && rng.next_f64() < 0.08) {
        let base = if idx < bases.len() {
            &bases[idx % bases.len()]
        } else {
            rng.choose(bases)?
        };
        return Ok(FuzzCase {
            case_id: cid,
            strategy: "valid_positive",
            base_name: base.name,
            npkg_bytes: base.npkg_bytes.clone(),
            manifest_json: base.manifest_json.clone(),
            target_isa: base.target_isa.map(ToString::to_string),
            expect_accept: true,
            verify_core_expect_accept: Some(true),
        });
    }

    let fat_bases: Vec<&BaseFixture> = bases.iter().filter(|b| b.is_fat).collect();
    let fat_x86 = bases
        .iter()
        .find(|b| b.name == "v2_fat_x86_64")
        .ok_or_else(|| "missing v2_fat_x86_64 base fixture".to_string())?;
    let fat_arm = bases
        .iter()
        .find(|b| b.name == "v2_fat_aarch64")
        .ok_or_else(|| "missing v2_fat_aarch64 base fixture".to_string())?;
    let single_bases: Vec<&BaseFixture> = bases.iter().filter(|b| !b.is_fat).collect();
    let witness_bases: Vec<&BaseFixture> = bases.iter().filter(|b| b.has_witness).collect();

    let strat = if idx < bases.len() + Strategy::ALL.len() {
        Strategy::ALL[(idx - bases.len()) % Strategy::ALL.len()]
    } else {
        *rng.choose(&Strategy::ALL)?
    };
    let strat_name = strat.name();

    match strat {
        // --- Structural container mutations (all 5 verifiers MUST reject) ---
        Strategy::FlipHeaderByte => {
            let base = rng.choose(bases)?;
            let mut buf = base.npkg_bytes.clone();
            let off = rng.gen_range(480);
            buf[off] ^= 1u8 << rng.gen_range(8);
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::FlipHeaderHashByte => {
            let base = rng.choose(bases)?;
            let mut buf = base.npkg_bytes.clone();
            let off = rng.gen_range_bounds(480, 512);
            buf[off] ^= 1u8 << rng.gen_range(8);
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::FlipHeaderReservedRehash => {
            let base = rng.choose(bases)?;
            let mut buf = base.npkg_bytes.clone();
            let mut candidates: Vec<usize> = (248..256).collect();
            candidates.extend(448..480);
            let off = *rng.choose(&candidates)?;
            buf[off] ^= 1u8 << rng.gen_range(8);
            rehash_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::FlipHeaderFlagsRehash => {
            let base = rng.choose(bases)?;
            let mut buf = base.npkg_bytes.clone();
            let mut flags = read_u32_le(&buf, 12)?;
            let choice = *rng.choose(&[0u8, 1, 2])?;
            if choice == 0 {
                flags |= 1u32 << rng.gen_range_bounds(6, 32);
            } else if choice == 1 {
                flags |= NPKG_FLAG_ELF_EXEC;
            } else {
                flags ^= NPKG_FLAG_FAT_MULTI_ISA;
            }
            write_u32_le(&mut buf, 12, flags)?;
            rehash_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::FlipSectionByte => {
            let base = rng.choose(bases)?;
            let mut buf = base.npkg_bytes.clone();
            let spans: Vec<(usize, usize, &str)> = section_spans(&base.npkg_bytes)?
                .into_iter()
                .filter(|&(_, _, name)| name != "header")
                .collect();
            let &(start, end, _) = rng.choose(&spans)?;
            let off = rng.gen_range_bounds(start, end);
            buf[off] ^= 1u8 << rng.gen_range(8);
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::FlipZeroPaddingGap => {
            let base = rng.choose(bases)?;
            let mut buf = base.npkg_bytes.clone();
            let gaps = zero_gap_offsets(&base.npkg_bytes)?;
            let off = *rng.choose(&gaps)?;
            buf[off] ^= 1u8 << rng.gen_range(8);
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::TruncateRandom => {
            let base = rng.choose(bases)?;
            let rand_mid = rng.gen_range_bounds(513, base.npkg_bytes.len());
            let new_len = *rng.choose(&[0usize, 1, 64, 511, 512, rand_mid])?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: base.npkg_bytes[..new_len].to_vec(),
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::AppendRandomBytes => {
            let base = rng.choose(bases)?;
            let extra_len = rng.gen_range_inclusive(1, 32);
            let mut buf = base.npkg_bytes.clone();
            for _ in 0..extra_len {
                buf.push(rng.gen_range(256) as u8);
            }
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::CorruptMagicBytes => {
            let base = rng.choose(bases)?;
            let mut buf = base.npkg_bytes.clone();
            copy_slice(&mut buf, 0, b"NOPE")?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::CorruptVersionRehash => {
            let base = rng.choose(bases)?;
            let mut buf = base.npkg_bytes.clone();
            let bad_ver = *rng.choose(&[0u32, 3, 99, 0xFFFF])?;
            write_u32_le(&mut buf, 8, bad_ver)?;
            rehash_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::NfatCorruptMagicRehash => {
            let base = *rng.choose(&fat_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            copy_slice(&mut buf, pay_off, b"BAD!")?;
            rehash_payload_and_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::NfatBadSliceCountRehash => {
            let base = *rng.choose(&fat_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            let bad_cnt = *rng.choose(&[0u32, 17, 100])?;
            write_u32_le(&mut buf, pay_off + 8, bad_cnt)?;
            rehash_payload_and_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::NfatDuplicateWireIdRehash => {
            let base = *rng.choose(&fat_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            write_u32_le(&mut buf, pay_off + 16 + 64, 3)?;
            rehash_payload_and_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::NfatUnknownWireIdRehash => {
            let base = *rng.choose(&fat_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            let rec_idx = *rng.choose(&[0usize, 1])?;
            let bad_id = *rng.choose(&[0u32, 6, 42, 999])?;
            write_u32_le(&mut buf, pay_off + 16 + rec_idx * 64, bad_id)?;
            rehash_payload_and_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::NfatNonzeroReservedRehash => {
            let base = *rng.choose(&fat_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            let off = *rng.choose(&[
                pay_off + 12,
                pay_off + 16 + 4,
                pay_off + 16 + 24,
                pay_off + 16 + 64 + 4,
            ])?;
            buf[off] ^= 1u8 << rng.gen_range(8);
            rehash_payload_and_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::NfatInterSlicePaddingRehash => {
            let base = *rng.choose(&fat_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            let s0_off = read_u64_le(&buf, pay_off + 16 + 8)? as usize;
            let s0_len = read_u64_le(&buf, pay_off + 16 + 16)? as usize;
            let s1_off = read_u64_le(&buf, pay_off + 16 + 64 + 8)? as usize;
            let pad_off = pay_off + rng.gen_range_bounds(s0_off + s0_len, s1_off);
            buf[pad_off] ^= 1u8 << rng.gen_range(8);
            rehash_payload_and_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::NfatSliceHashMismatchRehash => {
            let base = *rng.choose(&fat_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            let s_idx = *rng.choose(&[0usize, 1])?;
            let rec = pay_off + 16 + s_idx * 64;
            let s_off = read_u64_le(&buf, rec + 8)? as usize;
            let s_len = read_u64_le(&buf, rec + 16)? as usize;
            let target = pay_off + s_off + rng.gen_range(s_len);
            buf[target] ^= 1u8 << rng.gen_range(8);
            rehash_payload_and_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::NfatOverlappingSlicesRehash => {
            let base = *rng.choose(&fat_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            let s0_off = read_u64_le(&buf, pay_off + 16 + 8)? as usize;
            let ov_off = s0_off + rng.gen_range(16);
            let ov_len = 8usize;
            let ov_b3 = b3(&buf[pay_off + ov_off..pay_off + ov_off + ov_len]);
            let rec1 = pay_off + 16 + 64;
            write_u64_le(&mut buf, rec1 + 8, ov_off as u64)?;
            write_u64_le(&mut buf, rec1 + 16, ov_len as u64)?;
            write_u64_le(&mut buf, rec1 + 24, 0)?;
            copy_slice(&mut buf, rec1 + 32, &ov_b3)?;
            rehash_payload_and_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::NfatOutOfOrderSlicesRehash => {
            let base = *rng.choose(&fat_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            let rec0_off = pay_off + 16;
            let rec1_off = rec0_off + 64;
            let rec0 = buf[rec0_off..rec0_off + 64].to_vec();
            let rec1 = buf[rec1_off..rec1_off + 64].to_vec();
            copy_slice(&mut buf, rec0_off, &rec1)?;
            copy_slice(&mut buf, rec1_off, &rec0)?;
            rehash_payload_and_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::NfatUnalignedSliceOffsetRehash => {
            let base = *rng.choose(&fat_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            let rec1_off = pay_off + 16 + 64;
            let s1_off = read_u64_le(&buf, rec1_off + 8)? as usize;
            let s1_len = read_u64_le(&buf, rec1_off + 16)? as usize;
            let mis_shift = *rng.choose(&[1usize, 2, 4])?;
            let new_off = s1_off + mis_shift;
            let new_len = s1_len.saturating_sub(mis_shift).max(1);
            for b in &mut buf[pay_off + s1_off..pay_off + new_off] {
                *b = 0;
            }
            let new_b3 = b3(&buf[pay_off + new_off..pay_off + new_off + new_len]);
            write_u64_le(&mut buf, rec1_off + 8, new_off as u64)?;
            write_u64_le(&mut buf, rec1_off + 16, new_len as u64)?;
            write_u64_le(&mut buf, rec1_off + 24, 0)?;
            copy_slice(&mut buf, rec1_off + 32, &new_b3)?;
            rehash_payload_and_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::NfatSliceOobRehash => {
            let base = *rng.choose(&fat_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            let pay_len = read_u64_le(&buf, 184)?;
            let rec1 = pay_off + 16 + 64;
            write_u64_le(&mut buf, rec1 + 8, pay_len - 4)?;
            write_u64_le(&mut buf, rec1 + 16, 64)?;
            rehash_payload_and_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::RandomGarbageNpkg => {
            let base = rng.choose(bases)?;
            let garb_len = *rng.choose(&[0usize, 7, 128, 512, 700, 1024])?;
            let mut garbage = Vec::with_capacity(garb_len);
            for _ in 0..garb_len {
                garbage.push(rng.gen_range(256) as u8);
            }
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: garbage,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::SymtabBadReservedRehash => {
            let base = rng.choose(bases)?;
            let mut buf = base.npkg_bytes.clone();
            let sym_off = read_u64_le(&buf, 144)? as usize;
            buf[sym_off + 76] ^= 1u8 << rng.gen_range(8);
            rehash_section_and_header(&mut buf, 144, 256, true)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }
        Strategy::SymtabOobSpanRehash => {
            let base = rng.choose(bases)?;
            let mut buf = base.npkg_bytes.clone();
            let sym_off = read_u64_le(&buf, 144)? as usize;
            let exec_len = read_u64_le(&buf, 200)? as u32;
            write_u32_le(&mut buf, sym_off + 68, exec_len + 1)?;
            rehash_section_and_header(&mut buf, 144, 256, true)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: Some(false),
            })
        }

        // --- ELF64 & Split-Brain mutations (all 4 hosted verifiers MUST reject) ---
        Strategy::FatCorruptElfHeaderRehash => {
            let base = fat_x86;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            let s0_off = read_u64_le(&buf, pay_off + 16 + 8)? as usize;
            let elf_abs = pay_off + s0_off;
            match *rng.choose(&[0u8, 1, 2, 3, 4, 5])? {
                0 => buf[elf_abs + 4] = 0xFF,
                1 => buf[elf_abs + 5] = 2,
                2 => write_u16_le(&mut buf, elf_abs + 16, 2)?, // ET_EXEC
                3 => write_u16_le(&mut buf, elf_abs + 18, 183)?, // EM_AARCH64
                4 => write_u16_le(&mut buf, elf_abs + 18, 243)?, // EM_RISCV
                _ => write_u16_le(&mut buf, elf_abs + 56, 0)?, // e_phnum == 0
            }
            rehash_nfat_slice_and_outer(&mut buf, 0)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::FatSplitBrainElfPfxRehash => {
            let base = fat_x86;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            let s0_off = read_u64_le(&buf, pay_off + 16 + 8)? as usize;
            let target = pay_off + s0_off + COMPACT_TEXT_FOFF + rng.gen_range(5);
            buf[target] ^= 1u8 << rng.gen_range(8);
            rehash_nfat_slice_and_outer(&mut buf, 0)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::FatSplitBrainRawIsaRehash => {
            let base = fat_arm;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            let s1_off = read_u64_le(&buf, pay_off + 16 + 64 + 8)? as usize;
            let s1_len = read_u64_le(&buf, pay_off + 16 + 64 + 16)? as usize;
            let target = pay_off + s1_off + rng.gen_range(s1_len);
            buf[target] ^= 1u8 << rng.gen_range(8);
            rehash_nfat_slice_and_outer(&mut buf, 1)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::SingleIsaSplitBrainElfPfxRehash => {
            let base = *rng.choose(&single_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            let target = pay_off + COMPACT_TEXT_FOFF + rng.gen_range(5);
            buf[target] ^= 1u8 << rng.gen_range(8);
            rehash_payload_and_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::SingleIsaCorruptElfMachineRehash => {
            let base = *rng.choose(&single_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            let bad_machine = *rng.choose(&[3u16, 40, 183, 243])?;
            write_u16_le(&mut buf, pay_off + 18, bad_machine)?;
            rehash_payload_and_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::SingleIsaElfWxViolationRehash => {
            let base = *rng.choose(&single_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            buf[pay_off + 64 + 56 + 4] |= 0x2; // PF_W on PF_X -> RWX
            rehash_payload_and_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::SingleIsaElfExecStackRehash => {
            let base = *rng.choose(&single_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let pay_off = read_u64_le(&buf, 176)? as usize;
            buf[pay_off + 64 + 3 * 56 + 4] |= 0x1; // PF_X on PT_GNU_STACK
            rehash_payload_and_header(&mut buf)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }

        // --- Metadata, Manifest & Witness mutations (all 4 hosted verifiers MUST reject) ---
        Strategy::MetadataCorruptIdRehash => {
            let base = rng.choose(bases)?;
            let mut buf = base.npkg_bytes.clone();
            let meta_off = read_u64_le(&buf, 160)? as usize;
            let meta_len = read_u64_le(&buf, 168)? as usize;
            let mut meta: Value = serde_json::from_slice(&buf[meta_off..meta_off + meta_len])
                .map_err(|e| format!("failed to parse metadata json: {e}"))?;
            let field = *rng.choose(&["spec_id", "contract_id", "abi_id"])?;
            let orig = meta
                .get(field)
                .and_then(Value::as_str)
                .ok_or_else(|| format!("missing metadata field {field}"))?
                .to_string();
            let flipped = flip_hex_char(&orig, rng)?;
            if let Some(obj) = meta.as_object_mut() {
                obj.insert(field.to_string(), Value::String(flipped));
            }
            let raw = serde_json::to_vec(&meta)
                .map_err(|e| format!("serialize mutated metadata failed: {e}"))?;
            let mut padded = raw;
            if padded.len() > meta_len {
                return Err("mutated metadata exceeded meta_len".to_string());
            }
            padded.resize(meta_len, b' ');
            copy_slice(&mut buf, meta_off, &padded)?;
            rehash_section_and_header(&mut buf, 160, 288, false)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::MetadataDuplicateKeyRehash => {
            let base = rng.choose(bases)?;
            let mut buf = base.npkg_bytes.clone();
            let meta_off = read_u64_le(&buf, 160)? as usize;
            let meta_len = read_u64_le(&buf, 168)? as usize;
            let meta: Value = serde_json::from_slice(&buf[meta_off..meta_off + meta_len])
                .map_err(|e| format!("failed to parse metadata json: {e}"))?;
            let spec_id = meta
                .get("spec_id")
                .and_then(Value::as_str)
                .ok_or_else(|| "missing spec_id in metadata".to_string())?;
            let contract_id = meta
                .get("contract_id")
                .and_then(Value::as_str)
                .ok_or_else(|| "missing contract_id in metadata".to_string())?;
            let abi_id = meta
                .get("abi_id")
                .and_then(Value::as_str)
                .ok_or_else(|| "missing abi_id in metadata".to_string())?;
            let dup = format!(
                "{{\"schema\":\"a\",\"schema\":\"b\",\"spec_id\":\"{spec_id}\",\"contract_id\":\"{contract_id}\",\"abi_id\":\"{abi_id}\"}}"
            );
            let mut padded = dup.into_bytes();
            if padded.len() > meta_len {
                return Err("duplicate-key metadata exceeded meta_len".to_string());
            }
            padded.resize(meta_len, b' ');
            copy_slice(&mut buf, meta_off, &padded)?;
            rehash_section_and_header(&mut buf, 160, 288, false)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::MetadataWrongTextVaddrRehash => {
            let base = *rng.choose(&single_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let meta_off = read_u64_le(&buf, 160)? as usize;
            let meta_len = read_u64_le(&buf, 168)? as usize;
            let mut meta: Value = serde_json::from_slice(&buf[meta_off..meta_off + meta_len])
                .map_err(|e| format!("failed to parse metadata json: {e}"))?;
            let orig_va = meta
                .get("text_vaddr")
                .and_then(Value::as_u64)
                .ok_or_else(|| "missing text_vaddr in metadata".to_string())?;
            if let Some(obj) = meta.as_object_mut() {
                obj.insert("text_vaddr".to_string(), Value::from(orig_va + 0x1000));
            }
            let mut raw = serde_json::to_vec(&meta)
                .map_err(|e| format!("serialize mutated metadata failed: {e}"))?;
            if raw.len() > meta_len {
                if let Some(obj) = meta.as_object_mut() {
                    obj.remove("package_name");
                }
                raw = serde_json::to_vec(&meta)
                    .map_err(|e| format!("serialize compact metadata failed: {e}"))?;
            }
            if raw.len() > meta_len {
                return Err("wrong_text_vaddr metadata exceeded meta_len".to_string());
            }
            raw.resize(meta_len, b' ');
            copy_slice(&mut buf, meta_off, &raw)?;
            rehash_section_and_header(&mut buf, 160, 288, false)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::ManifestFlipArtifactB3 => {
            let base = rng.choose(bases)?;
            let mut m: Value = serde_json::from_str(&base.manifest_json)
                .map_err(|e| format!("parse manifest failed: {e}"))?;
            let syms = m
                .get_mut("symbols")
                .and_then(Value::as_object_mut)
                .ok_or_else(|| "manifest missing symbols object".to_string())?;
            let keys: Vec<String> = syms.keys().cloned().collect();
            let sym = rng.choose(&keys)?.clone();
            let orig = syms
                .get(&sym)
                .and_then(|v| v.get("artifact_blake3"))
                .and_then(Value::as_str)
                .ok_or_else(|| "missing artifact_blake3".to_string())?
                .to_string();
            let flipped = flip_hex_char(&orig, rng)?;
            if let Some(entry) = syms.get_mut(&sym).and_then(Value::as_object_mut) {
                entry.insert("artifact_blake3".to_string(), Value::String(flipped));
            }
            let manifest_json =
                serde_json::to_string(&m).map_err(|e| format!("serialize manifest: {e}"))?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: base.npkg_bytes.clone(),
                manifest_json,
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::ManifestWrongExecOffset => {
            let base = rng.choose(bases)?;
            let mut m: Value = serde_json::from_str(&base.manifest_json)
                .map_err(|e| format!("parse manifest failed: {e}"))?;
            let syms = m
                .get_mut("symbols")
                .and_then(Value::as_object_mut)
                .ok_or_else(|| "manifest missing symbols object".to_string())?;
            let keys: Vec<String> = syms.keys().cloned().collect();
            let sym = rng.choose(&keys)?.clone();
            let orig = syms
                .get(&sym)
                .and_then(|v| v.get("exec_offset"))
                .and_then(Value::as_u64)
                .ok_or_else(|| "missing exec_offset".to_string())?;
            let delta = rng.gen_range_inclusive(1, 64) as u64;
            if let Some(entry) = syms.get_mut(&sym).and_then(Value::as_object_mut) {
                entry.insert("exec_offset".to_string(), Value::from(orig + delta));
            }
            let manifest_json =
                serde_json::to_string(&m).map_err(|e| format!("serialize manifest: {e}"))?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: base.npkg_bytes.clone(),
                manifest_json,
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::ManifestFlipAbiOrContract => {
            let base = rng.choose(bases)?;
            let mut m: Value = serde_json::from_str(&base.manifest_json)
                .map_err(|e| format!("parse manifest failed: {e}"))?;
            let field = *rng.choose(&["abi_id", "contract_id"])?;
            let orig = m
                .get(field)
                .and_then(Value::as_str)
                .ok_or_else(|| format!("manifest missing {field}"))?
                .to_string();
            let flipped = flip_hex_char(&orig, rng)?;
            if let Some(obj) = m.as_object_mut() {
                obj.insert(field.to_string(), Value::String(flipped));
            }
            let manifest_json =
                serde_json::to_string(&m).map_err(|e| format!("serialize manifest: {e}"))?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: base.npkg_bytes.clone(),
                manifest_json,
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::ManifestV1Downgrade => {
            let base = rng.choose(bases)?;
            let spec_hex = hex_encode(&base.npkg_bytes[16..48]);
            let manifest_json = format!(
                "{{\"schema\":\"noble-pinned-spec-manifest/v1\",\"symbols\":{{\"noble_add_u32\":\"{spec_hex}\"}}}}"
            );
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: base.npkg_bytes.clone(),
                manifest_json,
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::ManifestDuplicateKey => {
            let base = rng.choose(bases)?;
            let dup_m = base.manifest_json.replacen(
                "\"schema\":",
                "\"schema\":\"noble-pinned-spec-manifest/v2\",\"schema\":",
                1,
            );
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: base.npkg_bytes.clone(),
                manifest_json: dup_m,
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::ManifestUnknownField => {
            let base = rng.choose(bases)?;
            let mut m: Value = serde_json::from_str(&base.manifest_json)
                .map_err(|e| format!("parse manifest failed: {e}"))?;
            let val = rng.gen_range_inclusive(1, 999) as u64;
            if let Some(obj) = m.as_object_mut() {
                obj.insert("untrusted_extra_key".to_string(), Value::from(val));
            }
            let manifest_json =
                serde_json::to_string(&m).map_err(|e| format!("serialize manifest: {e}"))?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: base.npkg_bytes.clone(),
                manifest_json,
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::ManifestCorruptJsonSyntax => {
            let base = rng.choose(bases)?;
            let bad_json = *rng.choose(&[
                "{",
                "[]",
                "{\"schema\":",
                "not-json",
                "{\"schema\":\"noble-pinned-spec-manifest/v2\",}",
            ])?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: base.npkg_bytes.clone(),
                manifest_json: bad_json.to_string(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::ManifestExtraOrMissingSymbol => {
            let base = rng.choose(bases)?;
            let mut m: Value = serde_json::from_str(&base.manifest_json)
                .map_err(|e| format!("parse manifest failed: {e}"))?;
            let syms = m
                .get_mut("symbols")
                .and_then(Value::as_object_mut)
                .ok_or_else(|| "manifest missing symbols object".to_string())?;
            if syms.len() > 1 && rng.next_f64() < 0.5 {
                let keys: Vec<String> = syms.keys().cloned().collect();
                let drop_sym = rng.choose(&keys)?.clone();
                syms.remove(&drop_sym);
            } else {
                let first_val = syms
                    .values()
                    .next()
                    .cloned()
                    .ok_or_else(|| "manifest has empty symbols".to_string())?;
                let extra_name = format!("extra_sym_{}", rng.gen_range_inclusive(1, 99));
                syms.insert(extra_name, first_val);
            }
            let manifest_json =
                serde_json::to_string(&m).map_err(|e| format!("serialize manifest: {e}"))?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: base.npkg_bytes.clone(),
                manifest_json,
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::ManifestWrongTargetIsa => {
            let (base, bad_isa) = if rng.next_f64() < 0.7 {
                let b = *rng.choose(&fat_bases)?;
                let isa = *rng.choose(&[
                    None,
                    Some("wasm32"),
                    Some("x86_64-avx512vl"),
                    Some("invalid-isa"),
                ])?;
                (b, isa)
            } else {
                let b = *rng.choose(&single_bases)?;
                let isa = *rng.choose(&[Some("aarch64-neon"), Some("wasm32")])?;
                (b, isa)
            };
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: base.npkg_bytes.clone(),
                manifest_json: base.manifest_json.clone(),
                target_isa: bad_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::ManifestBadWitnessPolicy => {
            let mode = *rng.choose(&[0u8, 1, 2])?;
            let (base, m) = if mode == 0 {
                let b = *rng.choose(&witness_bases)?;
                let mut m: Value = serde_json::from_str(&b.manifest_json)
                    .map_err(|e| format!("parse manifest failed: {e}"))?;
                if let Some(obj) = m.as_object_mut() {
                    obj.insert("witness".to_string(), Value::String("none".to_string()));
                    obj.remove("symbol_receipts_blake3");
                }
                if let Some(syms) = m.get_mut("symbols").and_then(Value::as_object_mut) {
                    for pin in syms.values_mut() {
                        if let Some(pin_obj) = pin.as_object_mut() {
                            pin_obj.remove("spec_id");
                        }
                    }
                }
                (b, m)
            } else if mode == 1 {
                let b = &bases[0]; // v1_single_isa (no witness)
                let mut m: Value = serde_json::from_str(&b.manifest_json)
                    .map_err(|e| format!("parse manifest failed: {e}"))?;
                if let Some(obj) = m.as_object_mut() {
                    obj.insert(
                        "witness".to_string(),
                        Value::String("symbol_receipts".to_string()),
                    );
                    obj.insert(
                        "symbol_receipts_blake3".to_string(),
                        Value::String("aa".repeat(32)),
                    );
                }
                let spec_hex = hex_encode(&b.npkg_bytes[16..48]);
                if let Some(syms) = m.get_mut("symbols").and_then(Value::as_object_mut) {
                    for pin in syms.values_mut() {
                        if let Some(pin_obj) = pin.as_object_mut() {
                            pin_obj.insert("spec_id".to_string(), Value::String(spec_hex.clone()));
                        }
                    }
                }
                (b, m)
            } else {
                let b = witness_bases
                    .iter()
                    .copied()
                    .find(|x| x.manifest_json.contains("symbol_receipts_blake3"))
                    .ok_or_else(|| "missing witness bundle pin base".to_string())?;
                let mut m: Value = serde_json::from_str(&b.manifest_json)
                    .map_err(|e| format!("parse manifest failed: {e}"))?;
                let orig = m
                    .get("symbol_receipts_blake3")
                    .and_then(Value::as_str)
                    .ok_or_else(|| "missing symbol_receipts_blake3".to_string())?
                    .to_string();
                let flipped = flip_hex_char(&orig, rng)?;
                if let Some(obj) = m.as_object_mut() {
                    obj.insert("symbol_receipts_blake3".to_string(), Value::String(flipped));
                }
                (b, m)
            };
            let manifest_json =
                serde_json::to_string(&m).map_err(|e| format!("serialize manifest: {e}"))?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: base.npkg_bytes.clone(),
                manifest_json,
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
        Strategy::WitnessBundleTamperRehash => {
            let base = *rng.choose(&witness_bases)?;
            let mut buf = base.npkg_bytes.clone();
            let wit_off = read_u64_le(&buf, 208)? as usize;
            let wit_len = read_u64_le(&buf, 216)? as usize;
            let mut bundle: Value = serde_json::from_slice(&buf[wit_off..wit_off + wit_len])
                .map_err(|e| format!("parse witness bundle json failed: {e}"))?;
            match *rng.choose(&[0u8, 1, 2])? {
                0 => {
                    let orig = bundle
                        .get("bundle_blake3")
                        .and_then(Value::as_str)
                        .ok_or_else(|| "missing bundle_blake3".to_string())?
                        .to_string();
                    let flipped = flip_hex_char(&orig, rng)?;
                    if let Some(obj) = bundle.as_object_mut() {
                        obj.insert("bundle_blake3".to_string(), Value::String(flipped));
                    }
                }
                1 => {
                    let orig = bundle
                        .get("symbols")
                        .and_then(Value::as_array)
                        .and_then(|a| a.first())
                        .and_then(|s| s.get("spec_id"))
                        .and_then(Value::as_str)
                        .ok_or_else(|| "missing symbols[0].spec_id".to_string())?
                        .to_string();
                    let flipped = flip_hex_char(&orig, rng)?;
                    if let Some(sym0) = bundle
                        .get_mut("symbols")
                        .and_then(Value::as_array_mut)
                        .and_then(|a| a.first_mut())
                        .and_then(Value::as_object_mut)
                    {
                        sym0.insert("spec_id".to_string(), Value::String(flipped));
                    }
                }
                _ => {
                    if let Some(sym0) = bundle
                        .get_mut("symbols")
                        .and_then(Value::as_array_mut)
                        .and_then(|a| a.first_mut())
                        .and_then(Value::as_object_mut)
                    {
                        sym0.insert(
                            "independent_kernel_verified".to_string(),
                            Value::Bool(false),
                        );
                    }
                }
            }
            let raw = serde_json::to_vec(&bundle)
                .map_err(|e| format!("serialize witness bundle failed: {e}"))?;
            if raw.len() > wit_len {
                buf.truncate(wit_off);
                buf.extend_from_slice(&raw);
                let new_total = buf.len() as u64;
                write_u64_le(&mut buf, 216, raw.len() as u64)?;
                write_u64_le(&mut buf, 240, new_total)?;
            } else {
                let mut padded = raw;
                padded.resize(wit_len, b' ');
                copy_slice(&mut buf, wit_off, &padded)?;
            }
            rehash_section_and_header(&mut buf, 208, 384, false)?;
            Ok(FuzzCase {
                case_id: cid,
                strategy: strat_name,
                base_name: base.name,
                npkg_bytes: buf,
                manifest_json: base.manifest_json.clone(),
                target_isa: base.target_isa.map(ToString::to_string),
                expect_accept: false,
                verify_core_expect_accept: None,
            })
        }
    }
}

/// Generate a deterministic batch of differential fuzz cases.
pub fn generate_cases(suite_dir: &Path, seed: u64, count: usize) -> Result<Vec<FuzzCase>, String> {
    let bases = load_base_fixtures(suite_dir)?;
    let mut rng = DetRng::new(seed);
    let mut cases = Vec::with_capacity(count);
    for i in 0..count {
        cases.push(generate_case(i, &mut rng, &bases)?);
    }
    Ok(cases)
}

fn find_go_binary() -> Option<PathBuf> {
    if let Some(p) = find_in_path("go") {
        return Some(p);
    }
    if let Ok(env_go) = env::var("GO_BIN") {
        let p = PathBuf::from(env_go);
        if p.is_file() {
            return Some(p);
        }
    }
    let nix_store = Path::new("/nix/store");
    let entries = fs::read_dir(nix_store).ok()?;
    let mut candidates: Vec<(String, PathBuf)> = Vec::new();
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.contains("-go-1.") && !name.contains("bootstrap") {
            let bin = entry.path().join("bin").join("go");
            if bin.is_file() {
                if let Some((_, ver)) = name.split_once("-go-") {
                    candidates.push((ver.to_string(), bin));
                }
            }
        }
    }
    candidates.sort_by(|a, b| a.0.cmp(&b.0));
    candidates.pop().map(|(_, p)| p)
}

fn resolve_cargo_target_dir(root: &Path) -> Result<PathBuf, String> {
    if let Ok(env_dir) = env::var("CARGO_TARGET_DIR") {
        if !env_dir.is_empty() {
            return Ok(PathBuf::from(env_dir));
        }
    }
    let out = run_capture(
        "cargo",
        &["metadata", "--offline", "--no-deps", "--format-version", "1"],
        Some(root),
        &BTreeMap::new(),
    )?;
    if !out.status.success() {
        return Err(format!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let doc: Value = serde_json::from_slice(&out.stdout)
        .map_err(|e| format!("parse cargo metadata json failed: {e}"))?;
    let dir = doc
        .get("target_directory")
        .and_then(Value::as_str)
        .ok_or_else(|| "cargo metadata missing target_directory".to_string())?;
    Ok(PathBuf::from(dir))
}

fn ensure_witness_check_binary(root: &Path) -> Result<PathBuf, String> {
    let target_dir = resolve_cargo_target_dir(root)?;
    let bin_path = target_dir.join("release").join("noble-witness-check");
    if !bin_path.is_file() {
        run_status(
            "cargo",
            &[
                "build",
                "--offline",
                "--frozen",
                "--release",
                "-p",
                "noble-witness-check",
                "--bin",
                "noble-witness-check",
            ],
            Some(root),
            &BTreeMap::new(),
        )?;
    }
    if !bin_path.is_file() {
        return Err(format!(
            "missing compiled noble-witness-check binary at {}",
            bin_path.display()
        ));
    }
    Ok(bin_path)
}

fn parse_verdicts_map(raw: &[u8], label: &str) -> Result<BTreeMap<String, VerifierVerdict>, String> {
    let list: Vec<VerifierVerdict> = serde_json::from_slice(raw)
        .map_err(|e| format!("failed to parse {label} verdicts JSON: {e}"))?;
    let mut map = BTreeMap::new();
    for v in list {
        map.insert(v.id.clone(), v);
    }
    Ok(map)
}

fn run_python_verifier(
    python_bin: &Path,
    sdk_python_dir: &Path,
    cases_json_path: &Path,
) -> Result<(BTreeMap<String, VerifierVerdict>, f64), String> {
    let t0 = Instant::now();
    let py_script = r#"
import json, sys
from pathlib import Path
import noble_npkg as sdk

cases = json.loads(Path(sys.argv[1]).read_text("utf-8"))
verdicts = []
for c in cases:
    npkg_bytes = Path(c["npkg_path"]).read_bytes()
    manifest_json = Path(c["manifest_path"]).read_text("utf-8")
    target_isa = c["target_isa"]
    try:
        sdk.verify_npkg_with_pinned_manifest(npkg_bytes, manifest_json, target_isa=target_isa)
        verdicts.append({"id": c["id"], "accepted": True, "panicked": False, "code": "", "message": ""})
    except sdk.NpkgError as exc:
        verdicts.append({"id": c["id"], "accepted": False, "panicked": False, "code": exc.code, "message": str(exc)})
    except Exception as exc:
        verdicts.append({"id": c["id"], "accepted": False, "panicked": True, "code": type(exc).__name__, "message": str(exc)})
sys.stdout.write(json.dumps(verdicts))
"#;
    let out = run_capture(
        &python_bin.to_string_lossy(),
        &["-c", py_script, &cases_json_path.to_string_lossy()],
        Some(sdk_python_dir),
        &BTreeMap::new(),
    )?;
    if !out.status.success() {
        return Err(format!(
            "sdk-python batch failed (status {:?}):\n{}\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        ));
    }
    let verdicts = parse_verdicts_map(&out.stdout, "sdk-python")?;
    Ok((verdicts, t0.elapsed().as_secs_f64()))
}

fn run_bun_verifier(
    bun_bin: &Path,
    sdk_bun_dir: &Path,
    cases_json_path: &Path,
) -> Result<(BTreeMap<String, VerifierVerdict>, f64), String> {
    let t0 = Instant::now();
    let bun_script = r#"
import { readFileSync } from "node:fs";
import { verifyNpkgWithPinnedManifest, NpkgError } from "./noble_npkg.ts";
const cases = JSON.parse(readFileSync(process.argv[1], "utf8"));
const verdicts = [];
for (const c of cases) {
  const npkgBytes = new Uint8Array(readFileSync(c.npkg_path));
  const manifestJson = readFileSync(c.manifest_path, "utf8");
  const targetIsa = c.target_isa === null ? undefined : c.target_isa;
  try {
    verifyNpkgWithPinnedManifest(npkgBytes, manifestJson, targetIsa);
    verdicts.push({ id: c.id, accepted: true, panicked: false, code: "", message: "" });
  } catch (err) {
    if (err instanceof NpkgError) {
      verdicts.push({ id: c.id, accepted: false, panicked: false, code: err.code, message: String(err) });
    } else {
      verdicts.push({ id: c.id, accepted: false, panicked: true, code: "CRASH", message: String(err) });
    }
  }
}
process.stdout.write(JSON.stringify(verdicts));
"#;
    let out = run_capture(
        &bun_bin.to_string_lossy(),
        &["-e", bun_script, &cases_json_path.to_string_lossy()],
        Some(sdk_bun_dir),
        &BTreeMap::new(),
    )?;
    if !out.status.success() {
        return Err(format!(
            "sdk-bun batch failed (status {:?}):\n{}\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        ));
    }
    let verdicts = parse_verdicts_map(&out.stdout, "sdk-bun")?;
    Ok((verdicts, t0.elapsed().as_secs_f64()))
}

fn run_go_verifier(
    go_bin: &Path,
    sdk_go_dir: &Path,
    cases_json_path: &Path,
    out_json_path: &Path,
) -> Result<(BTreeMap<String, VerifierVerdict>, f64), String> {
    let t0 = Instant::now();
    let mut extra_env = BTreeMap::new();
    extra_env.insert(
        "NOBLE_DIFF_FUZZ_CASES_JSON".to_string(),
        cases_json_path.to_string_lossy().into_owned(),
    );
    extra_env.insert(
        "NOBLE_DIFF_FUZZ_OUT_JSON".to_string(),
        out_json_path.to_string_lossy().into_owned(),
    );
    let out = run_capture(
        &go_bin.to_string_lossy(),
        &["test", "-count=1", "-run", "^TestDiffFuzzBatch$", "."],
        Some(sdk_go_dir),
        &extra_env,
    )?;
    if !out.status.success() {
        return Err(format!(
            "sdk-go batch failed (status {:?}):\n{}\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        ));
    }
    let raw = fs::read(out_json_path)
        .map_err(|e| format!("failed to read {}: {e}", out_json_path.display()))?;
    let verdicts = parse_verdicts_map(&raw, "sdk-go")?;
    Ok((verdicts, t0.elapsed().as_secs_f64()))
}

fn run_single_witness_check(bin_path: &Path, rec: &BatchCaseRecord) -> Result<VerifierVerdict, String> {
    let mut cmd = Command::new(bin_path);
    cmd.arg("verify-npkg")
        .arg("--npkg")
        .arg(&rec.npkg_path)
        .arg("--pinned-spec-manifest")
        .arg(&rec.manifest_path);
    if let Some(ref isa) = rec.target_isa {
        cmd.arg("--target-isa").arg(isa);
    }
    let out = cmd
        .output()
        .map_err(|e| format!("failed to spawn noble-witness-check: {e}"))?;
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let panicked = out.status.code().is_none() || stderr.contains("panicked at");
    if out.status.success() && !panicked {
        return Ok(VerifierVerdict {
            id: rec.id.clone(),
            accepted: true,
            panicked: false,
            code: String::new(),
            message: String::new(),
        });
    }
    let mut code = String::new();
    for stream in [&stderr, &stdout] {
        let s = stream.trim();
        if s.starts_with('{') {
            if let Ok(v) = serde_json::from_str::<Value>(s) {
                if let Some(c) = v.get("code").and_then(Value::as_str) {
                    if !c.is_empty() {
                        code = c.to_string();
                        break;
                    }
                }
            }
        } else if let Some((prefix, _)) = s.split_once(':') {
            if prefix.starts_with("E_") {
                code = prefix.trim().to_string();
                break;
            }
        }
    }
    if code.is_empty() {
        code = format!(
            "EXIT_{}",
            out.status
                .code()
                .map_or_else(|| "SIGNAL".to_string(), |c| c.to_string())
        );
    }
    let msg: String = stderr.trim().chars().take(200).collect();
    Ok(VerifierVerdict {
        id: rec.id.clone(),
        accepted: false,
        panicked,
        code,
        message: msg,
    })
}

fn run_witness_check_verifier(
    bin_path: &Path,
    case_records: &[BatchCaseRecord],
) -> Result<(BTreeMap<String, VerifierVerdict>, f64), String> {
    let t0 = Instant::now();
    let workers = thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .clamp(2, 8)
        .min(case_records.len().max(1));
    let chunk_size = case_records.len().div_ceil(workers).max(1);

    let results: Result<Vec<Vec<VerifierVerdict>>, String> = thread::scope(|scope| {
        let mut handles = Vec::new();
        for chunk in case_records.chunks(chunk_size) {
            handles.push(scope.spawn(move || {
                let mut local = Vec::with_capacity(chunk.len());
                for rec in chunk {
                    local.push(run_single_witness_check(bin_path, rec)?);
                }
                Ok::<Vec<VerifierVerdict>, String>(local)
            }));
        }
        let mut collected = Vec::with_capacity(handles.len());
        for handle in handles {
            let chunk_res = handle
                .join()
                .map_err(|_| "noble-witness-check worker thread panicked".to_string())??;
            collected.push(chunk_res);
        }
        Ok(collected)
    });

    let mut out = BTreeMap::new();
    for chunk in results? {
        for v in chunk {
            out.insert(v.id.clone(), v);
        }
    }
    Ok((out, t0.elapsed().as_secs_f64()))
}

fn run_verify_core_verifier(cases: &[FuzzCase]) -> (BTreeMap<String, VerifierVerdict>, f64) {
    let t0 = Instant::now();
    let mut out = BTreeMap::new();
    for c in cases {
        let caught = std::panic::catch_unwind(|| verify_npkg_structural_bytes(&c.npkg_bytes));
        let verdict = match caught {
            Ok(Ok(_)) => VerifierVerdict {
                id: c.case_id.clone(),
                accepted: true,
                panicked: false,
                code: String::new(),
                message: String::new(),
            },
            Ok(Err(e)) => VerifierVerdict {
                id: c.case_id.clone(),
                accepted: false,
                panicked: false,
                code: e.code.to_string(),
                message: e.message,
            },
            Err(_) => VerifierVerdict {
                id: c.case_id.clone(),
                accepted: false,
                panicked: true,
                code: "PANIC".to_string(),
                message: "panic in verify_npkg_structural_bytes".to_string(),
            },
        };
        out.insert(c.case_id.clone(), verdict);
    }
    (out, t0.elapsed().as_secs_f64())
}

pub fn run(args: &[String]) -> Result<(), String> {
    let mut seed: u64 = 53;
    let mut num_cases: usize = 250;
    let mut verbose = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print!("{}", usage());
                return Ok(());
            }
            "--seed" => {
                let Some(val) = args.get(i + 1) else {
                    return Err("--seed requires an integer argument".to_string());
                };
                seed = val
                    .parse::<u64>()
                    .map_err(|_| format!("invalid --seed value `{val}`"))?;
                i += 2;
            }
            "--cases" => {
                let Some(val) = args.get(i + 1) else {
                    return Err("--cases requires an integer argument".to_string());
                };
                num_cases = val
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --cases value `{val}`"))?;
                i += 2;
            }
            "--verbose" => {
                verbose = true;
                i += 1;
            }
            other => {
                return Err(format!(
                    "unknown argument `{other}` for diff-fuzz-5-verifiers\n\n{}",
                    usage()
                ));
            }
        }
    }

    if num_cases == 0 {
        return Err("--cases must be >= 1".to_string());
    }

    let python_bin = find_in_path("python3")
        .ok_or_else(|| "Required toolchain binary `python3` not found in PATH".to_string())?;
    let bun_bin = find_in_path("bun")
        .ok_or_else(|| "Required toolchain binary `bun` not found in PATH".to_string())?;
    let go_bin = find_go_binary().ok_or_else(|| {
        "Required toolchain binary `go` not found in PATH (or GO_BIN / /nix/store)".to_string()
    })?;
    if find_in_path("cargo").is_none() {
        return Err("Required toolchain binary `cargo` not found in PATH".to_string());
    }

    let root = repo_root()?;
    let suite_dir = root.join("tests").join("npkg-conformance-v1");
    let sdk_python_dir = root.join("examples").join("sdk-python");
    let sdk_bun_dir = root.join("examples").join("sdk-bun");
    let sdk_go_dir = root.join("examples").join("sdk-go");

    let wall_start = Instant::now();
    let witness_bin = ensure_witness_check_binary(&root)?;
    let cases = generate_cases(&suite_dir, seed, num_cases)?;

    let tmp_guard = TempDirGuard::new("noble-diff-fuzz")?;
    let tmp = tmp_guard.path();
    let mut case_records = Vec::with_capacity(cases.len());
    for c in &cases {
        let npkg_p = tmp.join(format!("{}.npkg", c.case_id));
        let man_p = tmp.join(format!("{}.manifest.json", c.case_id));
        fs::write(&npkg_p, &c.npkg_bytes)
            .map_err(|e| format!("failed to write {}: {e}", npkg_p.display()))?;
        fs::write(&man_p, &c.manifest_json)
            .map_err(|e| format!("failed to write {}: {e}", man_p.display()))?;
        case_records.push(BatchCaseRecord {
            id: c.case_id.clone(),
            npkg_path: npkg_p.to_string_lossy().into_owned(),
            manifest_path: man_p.to_string_lossy().into_owned(),
            target_isa: c.target_isa.clone(),
        });
    }
    let cases_json_path = tmp.join("cases.json");
    let cases_json = serde_json::to_string(&case_records)
        .map_err(|e| format!("failed to serialize cases.json: {e}"))?;
    fs::write(&cases_json_path, cases_json)
        .map_err(|e| format!("failed to write {}: {e}", cases_json_path.display()))?;
    let go_out_path = tmp.join("go_verdicts.json");

    let (py_res, py_sec) = run_python_verifier(&python_bin, &sdk_python_dir, &cases_json_path)?;
    let (bun_res, bun_sec) = run_bun_verifier(&bun_bin, &sdk_bun_dir, &cases_json_path)?;
    let (go_res, go_sec) = run_go_verifier(&go_bin, &sdk_go_dir, &cases_json_path, &go_out_path)?;
    let (wc_res, wc_sec) = run_witness_check_verifier(&witness_bin, &case_records)?;
    let (core_res, core_sec) = run_verify_core_verifier(&cases);

    let mut divergences: Vec<String> = Vec::new();
    let mut panics: Vec<String> = Vec::new();
    let mut false_accepts: Vec<String> = Vec::new();
    let mut false_rejects: Vec<String> = Vec::new();
    let mut positive_count = 0usize;
    let mut mutated_count = 0usize;
    let mut core_structural_checked = 0usize;
    let mut strat_counts: BTreeMap<&'static str, usize> = BTreeMap::new();

    for c in &cases {
        *strat_counts.entry(c.strategy).or_insert(0) += 1;
        if c.expect_accept {
            positive_count += 1;
        } else {
            mutated_count += 1;
        }

        let py_v = py_res
            .get(&c.case_id)
            .ok_or_else(|| format!("missing sdk-python verdict for {}", c.case_id))?;
        let bun_v = bun_res
            .get(&c.case_id)
            .ok_or_else(|| format!("missing sdk-bun verdict for {}", c.case_id))?;
        let go_v = go_res
            .get(&c.case_id)
            .ok_or_else(|| format!("missing sdk-go verdict for {}", c.case_id))?;
        let wc_v = wc_res
            .get(&c.case_id)
            .ok_or_else(|| format!("missing noble-witness-check verdict for {}", c.case_id))?;
        let core_v = core_res
            .get(&c.case_id)
            .ok_or_else(|| format!("missing noble-verify-core verdict for {}", c.case_id))?;

        let hosted = [
            ("sdk-python", py_v),
            ("sdk-bun", bun_v),
            ("sdk-go", go_v),
            ("noble-witness-check", wc_v),
        ];

        for (name, v) in hosted
            .iter()
            .copied()
            .chain(std::iter::once(("noble-verify-core", core_v)))
        {
            if v.panicked {
                panics.push(format!(
                    "{} ({}) [{name}]: code={} msg={}",
                    c.case_id, c.strategy, v.code, v.message
                ));
            }
        }

        let first_acc = hosted[0].1.accepted;
        if hosted.iter().any(|(_, v)| v.accepted != first_acc) {
            let acc_summary: Vec<String> = hosted
                .iter()
                .map(|(n, v)| format!("{n}={}({})", v.accepted, v.code))
                .collect();
            divergences.push(format!(
                "{} ({}, base={}): hosted divergence [{}]",
                c.case_id,
                c.strategy,
                c.base_name,
                acc_summary.join(", ")
            ));
        }

        if let Some(expected_core) = c.verify_core_expect_accept {
            core_structural_checked += 1;
            if core_v.accepted != expected_core {
                divergences.push(format!(
                    "{} ({}, base={}): noble-verify-core={} expected={} code={}",
                    c.case_id, c.strategy, c.base_name, core_v.accepted, expected_core, core_v.code
                ));
            }
        }

        for (name, v) in hosted {
            if !c.expect_accept && v.accepted {
                false_accepts.push(format!("{} ({}) [{name}] FALSE ACCEPT", c.case_id, c.strategy));
            }
            if c.expect_accept && !v.accepted {
                false_rejects.push(format!(
                    "{} ({}) [{name}] FALSE REJECT code={}",
                    c.case_id, c.strategy, v.code
                ));
            }
        }
    }

    let total_sec = wall_start.elapsed().as_secs_f64();
    println!(
        "diff_fuzz_5_verifiers: seed={seed} cases={} \
(positive={positive_count}, mutated={mutated_count}, core_structural_checked={core_structural_checked}) \
divergences={} panics={} false_accepts={} false_rejects={} elapsed={total_sec:.2}s \
[py={py_sec:.2}s bun={bun_sec:.2}s go={go_sec:.2}s witness_check={wc_sec:.2}s verify_core={core_sec:.2}s]",
        cases.len(),
        divergences.len(),
        panics.len(),
        false_accepts.len(),
        false_rejects.len(),
    );

    if verbose {
        for (s, cnt) in &strat_counts {
            println!("  strategy {s}: {cnt}");
        }
    }

    if !divergences.is_empty()
        || !panics.is_empty()
        || !false_accepts.is_empty()
        || !false_rejects.is_empty()
    {
        for item in divergences
            .iter()
            .chain(panics.iter())
            .chain(false_accepts.iter())
            .chain(false_rejects.iter())
            .take(25)
        {
            eprintln!("FAIL: {item}");
        }
        return Err(format!(
            "5-verifier differential fuzz failed: divergences={} panics={} false_accepts={} false_rejects={}",
            divergences.len(),
            panics.len(),
            false_accepts.len(),
            false_rejects.len(),
        ));
    }

    println!(
        "PASS: {}/{} 5-verifier differential fuzz parity (0 divergences, 0 panics, 0 false accepts)",
        cases.len(),
        cases.len()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fuzz_generator_covers_all_45_strategies_and_is_deterministic() {
        let root = repo_root().expect("repo_root");
        let suite_dir = root.join("tests").join("npkg-conformance-v1");
        let cases_a = generate_cases(&suite_dir, 53, 60).expect("generate_cases a");
        let cases_b = generate_cases(&suite_dir, 53, 60).expect("generate_cases b");
        assert_eq!(cases_a.len(), 60);
        assert_eq!(cases_b.len(), 60);

        for (a, b) in cases_a.iter().zip(cases_b.iter()) {
            assert_eq!(a.case_id, b.case_id);
            assert_eq!(a.strategy, b.strategy);
            assert_eq!(a.npkg_bytes, b.npkg_bytes);
            assert_eq!(a.manifest_json, b.manifest_json);
            assert_eq!(a.target_isa, b.target_isa);
            assert_eq!(a.expect_accept, b.expect_accept);
        }

        let covered: BTreeSet<&str> = cases_a.iter().map(|c| c.strategy).collect();
        assert!(covered.contains("valid_positive"));
        for strat in Strategy::ALL {
            assert!(
                covered.contains(strat.name()),
                "missing strategy {}",
                strat.name()
            );
        }
    }

    #[test]
    fn verify_core_structural_parity_on_all_24_structural_strategies() {
        let root = repo_root().expect("repo_root");
        let suite_dir = root.join("tests").join("npkg-conformance-v1");
        let cases = generate_cases(&suite_dir, 53, 60).expect("generate_cases");
        let (verdicts, _) = run_verify_core_verifier(&cases);
        let mut checked = 0usize;
        for c in &cases {
            let v = verdicts.get(&c.case_id).expect("verdict present");
            assert!(!v.panicked, "panic on {} ({})", c.case_id, c.strategy);
            if let Some(expected) = c.verify_core_expect_accept {
                checked += 1;
                assert_eq!(
                    v.accepted, expected,
                    "core mismatch on {} ({}): got {} ({}) expected {}",
                    c.case_id, c.strategy, v.accepted, v.code, expected
                );
            }
        }
        assert!(checked >= 29, "expected >= 5 positive + 24 structural cases, got {checked}");
    }
}
