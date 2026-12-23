#![forbid(unsafe_code)]
//! Real ISA-Refinement `.npkg` v3 Code-Bound Admission Test for Official BLAKE3 7-Round Compression.
//!
//! Closes Fable 5.2 Audit Action 1 (proving end-to-end that `#![no_std]` `NoStdLeanKernel` replays
//! real `X86_64RegAllocSuperoptSem` + `NobleStandardsSpecLib.blake3CompressBytes` machine-byte
//! refinement proofs inside `verify_npkg_v3_and_admit` with `DeltaCodeBinding` +
//! `expected_symbol_spec_ids: Some(...)`, NOT toy `x86ZeroRet` or `dogfoodCodeNonEmpty` stubs):
//! - Round 1 candidate: `blake3CompressV1Chunks` (473 B, `x86_64+avx2`, 468 steps, 8 B stack)
//! - Round 2 superopt winner: `blake3CompressFastChunks` (427 B, `x86_64+avx2+avx512f+avx512vl`, 370 steps, 8 B stack)
//! Both are admitted under the EXACT SAME `blake3.standard.json` dossier `spec_id`, consumer
//! statement `NobleBlake3NpkgV3Contract.Blake3Op1RefinesStd`, and pinned `meaning_closure_blake3`.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use noble_pcc_elf_core::elf64_loader::{
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_DYN,
    EV_CURRENT,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit, NpkgV3AdmissionPolicy, NpkgV3Auth,
    E_NPKG_V3_CODE_BINDING_MISMATCH, E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
    E_NPKG_V3_SPEC_ID_MISMATCH,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_core::pqc_lms::decode_hex;
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

const BLAKE3_STANDARD_SPEC_ID_HEX: &str =
    "4973e829adb2fced0f732fc79c996d7f8f13b91483adc797c3df913898a7bab8";
const BLAKE3_STANDARD_CONTRACT_ID_HEX: &str =
    "10de2e832bba940a76b4f7d84b87573aac6c94ec24c85c2fc5f7d25c4cfa49d9";
const BLAKE3_STANDARD_ABI_ID_HEX: &str =
    "90471cc258e4109edc61884367789b25cafab1d6dbddccdb6fc87102e4407b61";

const SYMBOL_NAME: &str = "noble_blake3_compress";
const BASE_SPEC_PRED: &str = "NobleBlake3NpkgV3Contract.Blake3Op1RefinesStd";
const V1_ROOT: &str = "NobleBlake3NpkgV3Contract.blake3_v1_avx2_op1_refines_std";
const V1_CODE_DEF: &str = "NobleBlake3FastByteProof.blake3CompressV1Chunks";
const FAST_ROOT: &str = "NobleBlake3NpkgV3Contract.blake3_fast_evex_op1_refines_std";
const FAST_CODE_DEF: &str = "NobleBlake3FastByteProof.blake3CompressFastChunks";

const BLAKE3_V1_MACHINE_BYTES: [u8; 473] = [
    0x48, 0x83, 0xfa, 0x01, 0x74, 0x0a, 0x48, 0x83, 0xfa, 0x02, 0x0f, 0x85, 0xc1, 0x01, 0x00, 0x00,
    0xc5, 0x7a, 0x6f, 0x07, 0xc5, 0x7a, 0x6f, 0x4f, 0x10, 0xc5, 0x79, 0x7f, 0xc0, 0xc5, 0x79, 0x7f,
    0xc9, 0x48, 0xb8, 0x67, 0xe6, 0x09, 0x6a, 0x85, 0xae, 0x67, 0xbb, 0xc4, 0xe1, 0xf9, 0x6e, 0xd0,
    0x48, 0xb8, 0x72, 0xf3, 0x6e, 0x3c, 0x3a, 0xf5, 0x4f, 0xa5, 0xc4, 0x61, 0xf9, 0x6e, 0xd0, 0xc4,
    0xc1, 0x69, 0x6c, 0xd2, 0xc5, 0xfa, 0x6f, 0x5f, 0x20, 0xc5, 0x7a, 0x6f, 0x16, 0xc5, 0x7a, 0x6f,
    0x5e, 0x10, 0xc5, 0x7a, 0x6f, 0x66, 0x20, 0xc5, 0x7a, 0x6f, 0x6e, 0x30, 0xc4, 0xc1, 0x28, 0xc6,
    0xe3, 0x88, 0xc4, 0xc1, 0x28, 0xc6, 0xeb, 0xdd, 0xc4, 0xc1, 0x18, 0xc6, 0xf5, 0x88, 0xc4, 0xc1,
    0x18, 0xc6, 0xfd, 0xdd, 0xb8, 0x07, 0x00, 0x00, 0x00, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xf9, 0xfe,
    0xc4, 0xc5, 0xe1, 0xef, 0xd8, 0xc5, 0xa9, 0x72, 0xd3, 0x10, 0xc5, 0xe1, 0x72, 0xf3, 0x10, 0xc5,
    0xa9, 0xeb, 0xdb, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xa9, 0x72, 0xd1, 0x0c,
    0xc5, 0xf1, 0x72, 0xf1, 0x14, 0xc5, 0xa9, 0xeb, 0xc9, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xf9, 0xfe,
    0xc5, 0xc5, 0xe1, 0xef, 0xd8, 0xc5, 0xa9, 0x72, 0xd3, 0x08, 0xc5, 0xe1, 0x72, 0xf3, 0x18, 0xc5,
    0xa9, 0xeb, 0xdb, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xa9, 0x72, 0xd1, 0x07,
    0xc5, 0xf1, 0x72, 0xf1, 0x19, 0xc5, 0xa9, 0xeb, 0xc9, 0xc5, 0xf9, 0x70, 0xc9, 0x39, 0xc5, 0xf9,
    0x70, 0xd2, 0x4e, 0xc5, 0xf9, 0x70, 0xdb, 0x93, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xf9, 0xfe, 0xc6,
    0xc5, 0xe1, 0xef, 0xd8, 0xc5, 0xa9, 0x72, 0xd3, 0x10, 0xc5, 0xe1, 0x72, 0xf3, 0x10, 0xc5, 0xa9,
    0xeb, 0xdb, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xa9, 0x72, 0xd1, 0x0c, 0xc5,
    0xf1, 0x72, 0xf1, 0x14, 0xc5, 0xa9, 0xeb, 0xc9, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xf9, 0xfe, 0xc7,
    0xc5, 0xe1, 0xef, 0xd8, 0xc5, 0xa9, 0x72, 0xd3, 0x08, 0xc5, 0xe1, 0x72, 0xf3, 0x18, 0xc5, 0xa9,
    0xeb, 0xdb, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xa9, 0x72, 0xd1, 0x07, 0xc5,
    0xf1, 0x72, 0xf1, 0x19, 0xc5, 0xa9, 0xeb, 0xc9, 0xc5, 0xf9, 0x70, 0xc9, 0x93, 0xc5, 0xf9, 0x70,
    0xd2, 0x4e, 0xc5, 0xf9, 0x70, 0xdb, 0x39, 0xc5, 0x58, 0xc6, 0xd5, 0xd9, 0xc5, 0x48, 0xc6, 0xdf,
    0x69, 0xc5, 0x58, 0xc6, 0xe5, 0x83, 0xc4, 0xc1, 0x79, 0x70, 0xe2, 0x78, 0xc4, 0x41, 0x18, 0xc6,
    0xd3, 0x84, 0xc4, 0x41, 0x18, 0xc6, 0xe3, 0xde, 0xc4, 0xc1, 0x79, 0x70, 0xea, 0xd8, 0xc5, 0x18,
    0xc6, 0xd7, 0xc8, 0xc5, 0x98, 0xc6, 0xfe, 0x37, 0xc5, 0x79, 0x7f, 0xd6, 0x83, 0xe8, 0x01, 0x0f,
    0x85, 0xe4, 0xfe, 0xff, 0xff, 0xc5, 0xf9, 0xef, 0xc2, 0xc5, 0xf1, 0xef, 0xcb, 0xc5, 0xfa, 0x7f,
    0x46, 0x40, 0xc5, 0xfa, 0x7f, 0x4e, 0x50, 0x48, 0x83, 0xfa, 0x01, 0x75, 0x1b, 0xc5, 0xb9, 0xef,
    0xd2, 0xc5, 0xb1, 0xef, 0xdb, 0xc5, 0xfa, 0x7f, 0x56, 0x60, 0xc5, 0xfa, 0x7f, 0x5e, 0x70, 0xc5,
    0xf8, 0x77, 0xb8, 0x40, 0x00, 0x00, 0x00, 0xc3, 0xc5, 0xf8, 0x77, 0xb8, 0x20, 0x00, 0x00, 0x00,
    0xc3, 0x48, 0xc7, 0xc0, 0xd4, 0xff, 0xff, 0xff, 0xc3,
];

const BLAKE3_FAST_MACHINE_BYTES: [u8; 427] = [
    0x48, 0x83, 0xfa, 0x01, 0x74, 0x0a, 0x48, 0x83, 0xfa, 0x02, 0x0f, 0x85, 0x93, 0x01, 0x00, 0x00,
    0xc5, 0x7a, 0x6f, 0x07, 0xc5, 0x7a, 0x6f, 0x4f, 0x10, 0xc5, 0x79, 0x7f, 0xc0, 0xc5, 0x79, 0x7f,
    0xc9, 0x48, 0xb8, 0x67, 0xe6, 0x09, 0x6a, 0x85, 0xae, 0x67, 0xbb, 0xc4, 0xe1, 0xf9, 0x6e, 0xd0,
    0x48, 0xb8, 0x72, 0xf3, 0x6e, 0x3c, 0x3a, 0xf5, 0x4f, 0xa5, 0xc4, 0x61, 0xf9, 0x6e, 0xd0, 0xc4,
    0xc1, 0x69, 0x6c, 0xd2, 0xc5, 0xfa, 0x6f, 0x5f, 0x20, 0xc5, 0x7a, 0x6f, 0x16, 0xc5, 0x7a, 0x6f,
    0x5e, 0x10, 0xc5, 0x7a, 0x6f, 0x66, 0x20, 0xc5, 0x7a, 0x6f, 0x6e, 0x30, 0xc4, 0xc1, 0x28, 0xc6,
    0xe3, 0x88, 0xc4, 0xc1, 0x28, 0xc6, 0xeb, 0xdd, 0xc4, 0xc1, 0x18, 0xc6, 0xf5, 0x88, 0xc4, 0xc1,
    0x18, 0xc6, 0xfd, 0xdd, 0xb8, 0x07, 0x00, 0x00, 0x00, 0xc5, 0xf9, 0xfe, 0xc4, 0xc5, 0xf9, 0xfe,
    0xc1, 0xc5, 0xe1, 0xef, 0xd8, 0x62, 0xf1, 0x65, 0x08, 0x72, 0xc3, 0x10, 0xc5, 0xe9, 0xfe, 0xd3,
    0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xf9, 0xfe, 0xc5, 0x62, 0xf1, 0x75, 0x08, 0x72, 0xc1, 0x0c, 0xc5,
    0xf9, 0xfe, 0xc1, 0xc5, 0xe1, 0xef, 0xd8, 0x62, 0xf1, 0x65, 0x08, 0x72, 0xc3, 0x08, 0xc5, 0xf9,
    0x70, 0xc0, 0x93, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf9, 0x70, 0xdb, 0x4e, 0xc5, 0xf1, 0xef, 0xca,
    0xc5, 0xf9, 0x70, 0xd2, 0x39, 0xc5, 0x58, 0xc6, 0xd5, 0xd9, 0xc5, 0x58, 0xc6, 0xe5, 0x83, 0xc5,
    0x79, 0x70, 0xee, 0x93, 0x62, 0xf1, 0x75, 0x08, 0x72, 0xc1, 0x07, 0xc5, 0x91, 0xfe, 0xc0, 0xc5,
    0x79, 0x70, 0xf7, 0x93, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xe1, 0xef, 0xd8, 0x62, 0xf1, 0x65, 0x08,
    0x72, 0xc3, 0x10, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0x48, 0xc6, 0xdf, 0x69, 0xc4, 0xc1, 0x79, 0x70,
    0xe2, 0x78, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0x89, 0xfe, 0xc0, 0x62, 0xf1, 0x75, 0x08, 0x72, 0xc1,
    0x0c, 0xc4, 0x41, 0x18, 0xc6, 0xd3, 0x84, 0xc4, 0x41, 0x18, 0xc6, 0xe3, 0xde, 0xc5, 0xf9, 0xfe,
    0xc1, 0xc5, 0xe1, 0xef, 0xd8, 0x62, 0xf1, 0x65, 0x08, 0x72, 0xc3, 0x08, 0xc4, 0xc1, 0x79, 0x70,
    0xea, 0xd8, 0xc5, 0xf9, 0x70, 0xc0, 0x39, 0xc5, 0x18, 0xc6, 0xd7, 0xc8, 0xc5, 0x98, 0xc6, 0xfe,
    0x37, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf9, 0x70, 0xdb, 0x4e, 0xc5, 0x79, 0x7f, 0xd6, 0xc5, 0xf1,
    0xef, 0xca, 0xc5, 0xf9, 0x70, 0xd2, 0x93, 0x62, 0xf1, 0x75, 0x08, 0x72, 0xc1, 0x07, 0x83, 0xe8,
    0x01, 0x0f, 0x85, 0x12, 0xff, 0xff, 0xff, 0xc5, 0xf9, 0xef, 0xc2, 0xc5, 0xf1, 0xef, 0xcb, 0xc5,
    0xfa, 0x7f, 0x46, 0x40, 0xc5, 0xfa, 0x7f, 0x4e, 0x50, 0x48, 0x83, 0xfa, 0x01, 0x75, 0x1b, 0xc5,
    0xb9, 0xef, 0xd2, 0xc5, 0xb1, 0xef, 0xdb, 0xc5, 0xfa, 0x7f, 0x56, 0x60, 0xc5, 0xfa, 0x7f, 0x5e,
    0x70, 0xc5, 0xf8, 0x77, 0xb8, 0x40, 0x00, 0x00, 0x00, 0xc3, 0xc5, 0xf8, 0x77, 0xb8, 0x20, 0x00,
    0x00, 0x00, 0xc3, 0x48, 0xc7, 0xc0, 0xd4, 0xff, 0xff, 0xff, 0xc3,
];

fn hex32(s: &str) -> [u8; 32] {
    let bytes = decode_hex(s).expect("valid 64-hex");
    let mut out = [0u8; 32];
    out.copy_from_slice(&bytes);
    out
}

fn lean_bin(tool: &str) -> PathBuf {
    if let Ok(dir) = std::env::var("NOBLE_TOOLCHAIN_DIR") {
        let p = PathBuf::from(dir.trim()).join(tool);
        if p.is_file() {
            return p;
        }
    }
    if let Ok(dir) = std::env::var("NOBLE_LEAN_BIN_DIR") {
        let p = PathBuf::from(dir.trim()).join(tool);
        if p.is_file() {
            return p;
        }
    }
    PathBuf::from(tool)
}

fn minimal_x86_elf(code_len: usize) -> Vec<u8> {
    let phentsize = usize::from(ELF64_PHENTSIZE);
    let mut elf = vec![0u8; ELF64_EHDR_SIZE + phentsize];
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    elf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
    elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
    elf[56..58].copy_from_slice(&1u16.to_le_bytes());
    // PT_LOAD covering ONLY the exact executable code bytes starting at `code_off`.
    let p = ELF64_EHDR_SIZE;
    let code_off = (ELF64_EHDR_SIZE + phentsize) as u64;
    let code_u64 = code_len as u64;
    elf[p..p + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    elf[p + 4..p + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    elf[p + 8..p + 16].copy_from_slice(&code_off.to_le_bytes());
    elf[p + 16..p + 24].copy_from_slice(&(0x1000u64 + code_off).to_le_bytes());
    elf[p + 24..p + 32].copy_from_slice(&(0x1000u64 + code_off).to_le_bytes());
    elf[p + 32..p + 40].copy_from_slice(&code_u64.to_le_bytes());
    elf[p + 40..p + 48].copy_from_slice(&code_u64.to_le_bytes());
    elf[p + 48..p + 56].copy_from_slice(&0x1000u64.to_le_bytes());
    elf
}

fn build_single_symbol_npkg_v3(
    isa: NpkgCoreIsaProfile,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    code: &[u8],
    target_root: &str,
    nld1: &[u8],
) -> (Vec<u8>, [u8; 32]) {
    let mut payload = minimal_x86_elf(code.len());
    payload.extend_from_slice(code);
    let payload_blake3 = *blake3::hash(&payload).as_bytes();
    let sym = NpkgV3BuildSymbol {
        name: SYMBOL_NAME,
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes: 8,
        isa_profile: isa,
        spec_id,
        target_root,
        nld1_bytes: nld1,
    };
    let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: b"{\"standard\":\"blake3\",\"proof\":\"NobleBlake3NpkgV3Contract\"}",
        exec_text_bytes: code,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build .npkg v3");
    (npkg, payload_blake3)
}

fn ensure_blake3_oleans(proofs_dir: &Path) -> PathBuf {
    let modules = [
        "NobleMemSem",
        "X86_64MemSem",
        "X86_64LoopInv",
        "X86_64Avx2Sem",
        "X86_64Fnv1aSem",
        "X86_64MemEqSem",
        "X86_64CksumSem",
        "X86_64RespIndexSem",
        "X86_64CallLinkSem",
        "X86_64StoreWorldSem",
        "X86_64RegAllocSem",
        "X86_64RegAllocLinkedSem",
        "X86_64RegAllocSuperoptSem",
        "NobleBlake3FastByteProof",
        "NobleStandardsSpecLib",
        "NobleBlake3NpkgV3Contract",
    ];
    let mut h = blake3::Hasher::new();
    h.update(b"noble-blake3-foundry-olean-cache/v1\0");
    for m in modules {
        let raw = std::fs::read(proofs_dir.join(format!("{m}.lean"))).expect("read lean module");
        h.update(m.as_bytes());
        h.update(&[0u8]);
        h.update(&raw);
    }
    let key = &h.finalize().to_hex()[..16];
    let cache_dir = std::env::temp_dir().join(format!("noble-blake3-foundry-oleans-{key}"));
    std::fs::create_dir_all(&cache_dir).expect("create olean cache dir");
    let lean = lean_bin("lean");
    for m in modules {
        let out_olean = cache_dir.join(format!("{m}.olean"));
        if out_olean.is_file() {
            continue;
        }
        let src = proofs_dir.join(format!("{m}.lean"));
        let res = Command::new(&lean)
            .env("LEAN_PATH", &cache_dir)
            .arg("-R")
            .arg(proofs_dir)
            .arg("-o")
            .arg(&out_olean)
            .arg(&src)
            .output()
            .expect("invoke lean 4.35");
        assert!(
            res.status.success(),
            "lean compile {m} failed:\n{}\n{}",
            String::from_utf8_lossy(&res.stdout),
            String::from_utf8_lossy(&res.stderr)
        );
    }
    cache_dir
}

fn export_roots(olean_dir: &Path, module: &str, roots: &[&str]) -> Vec<u8> {
    let exporter = lean_bin("leanexport");
    let mut cmd = Command::new(&exporter);
    cmd.env("LEAN_PATH", olean_dir).arg(module).arg("--");
    for r in roots {
        cmd.arg(r);
    }
    let out = cmd.output().expect("invoke leanexport");
    assert!(
        out.status.success(),
        "leanexport {module} {:?} failed:\n{}",
        roots,
        String::from_utf8_lossy(&out.stderr)
    );
    out.stdout
}

#[test]
fn real_blake3_v1_avx2_and_fast_evex_admit_via_nostd_lean_kernel_npkg_v3() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let proofs_dir = repo_root.join("verification/gpu-lower/proofs");
    let olean_dir = ensure_blake3_oleans(&proofs_dir);

    let t0 = Instant::now();
    let base_ndjson = export_roots(&olean_dir, "NobleBlake3NpkgV3Contract", &[BASE_SPEC_PRED]);
    let v1_ndjson = export_roots(&olean_dir, "NobleBlake3NpkgV3Contract", &[V1_ROOT]);
    let fast_ndjson = export_roots(&olean_dir, "NobleBlake3NpkgV3Contract", &[FAST_ROOT]);
    let export_ms = t0.elapsed().as_millis();

    let t_cp = Instant::now();
    let limits = KernelCheckLimits {
        max_steps: 250_000_000,
        max_depth: 512,
        max_expr_nodes: 8_000_000,
        max_decls: 100_000,
    };
    let checkpoint = checkpoint_base_env(
        &base_ndjson,
        BaseCheckpointRoots::AllDeclsInDag,
        64 * 1024 * 1024,
        &limits,
    )
    .expect("checkpoint NobleBlake3NpkgV3Contract.Blake3Op1RefinesStd base");
    let cp_ms = t_cp.elapsed().as_millis();

    let v1_text = String::from_utf8(v1_ndjson).expect("v1 utf8");
    let fast_text = String::from_utf8(fast_ndjson).expect("fast utf8");
    let v1_nld1 = encode_delta_from_text_export(
        &v1_text,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode V1 NLD1 delta");
    let fast_nld1 = encode_delta_from_text_export(
        &fast_text,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode Fast NLD1 delta");

    eprintln!(
        "[REAL-BLAKE3-NPKG-V3] export={export_ms}ms checkpoint={cp_ms}ms base_ndjson={}B v1_nld1={}B fast_nld1={}B",
        base_ndjson.len(),
        v1_nld1.len(),
        fast_nld1.len(),
    );

    let spec_id = hex32(BLAKE3_STANDARD_SPEC_ID_HEX);
    let contract_id = hex32(BLAKE3_STANDARD_CONTRACT_ID_HEX);
    let abi_id = hex32(BLAKE3_STANDARD_ABI_ID_HEX);

    // Derive meaning closure pins for V1 and Fast statements (since Blake3Op1RefinesStd is in base,
    // both statements reach zero untrusted delta definitions except their codeChunks!).
    let v1_stmt = OptionBNoStdExprAst::App(
        Box::new(OptionBNoStdExprAst::Const(BASE_SPEC_PRED.to_string())),
        Box::new(OptionBNoStdExprAst::Const(V1_CODE_DEF.to_string())),
    );
    let fast_stmt = OptionBNoStdExprAst::App(
        Box::new(OptionBNoStdExprAst::Const(BASE_SPEC_PRED.to_string())),
        Box::new(OptionBNoStdExprAst::Const(FAST_CODE_DEF.to_string())),
    );

    // Derive meaning closure pins strictly from neutral consumer placeholder defs (`:= []`),
    // NEVER from the candidate proofs being admitted.
    let derive_placeholder_pin = |short_name: &str, full_name: &str, stmt: &OptionBNoStdExprAst| {
        let tag = format!("NobleBlake3TestPin_{short_name}");
        let ph_src = format!(
            "namespace NobleBlake3FastByteProof\ndef {short_name} : List (List UInt8) := []\nend NobleBlake3FastByteProof\n"
        );
        let ph_lean = olean_dir.join(format!("{tag}.lean"));
        let ph_olean = olean_dir.join(format!("{tag}.olean"));
        std::fs::write(&ph_lean, ph_src).expect("write placeholder lean");
        let out = Command::new(lean_bin("lean"))
            .env("LEAN_PATH", &olean_dir)
            .arg("-R")
            .arg(&olean_dir)
            .arg("-o")
            .arg(&ph_olean)
            .arg(&ph_lean)
            .output()
            .expect("compile placeholder lean");
        assert!(out.status.success(), "placeholder lean compile failed");
        let ph_ndjson = export_roots(&olean_dir, &tag, &[full_name]);
        let ph_text = String::from_utf8(ph_ndjson).expect("placeholder utf8");
        let ph_nld1 = encode_delta_from_text_export(
            &ph_text,
            checkpoint.base_decl_names(),
            checkpoint.closure_blake3(),
        )
        .expect("encode placeholder NLD1");
        derive_delta_meaning_closure_blake3(
            &checkpoint,
            &ph_nld1,
            stmt,
            full_name,
            ByteListLayout::ChunkedListU8,
            limits,
        )
        .expect("derive neutral placeholder meaning pin")
    };
    let v1_meaning_pin = derive_placeholder_pin("blake3CompressV1Chunks", V1_CODE_DEF, &v1_stmt);
    let fast_meaning_pin =
        derive_placeholder_pin("blake3CompressFastChunks", FAST_CODE_DEF, &fast_stmt);

    // Pack real .npkg v3 containers for V1 (473 B AVX2) and Fast (427 B AVX-512 EVEX).
    let (v1_npkg, v1_payload_b3) = build_single_symbol_npkg_v3(
        NpkgCoreIsaProfile::X86_64Avx2,
        spec_id,
        contract_id,
        abi_id,
        &BLAKE3_V1_MACHINE_BYTES,
        V1_ROOT,
        &v1_nld1,
    );
    let (fast_npkg, fast_payload_b3) = build_single_symbol_npkg_v3(
        NpkgCoreIsaProfile::X86_64Avx512Vl,
        spec_id,
        contract_id,
        abi_id,
        &BLAKE3_FAST_MACHINE_BYTES,
        FAST_ROOT,
        &fast_nld1,
    );

    // 1. Admit V1 (473 B AVX2) through verify_npkg_v3_and_admit with real NoStdLeanKernel CIC replay!
    let v1_key = ("x86_64-avx2".to_string(), SYMBOL_NAME.to_string());
    let mut v1_specs = BTreeMap::new();
    v1_specs.insert(v1_key.clone(), spec_id);
    let mut v1_stmts = BTreeMap::new();
    v1_stmts.insert(v1_key.clone(), v1_stmt.clone());
    let mut v1_bindings = BTreeMap::new();
    v1_bindings.insert(
        v1_key,
        DeltaCodeBinding {
            code_def: V1_CODE_DEF.to_string(),
            code_layout: ByteListLayout::ChunkedListU8,
            meaning_closure_blake3: v1_meaning_pin,
        },
    );
    let v1_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(spec_id),
        expected_exec_text_blake3: Some(*blake3::hash(&BLAKE3_V1_MACHINE_BYTES).as_bytes()),
        expected_artifact_blake3: Some(v1_payload_b3),
    };
    let v1_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &checkpoint,
        expected_symbol_spec_ids: Some(&v1_specs),
        expected_statements: &v1_stmts,
        symbol_bindings: &v1_bindings,
        limits,
    };
    let t_v1 = Instant::now();
    let admitted_v1 = verify_npkg_v3_and_admit(&v1_npkg, &v1_auth, &v1_policy)
        .expect("V1 473 B AVX2 BLAKE3 MUST admit via live NoStdLeanKernel CIC replay");
    let v1_ms = t_v1.elapsed().as_millis();
    assert!(admitted_v1.view().admitted());
    assert!(admitted_v1.view().code_bound());
    assert!(admitted_v1.view().statement_bound());

    // 2. Admit Fast (427 B AVX-512 EVEX) through verify_npkg_v3_and_admit!
    let fast_key = ("x86_64-avx512vl".to_string(), SYMBOL_NAME.to_string());
    let mut fast_specs = BTreeMap::new();
    fast_specs.insert(fast_key.clone(), spec_id);
    let mut fast_stmts = BTreeMap::new();
    fast_stmts.insert(fast_key.clone(), fast_stmt.clone());
    let mut fast_bindings = BTreeMap::new();
    fast_bindings.insert(
        fast_key.clone(),
        DeltaCodeBinding {
            code_def: FAST_CODE_DEF.to_string(),
            code_layout: ByteListLayout::ChunkedListU8,
            meaning_closure_blake3: fast_meaning_pin,
        },
    );
    let fast_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(spec_id),
        expected_exec_text_blake3: Some(*blake3::hash(&BLAKE3_FAST_MACHINE_BYTES).as_bytes()),
        expected_artifact_blake3: Some(fast_payload_b3),
    };
    let fast_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &checkpoint,
        expected_symbol_spec_ids: Some(&fast_specs),
        expected_statements: &fast_stmts,
        symbol_bindings: &fast_bindings,
        limits,
    };
    let t_fast = Instant::now();
    let admitted_fast = verify_npkg_v3_and_admit(&fast_npkg, &fast_auth, &fast_policy)
        .expect("Fast 427 B AVX-512 EVEX BLAKE3 MUST admit via live NoStdLeanKernel CIC replay");
    let fast_ms = t_fast.elapsed().as_millis();
    assert!(admitted_fast.view().admitted());
    assert!(admitted_fast.view().code_bound());
    assert!(admitted_fast.view().statement_bound());

    eprintln!(
        "[REAL-BLAKE3-NPKG-V3 PASS] V1(473B AVX2) replayed in {v1_ms}ms | Fast(427B AVX-512 EVEX) replayed in {fast_ms}ms!"
    );

    // 3. Negative control A: 1-bit flip in Fast 427 B machine code -> E_NPKG_V3_CODE_BINDING_MISMATCH!
    let mut tampered_code = BLAKE3_FAST_MACHINE_BYTES;
    tampered_code[100] ^= 0x01;
    let (tampered_npkg, tampered_payload_b3) = build_single_symbol_npkg_v3(
        NpkgCoreIsaProfile::X86_64Avx512Vl,
        spec_id,
        contract_id,
        abi_id,
        &tampered_code,
        FAST_ROOT,
        &fast_nld1,
    );
    let tampered_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(spec_id),
        expected_exec_text_blake3: Some(*blake3::hash(&tampered_code).as_bytes()),
        expected_artifact_blake3: Some(tampered_payload_b3),
    };
    let err_tamper = verify_npkg_v3_and_admit(&tampered_npkg, &tampered_auth, &fast_policy)
        .expect_err("1-bit tampered BLAKE3 RX bytes MUST fail closed");
    assert_eq!(err_tamper.code, E_NPKG_V3_CODE_BINDING_MISMATCH);

    // 4. Negative control B: wrong spec_id -> E_NPKG_V3_SPEC_ID_MISMATCH!
    let mut wrong_specs = BTreeMap::new();
    let mut bad_spec = spec_id;
    bad_spec[0] ^= 0xFF;
    wrong_specs.insert(fast_key.clone(), bad_spec);
    let wrong_spec_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &checkpoint,
        expected_symbol_spec_ids: Some(&wrong_specs),
        expected_statements: &fast_stmts,
        symbol_bindings: &fast_bindings,
        limits,
    };
    let err_spec = verify_npkg_v3_and_admit(&fast_npkg, &fast_auth, &wrong_spec_policy)
        .expect_err("wrong spec_id MUST fail closed");
    assert_eq!(err_spec.code, E_NPKG_V3_SPEC_ID_MISMATCH);

    // 5. Negative control C: wrong meaning_closure_blake3 -> E_NPKG_V3_MEANING_CLOSURE_MISMATCH!
    let mut bad_meaning = fast_meaning_pin;
    bad_meaning[0] ^= 0xAA;
    let mut bad_bindings = BTreeMap::new();
    bad_bindings.insert(
        fast_key,
        DeltaCodeBinding {
            code_def: FAST_CODE_DEF.to_string(),
            code_layout: ByteListLayout::ChunkedListU8,
            meaning_closure_blake3: bad_meaning,
        },
    );
    let wrong_meaning_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &checkpoint,
        expected_symbol_spec_ids: Some(&fast_specs),
        expected_statements: &fast_stmts,
        symbol_bindings: &bad_bindings,
        limits,
    };
    let err_meaning = verify_npkg_v3_and_admit(&fast_npkg, &fast_auth, &wrong_meaning_policy)
        .expect_err("wrong meaning closure pin MUST fail closed");
    assert_eq!(err_meaning.code, E_NPKG_V3_MEANING_CLOSURE_MISMATCH);
}
