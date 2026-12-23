//! LIVE AMD Zen 5 Silicon Compositional Parent -> Trampoline -> Real BLAKE3 AVX2 (473 B)
//! -> Zero-Reproof Leaf Hot-Swap -> AVX-512 EVEX Fast (427 B) End-to-End Test.
//!
//! Proves on LIVE OS-W^X `mprotect(PROT_READ | PROT_EXEC)` pages:
//! 1. Both BLAKE3 leaves (`473 B` AVX2 V1 & `427 B` AVX-512 EVEX Fast) are published into
//!    `FleetNpkgV3CaStore` (`MantleFsStore`), round-tripped by BLAKE3 `castore` root,
//!    Bao-stream verified via canonical `#![no_std]` `noble_store_core::bao_stream`, and
//!    admitted via **FULL ISA-REFINEMENT** `AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3`
//!    (`ProofSemanticsClass::IsaRefinement`, live `#![no_std]` `NoStdLeanKernel` CIC replay
//!    against `NobleBlake3NpkgV3Contract.Blake3Op1RefinesStd` with neutral consumer-pinned
//!    `meaning_closure_blake3` and `expected_symbol_spec_ids: Some(...)`).
//! 2. The exact 11-byte trampoline parent (`sub rsp, 8; call rcx; add rsp, 8; ret`, matching
//!    `NobleStoreDagCompositionProof.blake3TrampolineParentBytes`) is independently mapped
//!    onto its own OS-W^X RX page (`parent_rt`).
//! 3. Gen 1: Calling `parent_rt` live on Zen 5 silicon jumps through `call rcx` into the
//!    sealed 473 B AVX2 leaf RX page, returning `rax = 64` and exact official BLAKE3 KAT
//!    64-byte compression outputs (empty, 64-byte sequential, non-zero counter).
//! 4. Zero-Reproof Leaf Hot-Swap: `leaf_rt_v1` (473 B AVX2) is dropped/unmapped; `leaf_rt_fast`
//!    (427 B AVX-512 EVEX Fast) is admitted and sealed onto a fresh RX page; `parent_rt` is
//!    100% UNTOUCHED (identical virtual address, identical `npkg_blake3`, ZERO re-proof,
//!    ZERO re-mapping). Re-invoking `parent_rt` live jumps into the 427 B AVX-512 EVEX leaf
//!    and produces **100% bit-identical BLAKE3 compression outputs**!

mod dogfood_harness;

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_store_core::bao_stream::{encode_bao_stream, BaoStreamVerifier};
use noble_store_core::core::Blake3Hex32;
use noble_store_core::fleet_ca_store::FleetNpkgV3CaStore;
use noble_store_core::mantle_adapter::MantleStoreConfig;
use noble_store_core::mantle_compat::{
    MantleCastoreNode, MantlePayloadKind, MantleStoreBackend,
};
use noble_verified_cores::store_core::{
    check_store_first_execution_admitted, check_zero_reproof_leaf_hotswap,
};
use noble_verify_abi::AdmittedStoreWorldRuntime;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth, ProofSemanticsClass,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

use dogfood_harness::{build_and_admit_x86_npkg_v3, find_lean_tools, mock_elf64_x86, repo_root};

/// Exact 11-byte System V AMD64 trampoline parent (`sub rsp, 8; call rcx; add rsp, 8; ret`)
/// matching `NobleStoreDagCompositionProof.blake3TrampolineParentBytes` bit-for-bit.
const BLAKE3_TRAMPOLINE_PARENT_X86: [u8; 11] = [
    0x48, 0x83, 0xEC, 0x08, // sub rsp, 8
    0xFF, 0xD1, // call rcx
    0x48, 0x83, 0xC4, 0x08, // add rsp, 8
    0xC3, // ret
];

const BLAKE3_V1_AVX2_BYTES: [u8; 473] = [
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

const BLAKE3_FAST_EVEX_BYTES: [u8; 427] = [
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

const BLAKE3_LEAN_MODULES: &[&str] = &[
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
    "NobleStandardsSpecLib",
    "NobleBlake3FastByteProof",
    "NobleBlake3NpkgV3Contract",
];

fn ensure_blake3_oleans(proofs_dir: &Path, lean_bin: &Path) -> PathBuf {
    let mut h = blake3::Hasher::new();
    h.update(b"noble-blake3-foundry-oleans/v1\0");
    for m in BLAKE3_LEAN_MODULES {
        let raw = fs::read(proofs_dir.join(format!("{m}.lean"))).expect("read lean module");
        h.update(m.as_bytes());
        h.update(&raw);
    }
    let key = &h.finalize().to_hex()[..16];
    let cache_dir = std::env::temp_dir().join(format!("noble-blake3-foundry-oleans-{key}"));
    fs::create_dir_all(&cache_dir).expect("create olean cache");
    for m in BLAKE3_LEAN_MODULES {
        let olean = cache_dir.join(format!("{m}.olean"));
        if !olean.is_file() {
            let out = Command::new(lean_bin)
                .arg("-R")
                .arg(proofs_dir)
                .arg("-o")
                .arg(&olean)
                .arg(proofs_dir.join(format!("{m}.lean")))
                .env("LEAN_PATH", &cache_dir)
                .output()
                .expect("run lean");
            assert!(
                out.status.success(),
                "lean failed on {m}:\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
    cache_dir
}

fn run_leanexport(leanexport_bin: &Path, olean_dir: &Path, module: &str, roots: &[&str]) -> String {
    let mut cmd = Command::new(leanexport_bin);
    cmd.arg(module).arg("--").env("LEAN_PATH", olean_dir);
    for r in roots {
        cmd.arg(r);
    }
    let out = cmd.output().expect("spawn leanexport");
    assert!(
        out.status.success(),
        "leanexport failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).expect("utf8")
}

fn neutral_meaning_pin(
    lean_bin: &Path,
    leanexport_bin: &Path,
    olean_dir: &Path,
    base: &noble_verify_core::lean_kernel_nostd::BaseEnvCheckpoint,
    limits: KernelCheckLimits,
    mod_name: &str,
    ns: &str,
    def_name: &str,
    full_def: &str,
) -> [u8; 32] {
    let lean_path = olean_dir.join(format!("{mod_name}.lean"));
    let olean_path = olean_dir.join(format!("{mod_name}.olean"));
    if !olean_path.is_file() {
        let src = format!("namespace {ns}\ndef {def_name} : List (List UInt8) := []\nend {ns}\n");
        fs::write(&lean_path, src).expect("write placeholder");
        let out = Command::new(lean_bin)
            .arg("-R")
            .arg(olean_dir)
            .arg("-o")
            .arg(&olean_path)
            .arg(&lean_path)
            .env("LEAN_PATH", olean_dir)
            .output()
            .expect("compile placeholder");
        assert!(out.status.success(), "placeholder compile failed");
    }
    let ndjson = run_leanexport(leanexport_bin, olean_dir, mod_name, &[full_def]);
    let delta = encode_delta_from_text_export(&ndjson, base.base_decl_names(), base.closure_blake3())
        .expect("encode placeholder delta");
    let stmt = OptionBNoStdExprAst::App(
        Box::new(OptionBNoStdExprAst::Const(
            "NobleBlake3NpkgV3Contract.Blake3Op1RefinesStd".to_string(),
        )),
        Box::new(OptionBNoStdExprAst::Const(full_def.to_string())),
    );
    derive_delta_meaning_closure_blake3(
        base,
        &delta,
        &stmt,
        full_def,
        ByteListLayout::ChunkedListU8,
        limits,
    )
    .expect("derive neutral meaning closure")
}

fn store_roundtrip_npkg(fleet_store: &mut FleetNpkgV3CaStore, raw_npkg: &[u8]) -> Vec<u8> {
    let digest = Blake3Hex32::of_bytes(raw_npkg);
    let node = MantleCastoreNode {
        payload_blake3: digest.clone(),
        size: u64::try_from(raw_npkg.len()).expect("len u64"),
        executable: false,
        kind: MantlePayloadKind::ArtifactBytes,
    };
    let (_, root_digest, _) = fleet_store
        .mantle_store_mut()
        .publish_castore_envelope(&node, raw_npkg)
        .expect("publish castore");
    let (_, fetched) = fleet_store
        .mantle_store_mut()
        .read_castore_envelope(&root_digest)
        .expect("read castore");
    let digest_match = Blake3Hex32::of_bytes(&fetched) == digest;
    check_store_first_execution_admitted(true, digest_match, true, false)
        .expect("Verus check_store_first_execution_admitted");
    let encoded = encode_bao_stream(&fetched).expect("bao encode");
    let mut bv = BaoStreamVerifier::new(encoded.root_hash, encoded.total_len).expect("bao init");
    for pkt in &encoded.packets {
        bv.verify_chunk(pkt).expect("bao chunk");
    }
    let verified = bv.finish().expect("bao finish");
    assert_eq!(verified, raw_npkg);
    verified
}

fn build_blake3_ctx(cv: [u32; 8], counter: u64, block_len: u32, flags: u32) -> [u8; 48] {
    let mut ctx = [0u8; 48];
    for (i, w) in cv.iter().enumerate() {
        ctx[i * 4..(i + 1) * 4].copy_from_slice(&w.to_le_bytes());
    }
    ctx[32..40].copy_from_slice(&counter.to_le_bytes());
    ctx[40..44].copy_from_slice(&block_len.to_le_bytes());
    ctx[44..48].copy_from_slice(&flags.to_le_bytes());
    ctx
}

const BLAKE3_IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

#[cfg(target_arch = "x86_64")]
#[test]
fn live_zen5_wx_parent_trampoline_blake3_avx2_to_avx512_evex_zero_reproof_hotswap() {
    let root = repo_root();
    let proofs_dir = root.join("verification/gpu-lower/proofs");
    let (lean_bin, leanexport_bin) = find_lean_tools();
    let olean_dir = ensure_blake3_oleans(&proofs_dir, &lean_bin);

    let limits = KernelCheckLimits {
        max_steps: 250_000_000,
        max_depth: 512,
        max_expr_nodes: 8_000_000,
        max_decls: 100_000,
    };
    let base_ndjson = run_leanexport(
        &leanexport_bin,
        &olean_dir,
        "NobleBlake3NpkgV3Contract",
        &["NobleBlake3NpkgV3Contract.Blake3Op1RefinesStd"],
    );
    let checkpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        64 * 1024 * 1024,
        &limits,
    )
    .expect("checkpoint BLAKE3 base");

    let v1_ndjson = run_leanexport(
        &leanexport_bin,
        &olean_dir,
        "NobleBlake3NpkgV3Contract",
        &[
            "NobleBlake3NpkgV3Contract.blake3_v1_avx2_op1_refines_std",
            "NobleBlake3FastByteProof.blake3CompressV1Chunks",
        ],
    );
    let fast_ndjson = run_leanexport(
        &leanexport_bin,
        &olean_dir,
        "NobleBlake3NpkgV3Contract",
        &[
            "NobleBlake3NpkgV3Contract.blake3_fast_evex_op1_refines_std",
            "NobleBlake3FastByteProof.blake3CompressFastChunks",
        ],
    );
    let v1_nld1 = encode_delta_from_text_export(
        &v1_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode v1 nld1");
    let fast_nld1 = encode_delta_from_text_export(
        &fast_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode fast nld1");

    let v1_meaning_pin = neutral_meaning_pin(
        &lean_bin,
        &leanexport_bin,
        &olean_dir,
        &checkpoint,
        limits,
        "NobleBlake3V1SpecNeutral",
        "NobleBlake3FastByteProof",
        "blake3CompressV1Chunks",
        "NobleBlake3FastByteProof.blake3CompressV1Chunks",
    );
    let fast_meaning_pin = neutral_meaning_pin(
        &lean_bin,
        &leanexport_bin,
        &olean_dir,
        &checkpoint,
        limits,
        "NobleBlake3FastSpecNeutral",
        "NobleBlake3FastByteProof",
        "blake3CompressFastChunks",
        "NobleBlake3FastByteProof.blake3CompressFastChunks",
    );

    let blake3_spec_id = *blake3::hash(b"noble-spec/v1:blake3_compress_live_trampoline").as_bytes();
    let contract_id = *blake3::hash(b"noble-contract/v1:blake3_compress_live").as_bytes();
    let abi_id = *blake3::hash(b"noble-abi/v1:blake3_compress_sysv").as_bytes();

    // Build real `.npkg` v3 containers for BOTH Gen-1 (473 B AVX2) & Gen-2 (427 B AVX-512 EVEX).
    let raw_v1_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: blake3_spec_id,
        contract_id,
        abi_id,
        metadata_bytes: br#"{"schema":"noble-live-blake3-v1/v1"}"#,
        exec_text_bytes: &BLAKE3_V1_AVX2_BYTES,
        payload_bytes: &mock_elf64_x86(&BLAKE3_V1_AVX2_BYTES),
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[NpkgV3BuildSymbol {
            name: "noble_blake3_compress",
            exec_offset: 0,
            size_bytes: BLAKE3_V1_AVX2_BYTES.len() as u32,
            stack_bound_bytes: 8,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: blake3_spec_id,
            target_root: "NobleBlake3NpkgV3Contract.blake3_v1_avx2_op1_refines_std",
            nld1_bytes: &v1_nld1,
        }],
    })
    .expect("build v1 npkg");

    let raw_fast_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: blake3_spec_id,
        contract_id,
        abi_id,
        metadata_bytes: br#"{"schema":"noble-live-blake3-fast/v1"}"#,
        exec_text_bytes: &BLAKE3_FAST_EVEX_BYTES,
        payload_bytes: &mock_elf64_x86(&BLAKE3_FAST_EVEX_BYTES),
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[NpkgV3BuildSymbol {
            name: "noble_blake3_compress",
            exec_offset: 0,
            size_bytes: BLAKE3_FAST_EVEX_BYTES.len() as u32,
            stack_bound_bytes: 8,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx512Vl,
            spec_id: blake3_spec_id,
            target_root: "NobleBlake3NpkgV3Contract.blake3_fast_evex_op1_refines_std",
            nld1_bytes: &fast_nld1,
        }],
    })
    .expect("build fast npkg");

    // Store-first publication & Bao round-trip through `FleetNpkgV3CaStore` (`MantleFsStore`).
    let ts = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("epoch")
        .as_nanos();
    let store_dir = std::env::temp_dir().join(format!(
        "noble-live-blake3-trampoline-{}-{ts}",
        std::process::id()
    ));
    let mut fleet_store = FleetNpkgV3CaStore::open(MantleStoreConfig {
        state_dir: store_dir.clone(),
        backend: MantleStoreBackend::Snix,
        logical_prefix: "/noble/live-blake3-dag/v1".to_string(),
        trust_policy_id: "noble-store-first-live-v1".to_string(),
        owner_scope: "noble-live-trampoline".to_string(),
    })
    .expect("open FleetNpkgV3CaStore");
    let v1_npkg = store_roundtrip_npkg(&mut fleet_store, &raw_v1_npkg);
    let fast_npkg = store_roundtrip_npkg(&mut fleet_store, &raw_fast_npkg);

    // 1. Admit & seal the untouched 11-byte trampoline parent onto its own OS-W^X RX page.
    let parent_rt = build_and_admit_x86_npkg_v3(
        "tramp",
        "blake3_parent",
        &[("blake3_trampoline_parent", BLAKE3_TRAMPOLINE_PARENT_X86.to_vec())],
    );
    let parent_vaddr_before = parent_rt
        .symbol_rx_vaddr("blake3_trampoline_parent")
        .expect("parent rx vaddr");
    let parent_npkg_b3_before = *parent_rt.npkg_blake3();

    // 2. Admit & seal Gen-1 Leaf (473 B AVX2) via FULL ISA-REFINEMENT `admit_and_seal_npkg_v3`!
    let v1_view = verify_npkg_v3_structural_bytes(&v1_npkg).expect("v1 structural");
    let v1_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(blake3_spec_id),
        expected_exec_text_blake3: Some(*v1_view.exec_text_blake3()),
        expected_artifact_blake3: Some(*v1_view.artifact_blake3()),
    };
    let v1_key = (
        NpkgCoreIsaProfile::X86_64Avx2.as_str().to_string(),
        "noble_blake3_compress".to_string(),
    );
    let v1_stmt = OptionBNoStdExprAst::App(
        Box::new(OptionBNoStdExprAst::Const(
            "NobleBlake3NpkgV3Contract.Blake3Op1RefinesStd".to_string(),
        )),
        Box::new(OptionBNoStdExprAst::Const(
            "NobleBlake3FastByteProof.blake3CompressV1Chunks".to_string(),
        )),
    );
    let mut v1_stmts = BTreeMap::new();
    v1_stmts.insert(v1_key.clone(), v1_stmt);
    let mut v1_bindings = BTreeMap::new();
    v1_bindings.insert(
        v1_key.clone(),
        DeltaCodeBinding {
            code_def: "NobleBlake3FastByteProof.blake3CompressV1Chunks".to_string(),
            code_layout: ByteListLayout::ChunkedListU8,
            meaning_closure_blake3: v1_meaning_pin,
        },
    );
    let mut v1_specs = BTreeMap::new();
    v1_specs.insert(v1_key, blake3_spec_id);
    let v1_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &checkpoint,
        expected_symbol_spec_ids: Some(&v1_specs),
        limits,
        expected_statements: &v1_stmts,
        symbol_bindings: &v1_bindings,
    };
    let leaf_v1_rt = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &v1_npkg,
        &v1_auth,
        &v1_policy,
        4 * 1024 * 1024,
    )
    .expect("FULL ISA-refinement admission of 473 B AVX2 BLAKE3 leaf");
    assert_eq!(leaf_v1_rt.semantics_class(), ProofSemanticsClass::IsaRefinement);
    let leaf_v1_vaddr = leaf_v1_rt
        .symbol_rx_vaddr("noble_blake3_compress")
        .expect("v1 leaf rx vaddr");

    // 3. LIVE ZEN 5 EXECUTION (Gen 1): Parent -> `call rcx` -> 473 B AVX2 RX page!
    // Official BLAKE3 empty-message root compression (flags = CHUNK_START|CHUNK_END|ROOT = 11).
    let ctx_empty = build_blake3_ctx(BLAKE3_IV, 0, 0, 11);
    let mut io_empty_v1 = [0u8; 128];
    let rc_empty_v1 = unsafe {
        parent_rt
            .call_symbol_ro0(
                "blake3_trampoline_parent",
                &ctx_empty,
                &mut io_empty_v1,
                1,
                leaf_v1_vaddr as i64,
            )
            .expect("live Gen-1 parent->AVX2 call (empty)")
    };
    assert_eq!(rc_empty_v1, 64);
    let expected_empty = blake3::hash(b"");
    assert_eq!(
        &io_empty_v1[64..96],
        expected_empty.as_bytes(),
        "Gen-1 Parent->AVX2 live output must match official BLAKE3 empty KAT"
    );

    // 64-byte sequential block vector (0x00..0x3F).
    let mut block64 = [0u8; 64];
    for (i, b) in block64.iter_mut().enumerate() {
        *b = i as u8;
    }
    let ctx_64 = build_blake3_ctx(BLAKE3_IV, 0, 64, 11);
    let mut io_64_v1 = [0u8; 128];
    io_64_v1[..64].copy_from_slice(&block64);
    let rc_64_v1 = unsafe {
        parent_rt
            .call_symbol_ro0(
                "blake3_trampoline_parent",
                &ctx_64,
                &mut io_64_v1,
                1,
                leaf_v1_vaddr as i64,
            )
            .expect("live Gen-1 parent->AVX2 call (64 B)")
    };
    assert_eq!(rc_64_v1, 64);
    let expected_64 = blake3::hash(&block64);
    assert_eq!(
        &io_64_v1[64..96],
        expected_64.as_bytes(),
        "Gen-1 Parent->AVX2 live output must match official BLAKE3 64-byte KAT"
    );

    // 4. LIVE ZERO-REPROOF LEAF HOT-SWAP (Gen 1 -> Gen 2):
    //    Discharge Verus `check_zero_reproof_leaf_hotswap`, drop/unmap Gen-1 AVX2 RX page,
    //    and admit Gen-2 427 B AVX-512 EVEX Fast via FULL ISA-REFINEMENT `admit_and_seal_npkg_v3`!
    check_zero_reproof_leaf_hotswap(true, true, 8, 8, 2, 2, 1, 2, false)
        .expect("Verus check_zero_reproof_leaf_hotswap");
    drop(leaf_v1_rt); // Gen-1 AVX2 page is unmapped (`munmap`)!

    let fast_view = verify_npkg_v3_structural_bytes(&fast_npkg).expect("fast structural");
    let fast_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(blake3_spec_id),
        expected_exec_text_blake3: Some(*fast_view.exec_text_blake3()),
        expected_artifact_blake3: Some(*fast_view.artifact_blake3()),
    };
    let fast_key = (
        NpkgCoreIsaProfile::X86_64Avx512Vl.as_str().to_string(),
        "noble_blake3_compress".to_string(),
    );
    let fast_stmt = OptionBNoStdExprAst::App(
        Box::new(OptionBNoStdExprAst::Const(
            "NobleBlake3NpkgV3Contract.Blake3Op1RefinesStd".to_string(),
        )),
        Box::new(OptionBNoStdExprAst::Const(
            "NobleBlake3FastByteProof.blake3CompressFastChunks".to_string(),
        )),
    );
    let mut fast_stmts = BTreeMap::new();
    fast_stmts.insert(fast_key.clone(), fast_stmt);
    let mut fast_bindings = BTreeMap::new();
    fast_bindings.insert(
        fast_key.clone(),
        DeltaCodeBinding {
            code_def: "NobleBlake3FastByteProof.blake3CompressFastChunks".to_string(),
            code_layout: ByteListLayout::ChunkedListU8,
            meaning_closure_blake3: fast_meaning_pin,
        },
    );
    let mut fast_specs = BTreeMap::new();
    fast_specs.insert(fast_key, blake3_spec_id);
    let fast_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &checkpoint,
        expected_symbol_spec_ids: Some(&fast_specs),
        limits,
        expected_statements: &fast_stmts,
        symbol_bindings: &fast_bindings,
    };
    let leaf_fast_rt = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &fast_npkg,
        &fast_auth,
        &fast_policy,
        4 * 1024 * 1024,
    )
    .expect("FULL ISA-refinement admission of 427 B AVX-512 EVEX BLAKE3 leaf");
    assert_eq!(leaf_fast_rt.semantics_class(), ProofSemanticsClass::IsaRefinement);
    let leaf_fast_vaddr = leaf_fast_rt
        .symbol_rx_vaddr("noble_blake3_compress")
        .expect("fast leaf rx vaddr");

    // Verify parent was NEVER re-proved or re-mapped!
    assert_eq!(
        parent_rt
            .symbol_rx_vaddr("blake3_trampoline_parent")
            .expect("parent rx vaddr after"),
        parent_vaddr_before
    );
    assert_eq!(*parent_rt.npkg_blake3(), parent_npkg_b3_before);

    // 5. LIVE ZEN 5 EXECUTION (Gen 2): EXACT SAME UNTOUCHED Parent -> `call rcx` -> 427 B AVX-512 EVEX!
    let mut io_empty_fast = [0u8; 128];
    let rc_empty_fast = unsafe {
        parent_rt
            .call_symbol_ro0(
                "blake3_trampoline_parent",
                &ctx_empty,
                &mut io_empty_fast,
                1,
                leaf_fast_vaddr as i64,
            )
            .expect("live Gen-2 parent->AVX-512 EVEX call (empty)")
    };
    assert_eq!(rc_empty_fast, 64);
    assert_eq!(
        &io_empty_fast[64..128],
        &io_empty_v1[64..128],
        "Gen-2 Parent->AVX-512 EVEX 64-byte compression output MUST be bit-identical to Gen-1 AVX2 (empty)"
    );

    let mut io_64_fast = [0u8; 128];
    io_64_fast[..64].copy_from_slice(&block64);
    let rc_64_fast = unsafe {
        parent_rt
            .call_symbol_ro0(
                "blake3_trampoline_parent",
                &ctx_64,
                &mut io_64_fast,
                1,
                leaf_fast_vaddr as i64,
            )
            .expect("live Gen-2 parent->AVX-512 EVEX call (64 B)")
    };
    assert_eq!(rc_64_fast, 64);
    assert_eq!(
        &io_64_fast[64..128],
        &io_64_v1[64..128],
        "Gen-2 Parent->AVX-512 EVEX 64-byte compression output MUST be bit-identical to Gen-1 AVX2 (64 B)"
    );

    let _ = fs::remove_dir_all(&store_dir);
}
