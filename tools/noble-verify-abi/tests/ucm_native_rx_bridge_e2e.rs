#![cfg(all(feature = "std", unix, target_arch = "x86_64"))]
#![forbid(unsafe_code)]
//! Blocker #3 Live Native Silicon OS-W^X Execution Bridge Proof Suite:
//! End-to-End UCM CAS Store (`ShardedDiskBlobStore` + `NamespaceSnapshot`) ->
//! Gate-17 Full ISA-Refinement Admission (`AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3`) ->
//! Live Host AMD Zen 5 Silicon Execution via `OsExecMemoryPort` (`mmap(RW) -> mprotect(RX)` +
//! `CPUID; LFENCE`) through safe `AdmittedNpkgHashKernel` (ZERO `unsafe` in this test!).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use noble_store_core::core::{Blake3Hex32, BundleHash};
use noble_store_core::flat_dag_store::put_store_world_prog_dag;
use noble_store_core::local_disk::{
    read_ucm_branch_head, write_ucm_branch_head_locked, ShardedDiskBlobStore, UcmBranchHeadLock,
    UcmBranchName,
};
use noble_store_core::storage_port::{SlotStoragePort, StoreError};
use noble_store_core::ucm_namespace::{
    add_term, get_snapshot, put_snapshot, NamespaceSnapshot, TermBinding, UcmPath,
};
use noble_verify_abi::dogfood_runtime::AdmittedStoreWorldRuntime;
use noble_verify_abi::AdmittedNpkgHashKernel;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth, ProofSemanticsClass,
    E_NPKG_V3_CODE_BINDING_MISMATCH, E_NPKG_V3_SPEC_ID_MISMATCH, E_NPKG_V3_UNAUTHENTICATED,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_core::ports::HashKernelPort;
use noble_verify_ext::noble_ssa_ast::parser::parse_store_world_ssa;
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

static TEMP_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempStoreDir {
    path: PathBuf,
}

impl TempStoreDir {
    fn new(label: &str) -> Self {
        let seq = TEMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble-ucm-rx-bridge-{label}-{pid}-{seq}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp store dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        self.path.as_path()
    }
}

impl Drop for TempStoreDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Real Lean-proved 473-byte x86-64 AVX2 BLAKE3 compression kernel
/// (`NobleBlake3NpkgV3Contract.blake3_v1_avx2_op1_refines_std`, supports `op=1` and `op=2`).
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

/// Distinct 427-byte AVX-512 EVEX BLAKE3 compression bytes used to stage a Gate-17 code-swap
/// attack against the 473-byte AVX2 `NLD1` proof.
const BLAKE3_SWAPPED_BYTES: [u8; 427] = [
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

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tools/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn find_lean_tools() -> (PathBuf, PathBuf) {
    if let Ok(dir) = std::env::var("NOBLE_LEAN_BIN_DIR") {
        let p = PathBuf::from(dir);
        let lean = p.join("lean");
        let exp = p.join("leanexport");
        if lean.is_file() && exp.is_file() {
            return (lean, exp);
        }
    }
    let path_env = std::env::var("PATH").unwrap_or_default();
    for entry in std::env::split_paths(&path_env) {
        let lean = entry.join("lean");
        let exp = entry.join("leanexport");
        if lean.is_file() && exp.is_file() {
            return (lean, exp);
        }
    }
    panic!("lean and leanexport must be on PATH or NOBLE_LEAN_BIN_DIR");
}

fn mock_elf64_x86(code: &[u8]) -> Vec<u8> {
    const EHDR: usize = 64;
    const PHENT: usize = 56;
    const PT_LOAD: u32 = 1;
    const PF_X: u32 = 1;
    const PF_R: u32 = 4;
    const EM_X86_64: u16 = 62;
    let text_off = 4096usize;
    let mut buf = vec![0u8; text_off + code.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&3u16.to_le_bytes());
    buf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[32..40].copy_from_slice(&(EHDR as u64).to_le_bytes());
    buf[52..54].copy_from_slice(&(EHDR as u16).to_le_bytes());
    buf[54..56].copy_from_slice(&(PHENT as u16).to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let ro_sz = (EHDR + 2 * PHENT) as u64;
    let p0 = EHDR;
    buf[p0..p0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    buf[p0 + 4..p0 + 8].copy_from_slice(&PF_R.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&ro_sz.to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&ro_sz.to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    let p1 = EHDR + PHENT;
    let code_sz = code.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    buf[p1 + 4..p1 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
    buf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&code_sz.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&code_sz.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[text_off..text_off + code.len()].copy_from_slice(code);
    buf
}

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
    let pid = std::process::id();
    for m in BLAKE3_LEAN_MODULES {
        let olean = cache_dir.join(format!("{m}.olean"));
        if !olean.is_file() {
            let tmp_olean = cache_dir.join(format!("{m}.olean.tmp.{pid}"));
            let out = Command::new(lean_bin)
                .arg("-R")
                .arg(proofs_dir)
                .arg("-o")
                .arg(&tmp_olean)
                .arg(proofs_dir.join(format!("{m}.lean")))
                .env("LEAN_PATH", &cache_dir)
                .output()
                .expect("run lean");
            if !out.status.success() {
                let _ = fs::remove_file(&tmp_olean);
                panic!(
                    "lean failed on {m}:\n{}",
                    String::from_utf8_lossy(&out.stderr)
                );
            }
            fs::rename(&tmp_olean, &olean).expect("atomically rename compiled .olean");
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
    String::from_utf8(out.stdout).expect("leanexport utf8")
}

fn derive_v1_meaning_pin(
    lean_bin: &Path,
    leanexport_bin: &Path,
    olean_dir: &Path,
    base: &BaseEnvCheckpoint,
    limits: KernelCheckLimits,
) -> [u8; 32] {
    let mod_name = "NobleBlake3V1SpecNeutral";
    let def_name = "blake3CompressV1Chunks";
    let full_def = "NobleBlake3FastByteProof.blake3CompressV1Chunks";
    let lean_path = olean_dir.join(format!("{mod_name}.lean"));
    let olean_path = olean_dir.join(format!("{mod_name}.olean"));
    if !olean_path.is_file() {
        let pid = std::process::id();
        let src = format!(
            "namespace NobleBlake3FastByteProof\n\
             def {def_name} : List (List UInt8) := []\n\
             end NobleBlake3FastByteProof\n"
        );
        let tmp_lean = olean_dir.join(format!("{mod_name}.lean.tmp.{pid}"));
        fs::write(&tmp_lean, src).expect("write neutral placeholder");
        fs::rename(&tmp_lean, &lean_path).expect("atomically rename neutral placeholder");
        let tmp_olean = olean_dir.join(format!("{mod_name}.olean.tmp.{pid}"));
        let out = Command::new(lean_bin)
            .arg("-R")
            .arg(olean_dir)
            .arg("-o")
            .arg(&tmp_olean)
            .arg(&lean_path)
            .env("LEAN_PATH", olean_dir)
            .output()
            .expect("compile neutral placeholder");
        if !out.status.success() {
            let _ = fs::remove_file(&tmp_olean);
            panic!(
                "placeholder compile failed:\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
        fs::rename(&tmp_olean, &olean_path).expect("atomically rename neutral placeholder .olean");
    }
    let ndjson = run_leanexport(leanexport_bin, olean_dir, mod_name, &[full_def]);
    let delta =
        encode_delta_from_text_export(&ndjson, base.base_decl_names(), base.closure_blake3())
            .expect("encode neutral placeholder delta");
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
    .expect("derive neutral meaning closure pin")
}

struct UcmNativeBridgeFixture {
    checkpoint: BaseEnvCheckpoint,
    limits: KernelCheckLimits,
    spec_id: [u8; 32],
    v1_npkg_bytes: Vec<u8>,
    swapped_npkg_bytes: Vec<u8>,
    statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
    bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    symbol_spec_ids: BTreeMap<(String, String), [u8; 32]>,
}

impl UcmNativeBridgeFixture {
    fn get() -> &'static Self {
        static FIXTURE: OnceLock<UcmNativeBridgeFixture> = OnceLock::new();
        FIXTURE.get_or_init(Self::build)
    }

    fn build() -> Self {
        let proofs_dir = repo_root().join("verification/gpu-lower/proofs");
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
        .expect("checkpoint BLAKE3 ISA-refinement base");

        let v1_ndjson = run_leanexport(
            &leanexport_bin,
            &olean_dir,
            "NobleBlake3NpkgV3Contract",
            &[
                "NobleBlake3NpkgV3Contract.blake3_v1_avx2_op1_refines_std",
                "NobleBlake3FastByteProof.blake3CompressV1Chunks",
            ],
        );
        let v1_nld1 = encode_delta_from_text_export(
            &v1_ndjson,
            checkpoint.base_decl_names(),
            checkpoint.closure_blake3(),
        )
        .expect("encode v1 NLD1 delta");
        let meaning_pin =
            derive_v1_meaning_pin(&lean_bin, &leanexport_bin, &olean_dir, &checkpoint, limits);

        let spec_id = *blake3::hash(b"noble-spec/v1:ucm_native_rx_blake3_compress").as_bytes();
        let contract_id = *blake3::hash(b"noble-contract/v1:ucm_native_rx_blake3").as_bytes();
        let abi_id = *blake3::hash(b"noble-abi/v1:ucm_native_rx_sysv_x86_64").as_bytes();

        let v1_npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id,
            contract_id,
            abi_id,
            metadata_bytes: br#"{"schema":"noble-ucm-native-rx-bridge/v1"}"#,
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
                spec_id,
                target_root: "NobleBlake3NpkgV3Contract.blake3_v1_avx2_op1_refines_std",
                nld1_bytes: &v1_nld1,
            }],
        })
        .expect("build honest BLAKE3 .npkg v3");

        // Adversarial code-swap container: carries 427-byte EVEX code with 473-byte AVX2 proof.
        let swapped_npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id,
            contract_id,
            abi_id,
            metadata_bytes: br#"{"schema":"noble-ucm-native-rx-bridge-swap/v1"}"#,
            exec_text_bytes: &BLAKE3_SWAPPED_BYTES,
            payload_bytes: &mock_elf64_x86(&BLAKE3_SWAPPED_BYTES),
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &[NpkgV3BuildSymbol {
                name: "noble_blake3_compress",
                exec_offset: 0,
                size_bytes: BLAKE3_SWAPPED_BYTES.len() as u32,
                stack_bound_bytes: 8,
                isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
                spec_id,
                target_root: "NobleBlake3NpkgV3Contract.blake3_v1_avx2_op1_refines_std",
                nld1_bytes: &v1_nld1,
            }],
        })
        .expect("build swapped BLAKE3 .npkg v3");

        let sym_key = (
            NpkgCoreIsaProfile::X86_64Avx2.as_str().to_string(),
            "noble_blake3_compress".to_string(),
        );
        let stmt = OptionBNoStdExprAst::App(
            Box::new(OptionBNoStdExprAst::Const(
                "NobleBlake3NpkgV3Contract.Blake3Op1RefinesStd".to_string(),
            )),
            Box::new(OptionBNoStdExprAst::Const(
                "NobleBlake3FastByteProof.blake3CompressV1Chunks".to_string(),
            )),
        );
        let mut statements = BTreeMap::new();
        statements.insert(sym_key.clone(), stmt);
        let mut bindings = BTreeMap::new();
        bindings.insert(
            sym_key.clone(),
            DeltaCodeBinding {
                code_def: "NobleBlake3FastByteProof.blake3CompressV1Chunks".to_string(),
                code_layout: ByteListLayout::ChunkedListU8,
                meaning_closure_blake3: meaning_pin,
            },
        );
        let mut symbol_spec_ids = BTreeMap::new();
        symbol_spec_ids.insert(sym_key, spec_id);

        Self {
            checkpoint,
            limits,
            spec_id,
            v1_npkg_bytes,
            swapped_npkg_bytes,
            statements,
            bindings,
            symbol_spec_ids,
        }
    }

    fn policy(&self) -> NpkgV3AdmissionPolicy<'_> {
        NpkgV3AdmissionPolicy {
            base_checkpoint: &self.checkpoint,
            expected_symbol_spec_ids: Some(&self.symbol_spec_ids),
            limits: self.limits,
            expected_statements: &self.statements,
            symbol_bindings: &self.bindings,
        }
    }
}

fn publish_npkg_into_ucm_store(
    store_dir: &Path,
    npkg_bytes: &[u8],
    spec_id: [u8; 32],
) -> (Blake3Hex32, Blake3Hex32) {
    let mut blobs = ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("open CAS store");
    let dag_src = "@pre has_world_token false\n\
                   fn ucm_blake3_anchor(%a: i64, %b: i64) -> i64 {\n\
                     %r = i64.xor %a, %b\n\
                     ret %r\n\
                   }\n";
    let prog = parse_store_world_ssa(dag_src).expect("parse anchor .nssa");
    let dag_receipt = put_store_world_prog_dag(&mut blobs, &prog).expect("store NFD1 DAG");

    let npkg_digest = Blake3Hex32::of_bytes(npkg_bytes);
    blobs
        .put_blob_verified(&npkg_digest, npkg_bytes)
        .expect("persist .npkg v3 in CAS");

    let empty = NamespaceSnapshot::empty();
    let _ = put_snapshot(&mut blobs, &empty).expect("put genesis snapshot");
    let snap = add_term(
        &empty,
        &UcmPath::parse("crypto.blake3_compress").expect("valid ucm path"),
        TermBinding {
            dag_blob: dag_receipt.wire_blob_blake3().clone(),
            dag_root: Blake3Hex32::from_bytes(*dag_receipt.root_digest().as_bytes()),
            signature_digest: Blake3Hex32::of_bytes(b"sig:crypto.blake3_compress"),
            spec_id: Some(Blake3Hex32::from_bytes(spec_id)),
            npkg_v3_blob: Some(npkg_digest.clone()),
            callee_roots: Vec::new(),
            doc_summary: "ISA-refined x86-64 AVX2 BLAKE3 compression kernel".to_string(),
        },
    )
    .expect("bind crypto.blake3_compress");
    let snap_digest = put_snapshot(&mut blobs, &snap).expect("persist namespace snapshot");

    let branch = UcmBranchName::parse("main").expect("valid branch");
    let lock = UcmBranchHeadLock::acquire(store_dir, &branch).expect("acquire branch lock");
    write_ucm_branch_head_locked(store_dir, &branch, &lock, &snap_digest)
        .expect("commit branch head");
    (snap_digest, npkg_digest)
}

#[test]
fn test1_ucm_store_npkg_v3_live_native_os_rx_execution() {
    let fx = UcmNativeBridgeFixture::get();
    let tmp = TempStoreDir::new("live_rx");
    let (expected_snap_digest, expected_npkg_digest) =
        publish_npkg_into_ucm_store(tmp.path(), &fx.v1_npkg_bytes, fx.spec_id);

    // 1. Cold read strictly from the content-addressed UCM store (`ShardedDiskBlobStore`).
    let branch = UcmBranchName::parse("main").expect("valid branch");
    let head = read_ucm_branch_head(tmp.path(), &branch)
        .expect("read branch head")
        .expect("branch head exists");
    assert_eq!(head, expected_snap_digest);

    let cas = ShardedDiskBlobStore::open_existing(tmp.path().join("blobs"))
        .expect("open existing CAS store");
    let loaded_snap = get_snapshot(&cas, &head).expect("load verified namespace snapshot");
    let binding = loaded_snap
        .terms
        .get("crypto.blake3_compress")
        .expect("binding exists in snapshot");
    let cas_npkg_digest = binding
        .npkg_v3_blob
        .as_ref()
        .expect("term binds .npkg v3 digest");
    assert_eq!(cas_npkg_digest, &expected_npkg_digest);

    let cas_npkg_bytes = cas
        .get_blob(cas_npkg_digest)
        .expect("fetch verified .npkg v3 from CAS")
        .expect(".npkg v3 blob present");
    assert_eq!(Blake3Hex32::of_bytes(&cas_npkg_bytes), *cas_npkg_digest);

    // 2. Gate-17 full ISA-refinement admission + OS-W^X RX sealing (`mmap(RW) -> mprotect(RX)`
    //    + `CPUID; LFENCE`) strictly via `AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3`.
    let view = verify_npkg_v3_structural_bytes(&cas_npkg_bytes).expect("structural view");
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(fx.spec_id),
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    };
    let policy = fx.policy();
    let rt = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &cas_npkg_bytes,
        &auth,
        &policy,
        1024 * 1024,
    )
    .expect("Gate-17 full ISA-refinement admission + OS W^X RX seal must succeed");
    assert_eq!(rt.semantics_class(), ProofSemanticsClass::IsaRefinement);
    assert_eq!(rt.replayed_symbol_count(), 1);
    assert!(rt.symbol_info("noble_blake3_compress").is_some());

    // 3. Execute the admitted 473 B AVX2 machine code LIVE on host silicon via safe Rust facade!
    let native_hash = AdmittedNpkgHashKernel::new(Arc::new(rt))
        .expect("bind safe AdmittedNpkgHashKernel over sealed RX runtime");

    let empty_digest = native_hash.blake3_256(b"");
    assert_eq!(
        empty_digest,
        *blake3::hash(b"").as_bytes(),
        "empty input live silicon BLAKE3 parity"
    );

    let msg = b"noble-ucm-cas-to-live-os-wx-rx-silicon-proof";
    let msg_digest = native_hash.blake3_256(msg);
    assert_eq!(
        msg_digest,
        *blake3::hash(msg).as_bytes(),
        "short message live silicon BLAKE3 parity"
    );

    for len in [1usize, 63, 64, 65, 1_024, 1_025, 4_096, 10_000] {
        let input: Vec<u8> = (0..len)
            .map(|i| ((i.wrapping_mul(131)).wrapping_add(29) & 0xFF) as u8)
            .collect();
        let got = native_hash.blake3_256(&input);
        let want = *blake3::hash(&input).as_bytes();
        assert_eq!(
            got, want,
            "live silicon BLAKE3 parity mismatch at input len={len}"
        );
    }

    eprintln!(
        "[ucm_native_rx_bridge] LIVE host silicon AVX2 BLAKE3-256 execution verified across 10 vectors (empty={}..)",
        &Blake3Hex32::from_bytes(empty_digest).to_hex()[..16]
    );
}

#[test]
fn test2_ucm_store_tampered_npkg_v3_refused_before_os_rx() {
    let fx = UcmNativeBridgeFixture::get();
    let tmp = TempStoreDir::new("tampered");
    let (_, npkg_digest) = publish_npkg_into_ucm_store(tmp.path(), &fx.v1_npkg_bytes, fx.spec_id);

    let cas = ShardedDiskBlobStore::open_existing(tmp.path().join("blobs")).expect("open CAS");
    let orig_bytes = cas
        .get_blob(&npkg_digest)
        .expect("get honest .npkg v3")
        .expect("honest .npkg v3 present");

    let view = verify_npkg_v3_structural_bytes(&orig_bytes).expect("structural view");
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(fx.spec_id),
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    };
    let policy = fx.policy();

    // 1. Flip 1 bit inside the executable payload section -> MUST fail closed before `mprotect(RX)`.
    let mut tampered_payload = orig_bytes.clone();
    let flip_off = (view.payload_off() as usize) + 16;
    tampered_payload[flip_off] ^= 0x01;
    let err_payload = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &tampered_payload,
        &auth,
        &policy,
        1024 * 1024,
    )
    .err()
    .expect("1-bit tampered .npkg v3 payload MUST fail closed before OS RX seal");
    assert!(
        !err_payload.code.is_empty(),
        "fail-closed error must carry structured Gate-17 refusal code"
    );

    // 2. Flip 1 bit inside the embedded NLD1 proof table -> MUST fail closed before `mprotect(RX)`.
    let mut tampered_proof = orig_bytes.clone();
    let proof_flip_off = tampered_proof.len().saturating_sub(17);
    tampered_proof[proof_flip_off] ^= 0x01;
    let err_proof = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &tampered_proof,
        &auth,
        &policy,
        1024 * 1024,
    )
    .err()
    .expect("1-bit tampered .npkg v3 proof table MUST fail closed before OS RX seal");
    assert!(
        !err_proof.code.is_empty(),
        "fail-closed proof tamper error must carry structured code"
    );

    // 3. Corrupting the CAS `.blob` file on disk is caught at CAS retrieval before admission even runs.
    let blob_path = cas.sharded_blob_path(&BundleHash::from_digest(npkg_digest.clone()));
    let mut on_disk = fs::read(&blob_path).expect("read on-disk .npkg blob");
    on_disk[flip_off] ^= 0x80;
    fs::write(&blob_path, &on_disk).expect("write tampered on-disk .npkg blob");
    let cas_err = cas
        .get_blob(&npkg_digest)
        .expect_err("1-bit tampered CAS blob MUST fail closed on read");
    assert!(
        matches!(
            cas_err,
            StoreError::BlobDigestMismatch {
                expected: _,
                actual: _
            }
        ),
        "expected BlobDigestMismatch on tampered CAS blob, got: {cas_err:?}"
    );
}

#[test]
fn test3_ucm_store_code_swap_refused_with_gate17_code() {
    let fx = UcmNativeBridgeFixture::get();
    let tmp = TempStoreDir::new("gate17_refusal");

    // 1. CODE SWAP ATTACK (`E_NPKG_V3_CODE_BINDING_MISMATCH`):
    //    Store a structurally valid `.npkg` v3 carrying swapped 427 B code + 473 B AVX2 NLD1 proof
    //    into CAS, retrieve it, and attempt admission with pins matching the swapped container.
    let (_, swapped_digest) =
        publish_npkg_into_ucm_store(tmp.path(), &fx.swapped_npkg_bytes, fx.spec_id);
    let cas = ShardedDiskBlobStore::open_existing(tmp.path().join("blobs")).expect("open CAS");
    let swapped_from_cas = cas
        .get_blob(&swapped_digest)
        .expect("read swapped container from CAS")
        .expect("swapped container present");
    let swap_view =
        verify_npkg_v3_structural_bytes(&swapped_from_cas).expect("swapped structural view");
    let swap_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(fx.spec_id),
        expected_exec_text_blake3: Some(*swap_view.exec_text_blake3()),
        expected_artifact_blake3: Some(*swap_view.artifact_blake3()),
    };
    let policy = fx.policy();
    let err_swap = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &swapped_from_cas,
        &swap_auth,
        &policy,
        1024 * 1024,
    )
    .err()
    .expect("code-swapped .npkg v3 MUST be refused by Gate 17");
    assert_eq!(
        err_swap.code, E_NPKG_V3_CODE_BINDING_MISMATCH,
        "expected E_NPKG_V3_CODE_BINDING_MISMATCH, got: {err_swap}"
    );

    // 2. WRONG `spec_id` ATTACK (header pin AND per-symbol policy pin):
    let honest_view =
        verify_npkg_v3_structural_bytes(&fx.v1_npkg_bytes).expect("honest structural view");
    let wrong_spec = *blake3::hash(b"wrong-spec-id-attacker").as_bytes();
    let wrong_header_spec_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(wrong_spec),
        expected_exec_text_blake3: Some(*honest_view.exec_text_blake3()),
        expected_artifact_blake3: Some(*honest_view.artifact_blake3()),
    };
    let err_hdr_spec = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &fx.v1_npkg_bytes,
        &wrong_header_spec_auth,
        &policy,
        1024 * 1024,
    )
    .err()
    .expect("wrong header spec_id MUST fail closed");
    assert_eq!(
        err_hdr_spec.code, E_NPKG_V3_SPEC_ID_MISMATCH,
        "expected E_NPKG_V3_SPEC_ID_MISMATCH, got: {err_hdr_spec}"
    );

    let mut wrong_sym_specs = BTreeMap::new();
    wrong_sym_specs.insert(
        (
            NpkgCoreIsaProfile::X86_64Avx2.as_str().to_string(),
            "noble_blake3_compress".to_string(),
        ),
        wrong_spec,
    );
    let wrong_sym_spec_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: Some(&wrong_sym_specs),
        limits: fx.limits,
        expected_statements: &fx.statements,
        symbol_bindings: &fx.bindings,
    };
    let honest_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(fx.spec_id),
        expected_exec_text_blake3: Some(*honest_view.exec_text_blake3()),
        expected_artifact_blake3: Some(*honest_view.artifact_blake3()),
    };
    let err_sym_spec = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &fx.v1_npkg_bytes,
        &honest_auth,
        &wrong_sym_spec_policy,
        1024 * 1024,
    )
    .err()
    .expect("wrong per-symbol spec_id MUST fail closed");
    assert_eq!(
        err_sym_spec.code, E_NPKG_V3_SPEC_ID_MISMATCH,
        "expected E_NPKG_V3_SPEC_ID_MISMATCH, got: {err_sym_spec}"
    );

    // 3. UNAUTHENTICATED KEYLESS ATTACK (`E_NPKG_V3_UNAUTHENTICATED`):
    let unauth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: None,
        expected_artifact_blake3: None,
    };
    let err_unauth = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &fx.v1_npkg_bytes,
        &unauth,
        &policy,
        1024 * 1024,
    )
    .err()
    .expect("unauthenticated keyless admission MUST fail closed");
    assert_eq!(
        err_unauth.code, E_NPKG_V3_UNAUTHENTICATED,
        "expected E_NPKG_V3_UNAUTHENTICATED, got: {err_unauth}"
    );
}
