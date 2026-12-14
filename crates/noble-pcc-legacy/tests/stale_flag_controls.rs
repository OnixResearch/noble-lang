#![forbid(unsafe_code)]
//! Pre-Step Check 1: Real-Route Stale-Flag Negative Controls.
//!
//! Exercises EVERY retained flag-keeping x86-64 verification route in `noble-pcc-legacy`
//! through its real Rust + Lean 4.35 verifier entrypoint on loader-valid `ET_DYN` ELF64 `.so`
//! images:
//!   1. `regalloc_leaf`      (`X86_64RegAllocSem`,       `run_verify_store_world_regalloc_pcc`)
//!   2. `regalloc_linked`    (`X86_64RegAllocLinkedSem`, `run_verify_store_world_regalloc_pcc`)
//!   3. `store_world_linked` (`X86_64StoreWorldSem`,     `run_verify_store_world_pcc`)
//!   4. `call_link`          (`X86_64CallLinkSem`,       `run_verify_linked_pcc`)
//!
//! For each route we first assert that the untampered baseline image verifies (`verified == true`,
//! proving non-vacuity of the test harness), then inject concrete stale-flag sequences
//! (`cmp; add; sete`, `test; add; je`, same-length `add; je`, and on `regalloc_linked` also
//! `cmp; bswap16Reg .rax (rol ax, 8); sete`) and assert that every stale-flag image fails closed
//! inside the real verifier path.

use std::collections::BTreeMap;
use std::fs;
use std::ops::Deref;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, Weak};
use std::time::{SystemTime, UNIX_EPOCH};

use noble_pcc::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN, PINNED_LEAN_435_BINARY_SHA256};
use noble_pcc_legacy::pcc_legacy_runner::{
    compute_base_oleans_manifest_blake3_for, BaseOleansManifest,
};
use noble_pcc_legacy::pcc_linked::{
    run_verify_linked_pcc, VerifyLinkedPccArgs, BASE_OLEANS_MANIFEST_DOMAIN,
    BASE_OLEANS_MANIFEST_FILENAME, BASE_OLEANS_MANIFEST_SCHEMA,
};
use noble_pcc_legacy::pcc_linked_core::{
    CALL_LINK_LEAN_MODULES, PINNED_CALL_LINK_SEMANTICS_BLAKE3,
};
use noble_pcc_legacy::pcc_regalloc_cli::{
    run_verify_store_world_regalloc_pcc, VerifyStoreWorldRegallocPccArgs,
};
use noble_pcc_legacy::pcc_store_world::{
    PINNED_STORE_WORLD_SEMANTICS_BLAKE3, STORE_WORLD_LEAN_MODULES,
};
use noble_pcc_legacy::pcc_store_world_cli::{
    run_verify_store_world_pcc, StoreWorldVerifySpec, StoreWorldWitness, VerifyStoreWorldPccArgs,
    STORE_WORLD_BASE_OLEANS_MANIFEST_DOMAIN, STORE_WORLD_BASE_OLEANS_MANIFEST_FILENAME,
    STORE_WORLD_BASE_OLEANS_MANIFEST_SCHEMA, STORE_WORLD_WITNESS_SCHEMA,
};
use noble_pcc_legacy::pcc_store_world_regalloc::{
    RegallocAllocMapInput, RegallocAllocSlotEntry, RegallocAllocSlotLoc, RegallocEmitModeInput,
    RegallocLinkedAllocMapInput, RegallocLinkedSlotEntryInput, RegallocLinkedSlotLocInput,
    ALLOCATABLE_REG_NAMES, REGALLOC_ALLOC_MAP_SCHEMA, REGALLOC_LINKED_ALLOC_MAP_SCHEMA,
};
use noble_pcc_legacy::release::custody::{
    AdmittedBaseClosure, ApprovedSourceClosure, PinnedToolchain, SourceSnapshot,
    REGALLOC_LINKED_LEAN_MODULES,
};
use noble_ssa::nssa_call_ir::{
    parse_nssa_call_fn, CalleeRegistry, LinkedCallWitness, LINKED_CALL_WITNESS_SCHEMA,
};
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;

const PROBE_FN_NAME: &str = "flag_guard_probe";

/// Shared `.nssa` probe accepted by both `parse_store_world_ssa` and `parse_nssa_call_fn`.
/// Exercises BOTH flag-producing/consuming pairs:
///   - `i64.eq %a, %b` -> `cmp` + `sete`
///   - `if %eq { ... } else { ... }` -> `test` + `je rel32`
const PROBE_SSA_SRC: &str = r#"fn flag_guard_probe(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %eq = i64.eq %a, %b
  if %eq {
    %res = i64.add %c, %d
  } else {
    %res = i64.sub %c, %d
  }
  ret %res
}
"#;

/// x86-64 `add rax, rcx` (`48 01 c8`): flag-clobbering ALU instruction valid in all 4 models.
const ADD_RAX_RCX: [u8; 3] = [0x48, 0x01, 0xc8];

/// x86-64 `rol ax, 8` (`66 c1 c0 08`): `X86_64RegAllocLinkedSem.bswap16Reg .rax`, clobbers CF/OF.
const ROL_AX_8: [u8; 4] = [0x66, 0xc1, 0xc0, 0x08];

static TEMP_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

fn proof_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verification/gpu-lower/proofs")
}

/// Private `0o700` temporary directory with PID + monotonic counter + nanosecond nonce,
/// created exclusively via `DirBuilder::create` and automatically removed on `Drop`.
struct PrivateTempDir {
    path: PathBuf,
}

impl PrivateTempDir {
    fn new(label: &str) -> Self {
        let pid = std::process::id();
        let base = std::env::temp_dir();
        for _ in 0..64 {
            let seq = TEMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
            let nonce = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_or(0u128, |d| d.as_nanos());
            let dir = base.join(format!("noble-stale-flag-ctrl-{label}-{pid}-{seq}-{nonce:x}"));
            match fs::DirBuilder::new().mode(0o700).create(&dir) {
                Ok(()) => return Self { path: dir },
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("create private 0o700 temp dir `{}`: {e}", dir.display()),
            }
        }
        panic!("exhausted private temp dir attempts for `{label}`");
    }
}

impl Deref for PrivateTempDir {
    type Target = Path;

    fn deref(&self) -> &Self::Target {
        &self.path
    }
}

impl Drop for PrivateTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

enum SharedOleanDir {
    EnvOverride(PathBuf),
    Private(Arc<PrivateTempDir>),
}

impl SharedOleanDir {
    fn oleans_path(&self) -> PathBuf {
        match self {
            Self::EnvOverride(p) => p.clone(),
            Self::Private(guard) => guard.join("oleans"),
        }
    }
}

fn make_temp_dir(label: &str) -> PrivateTempDir {
    PrivateTempDir::new(label)
}

/// Shared 12-module base `.olean` directory (contains the entire closure for all 4 routes:
/// `X86_64CallLinkSem`, `X86_64StoreWorldSem`, `X86_64RegAllocSem`, `X86_64RegAllocLinkedSem`).
/// Reuses prebuilt `.olean`s ONLY when `NOBLE_TEST_REGALLOC_LINKED_OLEAN_DIR` is explicitly set;
/// otherwise cold-builds once into a private `0o700` PID+nonce temp dir cleaned up on `Drop`.
fn shared_all_base_oleans_dir() -> SharedOleanDir {
    if let Ok(raw) = std::env::var("NOBLE_TEST_REGALLOC_LINKED_OLEAN_DIR") {
        let candidate = PathBuf::from(raw);
        if REGALLOC_LINKED_LEAN_MODULES
            .iter()
            .chain(CALL_LINK_LEAN_MODULES.iter())
            .all(|m| candidate.join(format!("{m}.olean")).is_file())
        {
            return SharedOleanDir::EnvOverride(candidate);
        }
    }
    static SHARED: Mutex<Option<Weak<PrivateTempDir>>> = Mutex::new(None);
    let mut slot = SHARED.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(existing) = slot.as_ref().and_then(Weak::upgrade) {
        return SharedOleanDir::Private(existing);
    }
    let pdir = proof_dir();
    let root = PrivateTempDir::new("shared-oleans");
    let tc = PinnedToolchain::verify(Path::new(DEFAULT_LEAN_BIN), &LeanTrustOptions::default())
        .expect("verify pinned Lean 4.35 toolchain");
    let snap_ra = SourceSnapshot::materialize_approved_closure(
        &root.join("src_snapshot_ra"),
        ApprovedSourceClosure::StoreWorldRegallocLinked,
        &pdir,
    )
    .expect("load StoreWorldRegallocLinked source snapshot");
    let built_ra = AdmittedBaseClosure::compile_from_snapshot(
        &tc,
        &snap_ra,
        &root.join("work_ra"),
        &root.join("staged_ra"),
        ApprovedSourceClosure::StoreWorldRegallocLinked.ordered_modules(),
        360_000,
    )
    .expect("compile 12-module regalloc linked base closure");
    let snap_cl = SourceSnapshot::materialize_approved_closure(
        &root.join("src_snapshot_cl"),
        ApprovedSourceClosure::Linked,
        &pdir,
    )
    .expect("load Linked source snapshot");
    let built_cl = AdmittedBaseClosure::compile_from_snapshot(
        &tc,
        &snap_cl,
        &root.join("work_cl"),
        &root.join("staged_cl"),
        ApprovedSourceClosure::Linked.ordered_modules(),
        360_000,
    )
    .expect("compile Linked base closure");
    let out_dir = root.join("oleans");
    fs::DirBuilder::new()
        .mode(0o700)
        .create(&out_dir)
        .expect("mkdir private shared oleans");
    for &m in ApprovedSourceClosure::StoreWorldRegallocLinked.ordered_modules() {
        fs::copy(
            built_ra.staged_base_dir().join(format!("{m}.olean")),
            out_dir.join(format!("{m}.olean")),
        )
        .expect("copy compiled regalloc base olean");
    }
    for &m in ApprovedSourceClosure::Linked.ordered_modules() {
        let dst = out_dir.join(format!("{m}.olean"));
        if !dst.is_file() {
            fs::copy(built_cl.staged_base_dir().join(format!("{m}.olean")), dst)
                .expect("copy compiled call-link base olean");
        }
    }
    for sub in [
        "src_snapshot_ra",
        "work_ra",
        "staged_ra",
        "src_snapshot_cl",
        "work_cl",
        "staged_cl",
    ] {
        let _ = fs::remove_dir_all(root.join(sub));
    }
    let arc = Arc::new(root);
    *slot = Some(Arc::downgrade(&arc));
    SharedOleanDir::Private(arc)
}

/// Stage a subset of `.olean`s into `dest_dir`, optionally writing a `BaseOleansManifest`,
/// and return `(SharedOleanDir, LeanTrustOptions)` with exact per-module BLAKE3 pins.
fn prepare_pinned_olean_cache(
    dest_dir: &Path,
    modules: &[&str],
    manifest_spec: Option<(&str, &str, &str, &str)>,
) -> (SharedOleanDir, LeanTrustOptions) {
    let shared = shared_all_base_oleans_dir();
    let src_dir = shared.oleans_path();
    fs::create_dir_all(dest_dir).expect("create olean cache dir");
    let mut mod_hashes = BTreeMap::new();
    for &m in modules {
        let bytes = fs::read(src_dir.join(format!("{m}.olean")))
            .expect("read shared base olean");
        let h = blake3::hash(&bytes).to_hex().to_string();
        fs::write(dest_dir.join(format!("{m}.olean")), &bytes)
            .expect("write staged base olean");
        mod_hashes.insert(m.to_string(), h);
    }
    if let Some((filename, schema, domain, semantics_blake3)) = manifest_spec {
        let manifest_blake3 = compute_base_oleans_manifest_blake3_for(
            schema,
            domain,
            semantics_blake3,
            PINNED_LEAN_435_BINARY_SHA256,
            &mod_hashes,
        );
        let manifest = BaseOleansManifest {
            schema: schema.to_string(),
            semantics_blake3: semantics_blake3.to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            modules: mod_hashes.clone(),
            manifest_blake3,
        };
        let json = serde_json::to_string_pretty(&manifest).expect("serialize base manifest");
        fs::write(dest_dir.join(filename), json).expect("write base-oleans-manifest.json");
    }
    (
        shared,
        LeanTrustOptions {
            require_pinned_oleans: true,
            expected_olean_blake3: mod_hashes,
            ..LeanTrustOptions::default()
        },
    )
}

/// Build a minimal loader-valid `ET_DYN` ELF64 `.so` defining dynamic symbol `sym_name`
/// pointing at exact `text_bytes`.
fn build_test_dynamic_symbol_elf(sym_name: &str, text_bytes: &[u8]) -> Vec<u8> {
    let text_vaddr: u64 = 0x1000;
    let text_off: usize = 0x1000;

    let mut dynstr = vec![0u8];
    let sym_name_off = dynstr.len() as u32;
    dynstr.extend_from_slice(sym_name.as_bytes());
    dynstr.push(0);

    let mut dynsym = vec![0u8; 48];
    dynsym[24..28].copy_from_slice(&sym_name_off.to_le_bytes());
    dynsym[28] = (1 << 4) | 2; // STB_GLOBAL | STT_FUNC
    dynsym[29] = 0;
    dynsym[30..32].copy_from_slice(&3u16.to_le_bytes()); // section 3 = .text
    dynsym[32..40].copy_from_slice(&text_vaddr.to_le_bytes());
    dynsym[40..48].copy_from_slice(&(text_bytes.len() as u64).to_le_bytes());

    let dynsym_off: usize = 0x200;
    let hash_off: usize = 0x240;
    let dynstr_off: usize = 0x280;
    let dynamic_off: usize = 0x300;
    let mut sysv_hash = Vec::with_capacity(20);
    for word in [1u32, 2u32, 1u32, 0u32, 0u32] {
        sysv_hash.extend_from_slice(&word.to_le_bytes());
    }
    let mut dyn_bytes = Vec::new();
    for (tag, val) in [
        (4u64, hash_off as u64),
        (6u64, dynsym_off as u64),
        (5u64, dynstr_off as u64),
        (10u64, dynstr.len() as u64),
        (11u64, 24u64),
        (0u64, 0u64),
    ] {
        dyn_bytes.extend_from_slice(&tag.to_le_bytes());
        dyn_bytes.extend_from_slice(&val.to_le_bytes());
    }

    let mut shstrtab = vec![0u8];
    let mut add_shstr = |s: &str| -> u32 {
        let o = shstrtab.len() as u32;
        shstrtab.extend_from_slice(s.as_bytes());
        shstrtab.push(0);
        o
    };
    let sh_dynsym_name = add_shstr(".dynsym");
    let sh_dynstr_name = add_shstr(".dynstr");
    let sh_text_name = add_shstr(".text");
    let sh_dynamic_name = add_shstr(".dynamic");
    let sh_shstrtab_name = add_shstr(".shstrtab");

    let shstrtab_off = (text_off + text_bytes.len() + 15) & !15;
    let shoff = (shstrtab_off + shstrtab.len() + 15) & !15;
    let num_shdrs = 6usize;
    let mut elf = vec![0u8; shoff + num_shdrs * 64];

    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&4u16.to_le_bytes());
    elf[58..60].copy_from_slice(&64u16.to_le_bytes());
    elf[60..62].copy_from_slice(&(num_shdrs as u16).to_le_bytes());
    elf[62..64].copy_from_slice(&5u16.to_le_bytes());

    let phdrs = [
        (1u32, 4u32, 0u64, 0u64, 0x400u64, 0x400u64, 0x1000u64),
        (
            1u32,
            5u32, // PF_R | PF_X
            text_off as u64,
            text_vaddr,
            text_bytes.len() as u64,
            text_bytes.len() as u64,
            0x1000u64,
        ),
        (
            2u32,
            4u32,
            dynamic_off as u64,
            dynamic_off as u64,
            dyn_bytes.len() as u64,
            dyn_bytes.len() as u64,
            8u64,
        ),
        (0x6474e551u32, 6u32, 0u64, 0u64, 0u64, 0u64, 0x10u64),
    ];
    for (i, (pt, pf, off, va, fsz, msz, align)) in phdrs.into_iter().enumerate() {
        let b = 64 + i * 56;
        elf[b..b + 4].copy_from_slice(&pt.to_le_bytes());
        elf[b + 4..b + 8].copy_from_slice(&pf.to_le_bytes());
        elf[b + 8..b + 16].copy_from_slice(&off.to_le_bytes());
        elf[b + 16..b + 24].copy_from_slice(&va.to_le_bytes());
        elf[b + 24..b + 32].copy_from_slice(&va.to_le_bytes());
        elf[b + 32..b + 40].copy_from_slice(&fsz.to_le_bytes());
        elf[b + 40..b + 48].copy_from_slice(&msz.to_le_bytes());
        elf[b + 48..b + 56].copy_from_slice(&align.to_le_bytes());
    }

    elf[dynsym_off..dynsym_off + dynsym.len()].copy_from_slice(&dynsym);
    elf[hash_off..hash_off + sysv_hash.len()].copy_from_slice(&sysv_hash);
    elf[dynstr_off..dynstr_off + dynstr.len()].copy_from_slice(&dynstr);
    elf[dynamic_off..dynamic_off + dyn_bytes.len()].copy_from_slice(&dyn_bytes);
    elf[text_off..text_off + text_bytes.len()].copy_from_slice(text_bytes);
    elf[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(&shstrtab);

    let write_shdr = |elf: &mut [u8],
                      idx: usize,
                      sh_name: u32,
                      sh_type: u32,
                      sh_flags: u64,
                      sh_addr: u64,
                      sh_offset: u64,
                      sh_size: u64,
                      sh_link: u32,
                      sh_info: u32,
                      sh_addralign: u64,
                      sh_entsize: u64| {
        let b = shoff + idx * 64;
        elf[b..b + 4].copy_from_slice(&sh_name.to_le_bytes());
        elf[b + 4..b + 8].copy_from_slice(&sh_type.to_le_bytes());
        elf[b + 8..b + 16].copy_from_slice(&sh_flags.to_le_bytes());
        elf[b + 16..b + 24].copy_from_slice(&sh_addr.to_le_bytes());
        elf[b + 24..b + 32].copy_from_slice(&sh_offset.to_le_bytes());
        elf[b + 32..b + 40].copy_from_slice(&sh_size.to_le_bytes());
        elf[b + 40..b + 44].copy_from_slice(&sh_link.to_le_bytes());
        elf[b + 44..b + 48].copy_from_slice(&sh_info.to_le_bytes());
        elf[b + 48..b + 56].copy_from_slice(&sh_addralign.to_le_bytes());
        elf[b + 56..b + 64].copy_from_slice(&sh_entsize.to_le_bytes());
    };
    write_shdr(
        &mut elf,
        1,
        sh_dynsym_name,
        11,
        0x2,
        dynsym_off as u64,
        dynsym_off as u64,
        dynsym.len() as u64,
        2,
        1,
        8,
        24,
    );
    write_shdr(
        &mut elf,
        2,
        sh_dynstr_name,
        3,
        0x2,
        dynstr_off as u64,
        dynstr_off as u64,
        dynstr.len() as u64,
        0,
        0,
        1,
        0,
    );
    write_shdr(
        &mut elf,
        3,
        sh_text_name,
        1,
        0x6,
        text_vaddr,
        text_off as u64,
        text_bytes.len() as u64,
        0,
        0,
        16,
        0,
    );
    write_shdr(
        &mut elf,
        4,
        sh_dynamic_name,
        6,
        0x2,
        dynamic_off as u64,
        dynamic_off as u64,
        dyn_bytes.len() as u64,
        2,
        0,
        8,
        16,
    );
    write_shdr(
        &mut elf,
        5,
        sh_shstrtab_name,
        3,
        0,
        0,
        shstrtab_off as u64,
        shstrtab.len() as u64,
        0,
        0,
        1,
        0,
    );
    elf
}

// ============================================================================
// Minimal x86-64 Instruction Encoders (exact match to Lean validators)
// ============================================================================

#[derive(Clone, Copy)]
enum Reg {
    Rax = 0,
    Rcx = 1,
    Rdx = 2,
    Rbx = 3,
    Rsi = 6,
    Rdi = 7,
    R8 = 8,
    R9 = 9,
    R10 = 10,
    R11 = 11,
    R12 = 12,
}

impl Reg {
    const fn is_ext(self) -> bool {
        (self as u8) >= 8
    }
    const fn low3(self) -> u8 {
        (self as u8) & 7
    }
}

const fn rex_byte(w: bool, r: bool, x: bool, b: bool) -> u8 {
    0x40 | ((w as u8) << 3) | ((r as u8) << 2) | ((x as u8) << 1) | (b as u8)
}

fn push_reg(out: &mut Vec<u8>, r: Reg) {
    if r.is_ext() {
        out.push(0x41);
    }
    out.push(0x50 | r.low3());
}

fn pop_reg(out: &mut Vec<u8>, r: Reg) {
    if r.is_ext() {
        out.push(0x41);
    }
    out.push(0x58 | r.low3());
}

fn mov_rr(out: &mut Vec<u8>, dst: Reg, src: Reg) {
    out.push(rex_byte(true, src.is_ext(), false, dst.is_ext()));
    out.push(0x89);
    out.push(0xc0 | (src.low3() << 3) | dst.low3());
}

fn add_rr(out: &mut Vec<u8>, dst: Reg, src: Reg) {
    out.push(rex_byte(true, src.is_ext(), false, dst.is_ext()));
    out.push(0x01);
    out.push(0xc0 | (src.low3() << 3) | dst.low3());
}

fn sub_rr(out: &mut Vec<u8>, dst: Reg, src: Reg) {
    out.push(rex_byte(true, src.is_ext(), false, dst.is_ext()));
    out.push(0x29);
    out.push(0xc0 | (src.low3() << 3) | dst.low3());
}

fn cmp_rr(out: &mut Vec<u8>, lhs: Reg, rhs: Reg) {
    out.push(rex_byte(true, rhs.is_ext(), false, lhs.is_ext()));
    out.push(0x39);
    out.push(0xc0 | (rhs.low3() << 3) | lhs.low3());
}

fn test_self(out: &mut Vec<u8>, r: Reg) {
    out.push(rex_byte(true, r.is_ext(), false, r.is_ext()));
    out.push(0x85);
    out.push(0xc0 | (r.low3() << 3) | r.low3());
}

fn sete_al(out: &mut Vec<u8>) {
    out.extend_from_slice(&[0x0f, 0x94, 0xc0]);
}

/// `X86_64RegAllocSem` / `X86_64RegAllocLinkedSem` encoding of `movzxAl dst` (32-bit zero-ext).
fn movzx_al_regalloc(out: &mut Vec<u8>, dst: Reg) {
    if dst.is_ext() {
        out.push(0x44);
    }
    out.extend_from_slice(&[0x0f, 0xb6, 0xc0 | (dst.low3() << 3)]);
}

fn je_rel32(out: &mut Vec<u8>, rel: i32) {
    out.extend_from_slice(&[0x0f, 0x84]);
    out.extend_from_slice(&rel.to_le_bytes());
}

fn jmp_rel32(out: &mut Vec<u8>, rel: i32) {
    out.push(0xe9);
    out.extend_from_slice(&rel.to_le_bytes());
}

/// Stack-slot `loadSlotBytes r s` (`X86_64CallLinkSem` / `X86_64StoreWorldSem`).
fn load_slot_bytes(out: &mut Vec<u8>, r: Reg, slot: u32) {
    let modrm = match r {
        Reg::Rax => 0x84u8,
        Reg::Rcx => 0x8cu8,
        Reg::Rdx => 0x94u8,
        Reg::Rsi => 0xb4u8,
        Reg::Rdi => 0xbcu8,
        _ => panic!("unsupported stack-slot reg"),
    };
    out.extend_from_slice(&[0x48, 0x8b, modrm, 0x24]);
    out.extend_from_slice(&(slot * 8).to_le_bytes());
}

/// Stack-slot `storeSlotBytes r s` (`X86_64CallLinkSem` / `X86_64StoreWorldSem`).
fn store_slot_bytes(out: &mut Vec<u8>, r: Reg, slot: u32) {
    let modrm = match r {
        Reg::Rax => 0x84u8,
        Reg::Rcx => 0x8cu8,
        Reg::Rdx => 0x94u8,
        Reg::Rsi => 0xb4u8,
        Reg::Rdi => 0xbcu8,
        _ => panic!("unsupported stack-slot reg"),
    };
    out.extend_from_slice(&[0x48, 0x89, modrm, 0x24]);
    out.extend_from_slice(&(slot * 8).to_le_bytes());
}

/// Helper: insert `patch` immediately after the first occurrence of `anchor` in `bytes`.
fn insert_after(bytes: &[u8], anchor: &[u8], patch: &[u8]) -> Vec<u8> {
    let pos = bytes
        .windows(anchor.len())
        .position(|w| w == anchor)
        .expect("anchor bytes must exist in baseline image");
    let split = pos + anchor.len();
    let mut out = Vec::with_capacity(bytes.len() + patch.len());
    out.extend_from_slice(&bytes[..split]);
    out.extend_from_slice(patch);
    out.extend_from_slice(&bytes[split..]);
    out
}

/// Helper: replace exact slice `needle` (same length as `replacement`) at its first occurrence.
fn replace_exact_len(bytes: &[u8], needle: &[u8], replacement: &[u8]) -> Vec<u8> {
    assert_eq!(needle.len(), replacement.len(), "replacement must preserve length");
    let pos = bytes
        .windows(needle.len())
        .position(|w| w == needle)
        .expect("needle bytes must exist in baseline image");
    let mut out = bytes.to_vec();
    out[pos..pos + needle.len()].copy_from_slice(replacement);
    out
}

// ============================================================================
// Baseline Byte Builders for `PROBE_SSA_SRC`
// ============================================================================

/// Exact baseline bytes accepted by `X86_64RegAllocSem.validateRegAllocProg` for `PROBE_SSA_SRC`
/// with slot layout: 0->r8, 1->r9, 2->r10, 3->r11, 4->rbx, 5->r12; saved=[rbx, r12]; frame=0.
fn build_regalloc_leaf_baseline() -> Vec<u8> {
    let mut b = Vec::new();
    // Prologue: push rbx; push r12; mov r8, rdi; mov r9, rsi; mov r10, rdx; mov r11, rcx
    push_reg(&mut b, Reg::Rbx);
    push_reg(&mut b, Reg::R12);
    mov_rr(&mut b, Reg::R8, Reg::Rdi);
    mov_rr(&mut b, Reg::R9, Reg::Rsi);
    mov_rr(&mut b, Reg::R10, Reg::Rdx);
    mov_rr(&mut b, Reg::R11, Reg::Rcx);

    // %eq (rbx) = i64.eq %a (r8), %b (r9):
    //   cmp r8, r9; sete al; movzx ebx, al
    cmp_rr(&mut b, Reg::R8, Reg::R9);
    sete_al(&mut b);
    movzx_al_regalloc(&mut b, Reg::Rbx);

    // Then branch: %res (r12) = i64.add %c (r10), %d (r11)
    //   mov r12, r10; add r12, r11
    let mut then_bs = Vec::new();
    mov_rr(&mut then_bs, Reg::R12, Reg::R10);
    add_rr(&mut then_bs, Reg::R12, Reg::R11);

    // Else branch: %res (r12) = i64.sub %c (r10), %d (r11)
    //   mov r12, r10; sub r12, r11
    let mut else_bs = Vec::new();
    mov_rr(&mut else_bs, Reg::R12, Reg::R10);
    sub_rr(&mut else_bs, Reg::R12, Reg::R11);

    // if %eq (rbx): test rbx, rbx; je (then.len + 5); then_bs; jmp (else.len); else_bs
    test_self(&mut b, Reg::Rbx);
    je_rel32(&mut b, (then_bs.len() + 5) as i32);
    b.extend_from_slice(&then_bs);
    jmp_rel32(&mut b, else_bs.len() as i32);
    b.extend_from_slice(&else_bs);

    // Epilogue: mov rax, r12; pop r12; pop rbx; ret
    mov_rr(&mut b, Reg::Rax, Reg::R12);
    pop_reg(&mut b, Reg::R12);
    pop_reg(&mut b, Reg::Rbx);
    b.push(0xc3);
    b
}

/// Exact baseline bytes accepted by `X86_64RegAllocLinkedSem.validateRALinked` for `PROBE_SSA_SRC`
/// with slot layout: 0->r8, 1->r9, 2->r10, 3->r11, 4->rbx, 5->r12; saved=[rbx, r12]; frame=0.
fn build_regalloc_linked_baseline() -> Vec<u8> {
    let mut b = Vec::new();
    // Prologue: push rbx; push r12; mov r8, rdi; mov r9, rsi; mov r10, rdx; mov r11, rcx
    push_reg(&mut b, Reg::Rbx);
    push_reg(&mut b, Reg::R12);
    mov_rr(&mut b, Reg::R8, Reg::Rdi);
    mov_rr(&mut b, Reg::R9, Reg::Rsi);
    mov_rr(&mut b, Reg::R10, Reg::Rdx);
    mov_rr(&mut b, Reg::R11, Reg::Rcx);

    // %eq (rbx) = i64.eq %a (r8), %b (r9):
    //   mov rax, r8; mov rcx, r9; cmp rax, rcx; sete al; movzx eax, al; mov rbx, rax
    mov_rr(&mut b, Reg::Rax, Reg::R8);
    mov_rr(&mut b, Reg::Rcx, Reg::R9);
    cmp_rr(&mut b, Reg::Rax, Reg::Rcx);
    sete_al(&mut b);
    movzx_al_regalloc(&mut b, Reg::Rax);
    mov_rr(&mut b, Reg::Rbx, Reg::Rax);

    // Then branch: %res (r12) = i64.add %c (r10), %d (r11)
    let mut then_bs = Vec::new();
    mov_rr(&mut then_bs, Reg::Rax, Reg::R10);
    mov_rr(&mut then_bs, Reg::Rcx, Reg::R11);
    add_rr(&mut then_bs, Reg::Rax, Reg::Rcx);
    mov_rr(&mut then_bs, Reg::R12, Reg::Rax);

    // Else branch: %res (r12) = i64.sub %c (r10), %d (r11)
    let mut else_bs = Vec::new();
    mov_rr(&mut else_bs, Reg::Rax, Reg::R10);
    mov_rr(&mut else_bs, Reg::Rcx, Reg::R11);
    sub_rr(&mut else_bs, Reg::Rax, Reg::Rcx);
    mov_rr(&mut else_bs, Reg::R12, Reg::Rax);

    // if %eq (rbx): test rbx, rbx; je (then.len + 5); then_bs; jmp (else.len); else_bs
    test_self(&mut b, Reg::Rbx);
    je_rel32(&mut b, (then_bs.len() + 5) as i32);
    b.extend_from_slice(&then_bs);
    jmp_rel32(&mut b, else_bs.len() as i32);
    b.extend_from_slice(&else_bs);

    // Epilogue: mov rax, r12; pop r12; pop rbx; ret
    mov_rr(&mut b, Reg::Rax, Reg::R12);
    pop_reg(&mut b, Reg::R12);
    pop_reg(&mut b, Reg::Rbx);
    b.push(0xc3);
    b
}

/// Exact baseline bytes accepted by BOTH `X86_64StoreWorldSem.validateStoreWorldLinked`
/// and `X86_64CallLinkSem.validateLinkedBinary` for `PROBE_SSA_SRC` (`frame_bytes = 48`).
fn build_stack_frame_baseline(frame_bytes: u32) -> Vec<u8> {
    let mut b = Vec::new();
    // Prologue: push rbx; sub rsp, imm32; store arg slots 0..3
    b.extend_from_slice(&[0x53, 0x48, 0x81, 0xec]);
    b.extend_from_slice(&frame_bytes.to_le_bytes());
    store_slot_bytes(&mut b, Reg::Rdi, 0);
    store_slot_bytes(&mut b, Reg::Rsi, 1);
    store_slot_bytes(&mut b, Reg::Rdx, 2);
    store_slot_bytes(&mut b, Reg::Rcx, 3);

    // %eq (slot 4) = i64.eq %a (slot 0), %b (slot 1):
    //   load rax, [rsp+0]; load rcx, [rsp+8];
    //   cmp rax, rcx (48 39 c8); sete al (0f 94 c0); movzx rax, al (48 0f b6 c0);
    //   store [rsp+32], rax
    load_slot_bytes(&mut b, Reg::Rax, 0);
    load_slot_bytes(&mut b, Reg::Rcx, 1);
    b.extend_from_slice(&[0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]);
    store_slot_bytes(&mut b, Reg::Rax, 4);

    // Then branch: %res (slot 5) = i64.add %c (slot 2), %d (slot 3)
    let mut then_bs = Vec::new();
    load_slot_bytes(&mut then_bs, Reg::Rax, 2);
    load_slot_bytes(&mut then_bs, Reg::Rcx, 3);
    then_bs.extend_from_slice(&ADD_RAX_RCX);
    store_slot_bytes(&mut then_bs, Reg::Rax, 5);

    // Else branch: %res (slot 5) = i64.sub %c (slot 2), %d (slot 3)
    let mut else_bs = Vec::new();
    load_slot_bytes(&mut else_bs, Reg::Rax, 2);
    load_slot_bytes(&mut else_bs, Reg::Rcx, 3);
    else_bs.extend_from_slice(&[0x48, 0x29, 0xc8]);
    store_slot_bytes(&mut else_bs, Reg::Rax, 5);

    // if %eq (slot 4):
    //   load rax, [rsp+32]; test rax, rax (48 85 c0); je (then.len + 5);
    //   then_bs; jmp (else.len); else_bs
    load_slot_bytes(&mut b, Reg::Rax, 4);
    b.extend_from_slice(&[0x48, 0x85, 0xc0]);
    je_rel32(&mut b, (then_bs.len() + 5) as i32);
    b.extend_from_slice(&then_bs);
    jmp_rel32(&mut b, else_bs.len() as i32);
    b.extend_from_slice(&else_bs);

    // Epilogue: load rax, [rsp+40]; add rsp, imm32; pop rbx; ret
    load_slot_bytes(&mut b, Reg::Rax, 5);
    b.extend_from_slice(&[0x48, 0x81, 0xc4]);
    b.extend_from_slice(&frame_bytes.to_le_bytes());
    b.extend_from_slice(&[0x5b, 0xc3]);
    b
}

// ============================================================================
// Route 1: `regalloc_leaf` (`X86_64RegAllocSem`)
// ============================================================================

#[test]
fn regalloc_leaf_stale_flag_controls() {
    let dir = make_temp_dir("regalloc-leaf");
    let ssa_path = dir.join("probe.nssa");
    fs::write(&ssa_path, PROBE_SSA_SRC).expect("write probe.nssa");

    let parsed = parse_store_world_ssa(PROBE_SSA_SRC, &CalleeRegistry::with_builtin_proved_kernels())
        .expect("parse StoreWorld probe");
    let alloc_map = RegallocAllocMapInput {
        schema: REGALLOC_ALLOC_MAP_SCHEMA.to_string(),
        fn_name: PROBE_FN_NAME.to_string(),
        ssa_blake3: parsed.ssa_blake3().to_string(),
        num_slots: 6,
        ret_slot: 5,
        slot_locations: vec![
            RegallocAllocSlotEntry { slot: 0, location: RegallocAllocSlotLoc::Reg { reg: "r8".to_string() } },
            RegallocAllocSlotEntry { slot: 1, location: RegallocAllocSlotLoc::Reg { reg: "r9".to_string() } },
            RegallocAllocSlotEntry { slot: 2, location: RegallocAllocSlotLoc::Reg { reg: "r10".to_string() } },
            RegallocAllocSlotEntry { slot: 3, location: RegallocAllocSlotLoc::Reg { reg: "r11".to_string() } },
            RegallocAllocSlotEntry { slot: 4, location: RegallocAllocSlotLoc::Reg { reg: "rbx".to_string() } },
            RegallocAllocSlotEntry { slot: 5, location: RegallocAllocSlotLoc::Reg { reg: "r12".to_string() } },
        ],
        callee_saved_pushed: vec!["rbx".to_string(), "r12".to_string()],
        frame_bytes: 0,
        static_stack_bound_bytes: 16,
        reg_pool: ALLOCATABLE_REG_NAMES.iter().map(|s| (*s).to_string()).collect(),
        regs_allocated: 6,
        spilled_slots: 0,
        spill_frame_slots: 0,
        const_folded_slots: 0,
        fused_cond_slots: 0,
        dead_slots: 0,
    };
    let alloc_path = dir.join("alloc_leaf.json");
    fs::write(
        &alloc_path,
        serde_json::to_string_pretty(&alloc_map).expect("serialize leaf alloc map"),
    )
    .expect("write leaf alloc map");

    let olean_cache = dir.join("oleans");
    let (_shared_oleans, trust) = prepare_pinned_olean_cache(&olean_cache, &["X86_64RegAllocSem"], None);

    let run_with_text = |label: &str, text: &[u8]| {
        let elf_path = dir.join(format!("{label}.so"));
        fs::write(&elf_path, build_test_dynamic_symbol_elf(PROBE_FN_NAME, text))
            .expect("write test .so");
        run_verify_store_world_regalloc_pcc(&VerifyStoreWorldRegallocPccArgs {
            ssa_path: ssa_path.clone(),
            elf_path,
            alloc_map_path: alloc_path.clone(),
            out_lean: None,
            elf_symbol: None,
            callee_store: None,
            expected_callee_store_blake3: None,
            require_pinned_store: false,
            proof_dir: proof_dir(),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            olean_dir: Some(olean_cache.clone()),
            independent_kernel: false,
            timeout_ms: 120_000,
            trust: trust.clone(),
        })
    };

    // Positive non-vacuity baseline
    let baseline = build_regalloc_leaf_baseline();
    let ok = run_with_text("baseline", &baseline)
        .expect("untampered regalloc_leaf baseline MUST verify");
    assert!(ok.verified);
    assert_eq!(ok.verification_scope, "component_elf_so_regalloc_leaf");

    // Control A1 (inserted): `cmp r8, r9; add rax, rcx; sete al`
    let mut cmp_r8_r9 = Vec::new();
    cmp_rr(&mut cmp_r8_r9, Reg::R8, Reg::R9);
    let tamper_cmp_add_sete = insert_after(&baseline, &cmp_r8_r9, &ADD_RAX_RCX);
    let err_a1 = run_with_text("tamper_cmp_add_sete", &tamper_cmp_add_sete)
        .expect_err("regalloc_leaf MUST reject `cmp; add; sete` stale-flag sequence");
    assert_eq!(err_a1.code, "E_PCC_REGALLOC_BYTES_MISMATCH", "unexpected error: {err_a1:?}");
    assert!(err_a1.lean_ms.is_some(), "must reach Lean 4.35 validator: {err_a1:?}");
    assert!(
        err_a1.lean_output.as_deref().unwrap_or("").contains("validateRegAllocProg"),
        "expected validateRegAllocProg rejection in Lean output: {err_a1:?}"
    );

    // Control A2 (inserted): `test rbx, rbx; add rax, rcx; je rel32`
    let mut test_rbx = Vec::new();
    test_self(&mut test_rbx, Reg::Rbx);
    let tamper_test_add_je = insert_after(&baseline, &test_rbx, &ADD_RAX_RCX);
    let err_a2 = run_with_text("tamper_test_add_je", &tamper_test_add_je)
        .expect_err("regalloc_leaf MUST reject `test; add; je` stale-flag sequence");
    assert_eq!(err_a2.code, "E_PCC_REGALLOC_BYTES_MISMATCH", "unexpected error: {err_a2:?}");
    assert!(err_a2.lean_ms.is_some(), "must reach Lean 4.35 validator: {err_a2:?}");
    assert!(
        err_a2.lean_output.as_deref().unwrap_or("").contains("validateRegAllocProg"),
        "expected validateRegAllocProg rejection in Lean output: {err_a2:?}"
    );

    // Control A3 (same-length): replace `test rbx, rbx` immediately before `je` with `add rax, rcx`
    let tamper_same_len_add_je = replace_exact_len(&baseline, &test_rbx, &ADD_RAX_RCX);
    assert_eq!(tamper_same_len_add_je.len(), baseline.len());
    let err_a3 = run_with_text("tamper_same_len_add_je", &tamper_same_len_add_je)
        .expect_err("regalloc_leaf MUST reject same-length `add; je` stale-flag tamper");
    assert_eq!(err_a3.code, "E_PCC_REGALLOC_BYTES_MISMATCH", "unexpected error: {err_a3:?}");
    assert!(err_a3.lean_ms.is_some(), "must reach Lean 4.35 validator: {err_a3:?}");
    assert!(
        err_a3.lean_output.as_deref().unwrap_or("").contains("validateRegAllocProg"),
        "expected validateRegAllocProg rejection in Lean output: {err_a3:?}"
    );
}

// ============================================================================
// Route 2: `regalloc_linked` (`X86_64RegAllocLinkedSem`)
// ============================================================================

#[test]
fn regalloc_linked_stale_flag_controls() {
    let dir = make_temp_dir("regalloc-linked");
    let ssa_path = dir.join("probe.nssa");
    fs::write(&ssa_path, PROBE_SSA_SRC).expect("write probe.nssa");

    let parsed = parse_store_world_ssa(PROBE_SSA_SRC, &CalleeRegistry::with_builtin_proved_kernels())
        .expect("parse StoreWorld probe");
    let alloc_map = RegallocLinkedAllocMapInput {
        schema: REGALLOC_LINKED_ALLOC_MAP_SCHEMA.to_string(),
        emit_mode: RegallocEmitModeInput::CanonicalLinkedPcc,
        fn_name: PROBE_FN_NAME.to_string(),
        ssa_blake3: parsed.ssa_blake3().to_string(),
        arg_count: 4,
        num_slots: 6,
        ret_slot: 5,
        slot_locations: vec![
            RegallocLinkedSlotEntryInput { slot: 0, location: RegallocLinkedSlotLocInput::Reg { reg: "r8".to_string() } },
            RegallocLinkedSlotEntryInput { slot: 1, location: RegallocLinkedSlotLocInput::Reg { reg: "r9".to_string() } },
            RegallocLinkedSlotEntryInput { slot: 2, location: RegallocLinkedSlotLocInput::Reg { reg: "r10".to_string() } },
            RegallocLinkedSlotEntryInput { slot: 3, location: RegallocLinkedSlotLocInput::Reg { reg: "r11".to_string() } },
            RegallocLinkedSlotEntryInput { slot: 4, location: RegallocLinkedSlotLocInput::Reg { reg: "rbx".to_string() } },
            RegallocLinkedSlotEntryInput { slot: 5, location: RegallocLinkedSlotLocInput::Reg { reg: "r12".to_string() } },
        ],
        callee_saved_pushed: vec!["rbx".to_string(), "r12".to_string()],
        frame_bytes: 0,
        max_spill_off: 0,
        wide_spills_triggered: false,
        caller_stack_bytes: 16,
        max_child_call_stack_bytes: 0,
        static_stack_bound_bytes: 16,
        pre_call_rsp_16_aligned: true,
        reg_pool: ALLOCATABLE_REG_NAMES.iter().map(|s| (*s).to_string()).collect(),
        regs_allocated: 6,
        spilled_slots: 0,
        spill_frame_slots: 0,
        const_folded_slots: 0,
        callee_placements: Vec::new(),
    };
    let alloc_path = dir.join("alloc_linked.json");
    fs::write(
        &alloc_path,
        serde_json::to_string_pretty(&alloc_map).expect("serialize linked alloc map"),
    )
    .expect("write linked alloc map");

    let olean_cache = dir.join("oleans");
    let (_shared_oleans, trust) = prepare_pinned_olean_cache(&olean_cache, REGALLOC_LINKED_LEAN_MODULES, None);

    let run_with_text = |label: &str, text: &[u8]| {
        let elf_path = dir.join(format!("{label}.so"));
        fs::write(&elf_path, build_test_dynamic_symbol_elf(PROBE_FN_NAME, text))
            .expect("write test .so");
        run_verify_store_world_regalloc_pcc(&VerifyStoreWorldRegallocPccArgs {
            ssa_path: ssa_path.clone(),
            elf_path,
            alloc_map_path: alloc_path.clone(),
            out_lean: None,
            elf_symbol: None,
            callee_store: None,
            expected_callee_store_blake3: None,
            require_pinned_store: false,
            proof_dir: proof_dir(),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            olean_dir: Some(olean_cache.clone()),
            independent_kernel: false,
            timeout_ms: 120_000,
            trust: trust.clone(),
        })
    };

    // Positive non-vacuity baseline
    let baseline = build_regalloc_linked_baseline();
    let ok = run_with_text("baseline", &baseline)
        .expect("untampered regalloc_linked baseline MUST verify");
    assert!(ok.verified);
    assert_eq!(ok.verification_scope, "component_elf_so_regalloc_linked");
    assert!(ok.source_equivalence_verified);
    assert!(ok.access_safety_verified);
    assert!(ok.entry_pre_inhabited_verified);

    // Control B1 (same-length, reaches Lean `validateRALinked` directly):
    // Replace 12-byte `[cmp rax,rcx; sete al; movzx eax,al; mov rbx,rax]`
    // with    12-byte `[cmp rax,rcx; add rax,rcx; sete al; mov rbx,rax]`.
    let mut orig_cmp_block = Vec::new();
    cmp_rr(&mut orig_cmp_block, Reg::Rax, Reg::Rcx);
    sete_al(&mut orig_cmp_block);
    movzx_al_regalloc(&mut orig_cmp_block, Reg::Rax);
    mov_rr(&mut orig_cmp_block, Reg::Rbx, Reg::Rax);

    let mut stale_cmp_add_sete = Vec::new();
    cmp_rr(&mut stale_cmp_add_sete, Reg::Rax, Reg::Rcx);
    stale_cmp_add_sete.extend_from_slice(&ADD_RAX_RCX);
    sete_al(&mut stale_cmp_add_sete);
    mov_rr(&mut stale_cmp_add_sete, Reg::Rbx, Reg::Rax);

    let tamper_b1 = replace_exact_len(&baseline, &orig_cmp_block, &stale_cmp_add_sete);
    assert_eq!(tamper_b1.len(), baseline.len());
    let err_b1 = run_with_text("tamper_same_len_cmp_add_sete", &tamper_b1)
        .expect_err("regalloc_linked MUST reject same-length `cmp; add; sete` in Lean");
    assert_eq!(err_b1.code, "E_PCC_REGALLOC_BYTES_MISMATCH", "unexpected error: {err_b1:?}");
    assert!(err_b1.lean_ms.is_some(), "must reach Lean 4.35 validator: {err_b1:?}");
    assert!(
        err_b1.lean_output.as_deref().unwrap_or("").contains("validateRALinked"),
        "expected validateRALinked rejection in Lean output: {err_b1:?}"
    );

    // Control B2 (same-length, reaches Lean `validateRALinked` directly):
    // Replace `test rbx, rbx` right before `je rel32` with `add rax, rcx`.
    let mut test_rbx = Vec::new();
    test_self(&mut test_rbx, Reg::Rbx);
    let tamper_b2 = replace_exact_len(&baseline, &test_rbx, &ADD_RAX_RCX);
    assert_eq!(tamper_b2.len(), baseline.len());
    let err_b2 = run_with_text("tamper_same_len_add_je", &tamper_b2)
        .expect_err("regalloc_linked MUST reject same-length `add; je` in Lean");
    assert_eq!(err_b2.code, "E_PCC_REGALLOC_BYTES_MISMATCH", "unexpected error: {err_b2:?}");
    assert!(err_b2.lean_ms.is_some(), "must reach Lean 4.35 validator: {err_b2:?}");
    assert!(
        err_b2.lean_output.as_deref().unwrap_or("").contains("validateRALinked"),
        "expected validateRALinked rejection in Lean output: {err_b2:?}"
    );

    // Control B3 (same-length, reaches Lean `validateRALinked` directly):
    // `cmp rax, rcx; rol ax, 8 (bswap16Reg .rax); sete al; push rbx; pop rbx` (12 B exact).
    // Verifies the 16-bit rotate-based `bswap16Reg` flag-clobbering case in `X86_64RegAllocLinkedSem`.
    let mut stale_cmp_rol16_sete = Vec::new();
    cmp_rr(&mut stale_cmp_rol16_sete, Reg::Rax, Reg::Rcx);
    stale_cmp_rol16_sete.extend_from_slice(&ROL_AX_8);
    sete_al(&mut stale_cmp_rol16_sete);
    push_reg(&mut stale_cmp_rol16_sete, Reg::Rbx);
    pop_reg(&mut stale_cmp_rol16_sete, Reg::Rbx);

    let tamper_b3 = replace_exact_len(&baseline, &orig_cmp_block, &stale_cmp_rol16_sete);
    assert_eq!(tamper_b3.len(), baseline.len());
    let err_b3 = run_with_text("tamper_same_len_cmp_bswap16_sete", &tamper_b3)
        .expect_err("regalloc_linked MUST reject `cmp; bswap16Reg (rol ax,8); sete` in Lean");
    assert_eq!(err_b3.code, "E_PCC_REGALLOC_BYTES_MISMATCH", "unexpected error: {err_b3:?}");
    assert!(err_b3.lean_ms.is_some(), "must reach Lean 4.35 validator: {err_b3:?}");
    assert!(
        err_b3.lean_output.as_deref().unwrap_or("").contains("validateRALinked"),
        "expected validateRALinked rejection in Lean output: {err_b3:?}"
    );

    // Control B4 (inserted +3 B): literal `cmp rax, rcx; add rax, rcx; sete al` also fails closed.
    let mut cmp_rax_rcx = Vec::new();
    cmp_rr(&mut cmp_rax_rcx, Reg::Rax, Reg::Rcx);
    let tamper_b4 = insert_after(&baseline, &cmp_rax_rcx, &ADD_RAX_RCX);
    let err_b4 = run_with_text("tamper_inserted_cmp_add_sete", &tamper_b4)
        .expect_err("regalloc_linked MUST reject inserted `cmp; add; sete`");
    assert_eq!(err_b4.code, "E_PCC_REGALLOC_TRAILING_BYTES", "unexpected error: {err_b4:?}");
}

// ============================================================================
// Route 3: `store_world_linked` (`X86_64StoreWorldSem`)
// ============================================================================

#[test]
fn store_world_linked_stale_flag_controls() {
    let dir = make_temp_dir("store-world-linked");
    let ssa_path = dir.join("probe.nssa");
    fs::write(&ssa_path, PROBE_SSA_SRC).expect("write probe.nssa");

    let parsed = parse_store_world_ssa(PROBE_SSA_SRC, &CalleeRegistry::with_builtin_proved_kernels())
        .expect("parse StoreWorld probe");
    let frame_bytes: usize = 48; // 8 * 6 slots, 16-byte aligned
    let olean_cache = dir.join("oleans");
    let (_shared_oleans, trust) = prepare_pinned_olean_cache(
        &olean_cache,
        STORE_WORLD_LEAN_MODULES,
        Some((
            STORE_WORLD_BASE_OLEANS_MANIFEST_FILENAME,
            STORE_WORLD_BASE_OLEANS_MANIFEST_SCHEMA,
            STORE_WORLD_BASE_OLEANS_MANIFEST_DOMAIN,
            PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
        )),
    );

    let run_with_text = |label: &str, text: &[u8]| {
        let elf_path = dir.join(format!("{label}.so"));
        fs::write(&elf_path, build_test_dynamic_symbol_elf(PROBE_FN_NAME, text))
            .expect("write test .so");
        let witness = StoreWorldWitness {
            schema: STORE_WORLD_WITNESS_SCHEMA.to_string(),
            program: format!("ssa:{PROBE_FN_NAME}"),
            fn_name: PROBE_FN_NAME.to_string(),
            caller_len: text.len(),
            linked_text_len: text.len(),
            frame_bytes,
            static_stack_bound_bytes: 8 + frame_bytes,
            callees: Vec::new(),
            ssa_blake3: Some(parsed.ssa_blake3().to_string()),
        };
        let witness_path = dir.join(format!("{label}.witness.json"));
        fs::write(
            &witness_path,
            serde_json::to_string_pretty(&witness).expect("serialize sw witness"),
        )
        .expect("write sw witness");
        run_verify_store_world_pcc(&VerifyStoreWorldPccArgs {
            spec: StoreWorldVerifySpec::SsaFile(ssa_path.clone()),
            elf_path,
            witness_path,
            elf_symbol: None,
            vaddr: None,
            proof_dir: proof_dir(),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            olean_dir: Some(olean_cache.clone()),
            certified_base_cache: None,
            callee_store: None,
            expected_callee_store_blake3: None,
            require_pinned_store: false,
            allow_unpinned_callee_store: false,
            register_store: None,
            expected_dest_store_blake3: None,
            write_builtin_manifest: None,
            expected_builtin_sw_manifest_blake3: None,
            independent_kernel: false,
            timeout_ms: 120_000,
            trust: trust.clone(),
        })
    };

    // Positive non-vacuity baseline
    let baseline = build_stack_frame_baseline(frame_bytes as u32);
    let ok = run_with_text("baseline", &baseline)
        .expect("untampered store_world_linked baseline MUST verify");
    assert!(ok.verified);

    // Control C1 (inserted, witness length updated to reach Lean `validateStoreWorldLinked`):
    // `cmp rax, rcx (48 39 c8); add rax, rcx (48 01 c8); sete al (0f 94 c0)`
    let tamper_c1 = insert_after(&baseline, &[0x48, 0x39, 0xc8], &ADD_RAX_RCX);
    let err_c1 = run_with_text("tamper_cmp_add_sete", &tamper_c1)
        .expect_err("store_world_linked MUST reject `cmp; add; sete` in Lean");
    assert_eq!(err_c1.code, "E_PCC_SW_BYTES_MISMATCH", "unexpected error: {err_c1:?}");
    assert!(err_c1.lean_ms.is_some(), "must reach Lean 4.35 validator: {err_c1:?}");
    assert!(
        err_c1.lean_output.as_deref().unwrap_or("").contains("validateStoreWorldLinked"),
        "expected validateStoreWorldLinked rejection in Lean output: {err_c1:?}"
    );

    // Control C2 (inserted, witness length updated to reach Lean `validateStoreWorldLinked`):
    // `test rax, rax (48 85 c0); add rax, rcx (48 01 c8); je rel32 (0f 84 ...)`
    let tamper_c2 = insert_after(&baseline, &[0x48, 0x85, 0xc0], &ADD_RAX_RCX);
    let err_c2 = run_with_text("tamper_test_add_je", &tamper_c2)
        .expect_err("store_world_linked MUST reject `test; add; je` in Lean");
    assert_eq!(err_c2.code, "E_PCC_SW_BYTES_MISMATCH", "unexpected error: {err_c2:?}");
    assert!(err_c2.lean_ms.is_some(), "must reach Lean 4.35 validator: {err_c2:?}");
    assert!(
        err_c2.lean_output.as_deref().unwrap_or("").contains("validateStoreWorldLinked"),
        "expected validateStoreWorldLinked rejection in Lean output: {err_c2:?}"
    );

    // Control C3 (same-length): replace `test rax, rax` before `je` with `add rax, rcx`.
    let tamper_c3 = replace_exact_len(&baseline, &[0x48, 0x85, 0xc0], &ADD_RAX_RCX);
    let err_c3 = run_with_text("tamper_same_len_add_je", &tamper_c3)
        .expect_err("store_world_linked MUST reject same-length `add; je` in Lean");
    assert_eq!(err_c3.code, "E_PCC_SW_BYTES_MISMATCH", "unexpected error: {err_c3:?}");
    assert!(err_c3.lean_ms.is_some(), "must reach Lean 4.35 validator: {err_c3:?}");
    assert!(
        err_c3.lean_output.as_deref().unwrap_or("").contains("validateStoreWorldLinked"),
        "expected validateStoreWorldLinked rejection in Lean output: {err_c3:?}"
    );
}

// ============================================================================
// Route 4: `call_link` (`X86_64CallLinkSem`)
// ============================================================================

#[test]
fn call_link_stale_flag_controls() {
    let dir = make_temp_dir("call-link");
    let ssa_path = dir.join("probe.nssa");
    fs::write(&ssa_path, PROBE_SSA_SRC).expect("write probe.nssa");

    let parsed = parse_nssa_call_fn(PROBE_SSA_SRC, &CalleeRegistry::with_builtin_proved_kernels())
        .expect("parse ScalarCall probe");
    assert_eq!(parsed.fn_name, PROBE_FN_NAME);

    let frame_bytes: usize = 48; // 8 * 6 slots, 16-byte aligned
    let olean_cache = dir.join("oleans");
    let (_shared_oleans, trust) = prepare_pinned_olean_cache(
        &olean_cache,
        CALL_LINK_LEAN_MODULES,
        Some((
            BASE_OLEANS_MANIFEST_FILENAME,
            BASE_OLEANS_MANIFEST_SCHEMA,
            BASE_OLEANS_MANIFEST_DOMAIN,
            PINNED_CALL_LINK_SEMANTICS_BLAKE3,
        )),
    );

    let run_with_text = |label: &str, text: &[u8]| {
        let elf_path = dir.join(format!("{label}.so"));
        fs::write(&elf_path, build_test_dynamic_symbol_elf(PROBE_FN_NAME, text))
            .expect("write test .so");
        let witness = LinkedCallWitness {
            schema: LINKED_CALL_WITNESS_SCHEMA.to_string(),
            fn_name: PROBE_FN_NAME.to_string(),
            caller_len: text.len(),
            linked_text_len: text.len(),
            frame_bytes,
            static_stack_bound_bytes: 8 + frame_bytes,
            callees: Vec::new(),
        };
        let witness_path = dir.join(format!("{label}.witness.json"));
        fs::write(
            &witness_path,
            serde_json::to_string_pretty(&witness).expect("serialize linked witness"),
        )
        .expect("write linked witness");
        run_verify_linked_pcc(&VerifyLinkedPccArgs {
            ssa_path: ssa_path.clone(),
            elf_path,
            witness_path,
            elf_symbol: None,
            proof_dir: proof_dir(),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            olean_dir: Some(olean_cache.clone()),
            callee_store: None,
            expected_callee_store_blake3: None,
            require_pinned_store: false,
            allow_unpinned_callee_store: false,
            register_store: None,
            expected_dest_store_blake3: None,
            independent_kernel: false,
            timeout_ms: 120_000,
            trust: trust.clone(),
        })
    };

    // Positive non-vacuity baseline
    let baseline = build_stack_frame_baseline(frame_bytes as u32);
    let ok = run_with_text("baseline", &baseline)
        .expect("untampered call_link baseline MUST verify");
    assert!(ok.verified);

    // Control D1 (inserted, witness length updated to reach Lean `validateLinkedBinary`):
    // `cmp rax, rcx (48 39 c8); add rax, rcx (48 01 c8); sete al (0f 94 c0)`
    let tamper_d1 = insert_after(&baseline, &[0x48, 0x39, 0xc8], &ADD_RAX_RCX);
    let err_d1 = run_with_text("tamper_cmp_add_sete", &tamper_d1)
        .expect_err("call_link MUST reject `cmp; add; sete` in Lean");
    assert_eq!(err_d1.code, "E_PCC_LINKED_VERIFICATION_FAILED", "unexpected error: {err_d1:?}");
    assert!(err_d1.lean_ms.is_some(), "must reach Lean 4.35 validator: {err_d1:?}");
    assert!(
        err_d1.lean_output.as_deref().unwrap_or("").contains("validateLinkedBinary"),
        "expected validateLinkedBinary rejection in Lean output: {err_d1:?}"
    );

    // Control D2 (inserted, witness length updated to reach Lean `validateLinkedBinary`):
    // `test rax, rax (48 85 c0); add rax, rcx (48 01 c8); je rel32 (0f 84 ...)`
    let tamper_d2 = insert_after(&baseline, &[0x48, 0x85, 0xc0], &ADD_RAX_RCX);
    let err_d2 = run_with_text("tamper_test_add_je", &tamper_d2)
        .expect_err("call_link MUST reject `test; add; je` in Lean");
    assert_eq!(err_d2.code, "E_PCC_LINKED_VERIFICATION_FAILED", "unexpected error: {err_d2:?}");
    assert!(err_d2.lean_ms.is_some(), "must reach Lean 4.35 validator: {err_d2:?}");
    assert!(
        err_d2.lean_output.as_deref().unwrap_or("").contains("validateLinkedBinary"),
        "expected validateLinkedBinary rejection in Lean output: {err_d2:?}"
    );

    // Control D3 (same-length): replace `test rax, rax` before `je` with `add rax, rcx`.
    let tamper_d3 = replace_exact_len(&baseline, &[0x48, 0x85, 0xc0], &ADD_RAX_RCX);
    let err_d3 = run_with_text("tamper_same_len_add_je", &tamper_d3)
        .expect_err("call_link MUST reject same-length `add; je` in Lean");
    assert_eq!(err_d3.code, "E_PCC_LINKED_VERIFICATION_FAILED", "unexpected error: {err_d3:?}");
    assert!(err_d3.lean_ms.is_some(), "must reach Lean 4.35 validator: {err_d3:?}");
    assert!(
        err_d3.lean_output.as_deref().unwrap_or("").contains("validateLinkedBinary"),
        "expected validateLinkedBinary rejection in Lean output: {err_d3:?}"
    );
}
