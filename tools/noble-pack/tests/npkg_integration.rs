#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_pack::elf::find_elf64_symtab_symbol;
use noble_pack::format::{
    pack_fat_npkg, pack_npkg, parse_and_verify_npkg_integrity,
    validate_compact_witness_json_for_pack, validate_recipe_provenance_json_for_pack,
    FatPackInputs, FatSliceInput, NpkgError, NpkgMetadata, NpkgMetadataSymbol, PackInputs,
    NOBLE_RECIPE_DIGEST_DOMAIN_V1, NOBLE_RECIPE_SCHEMA_V1, NPKG_COMPACT_WITNESS_DIGEST_DOMAIN_V1,
    NPKG_COMPACT_WITNESS_SCHEMA_V1, NPKG_HEADER_HASH_COVERED, NPKG_MAX_COMPACT_WITNESS_BYTES,
    NPKG_PAGE_SIZE, NPKG_RECIPE_PROVENANCE_DIGEST_DOMAIN_V1, NPKG_RECIPE_PROVENANCE_SCHEMA_V1,
};
use noble_pack::isa::{
    HostIsaCaps, IsaProfile, TargetArch, ELF_MACHINE_AARCH64, ELF_MACHINE_X86_64, WASM_BINARY_MAGIC,
};
use noble_pack::sql::{generate_sqlite_projection, maybe_query_with_sqlite3};
use noble_pack::verify::{verify_npkg_bytes, VerifyOptions};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn unique_temp_dir(label: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let dir = env::temp_dir().join(format!("noble-pack-test-{label}-{pid}-{seq}"));
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

/// Constructs a minimal valid W^X-clean ELF64 ET_DYN binary with 1 PF_X PT_LOAD segment.
fn build_synthetic_elf64_so(code: &[u8]) -> Vec<u8> {
    let text_off: usize = 4096;
    let mut elf = vec![0u8; text_off + code.len()];
    // ELF64 header
    elf[0..4].copy_from_slice(&[0x7F, b'E', b'L', b'F']);
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff = 64
    elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum = 2

    // PHDR 0: PT_LOAD R (header page)
    let p0 = 64usize;
    elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes()); // PF_R
    elf[p0 + 32..p0 + 40].copy_from_slice(&176u64.to_le_bytes()); // p_filesz
    elf[p0 + 40..p0 + 48].copy_from_slice(&176u64.to_le_bytes()); // p_memsz
    elf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes()); // p_align

    // PHDR 1: PT_LOAD R|X (.text at 0x1000)
    let p1 = 120usize;
    let code_len = u64::try_from(code.len()).expect("code len");
    elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    elf[p1 + 8..p1 + 16].copy_from_slice(&4096u64.to_le_bytes()); // p_offset
    elf[p1 + 16..p1 + 24].copy_from_slice(&4096u64.to_le_bytes()); // p_vaddr
    elf[p1 + 24..p1 + 32].copy_from_slice(&4096u64.to_le_bytes()); // p_paddr
    elf[p1 + 32..p1 + 40].copy_from_slice(&code_len.to_le_bytes()); // p_filesz
    elf[p1 + 40..p1 + 48].copy_from_slice(&code_len.to_le_bytes()); // p_memsz
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes()); // p_align

    elf[text_off..text_off + code.len()].copy_from_slice(code);
    elf
}

fn sample_metadata() -> NpkgMetadata {
    NpkgMetadata {
        schema: "npkg-metadata/v1".to_string(),
        package_name: "synthetic_demo.so".to_string(),
        git_commit: Some("deadbeef".to_string()),
        verification_tier: "T1_NATIVE_BYTES".to_string(),
        evidence_scope: Some("authenticated_bytes".to_string()),
        semantic_admission: Some(false),
        isa_required: "x86_64+avx2".to_string(),
        spec_id: "aa".repeat(32),
        contract_id: "bb".repeat(32),
        abi_id: "cc".repeat(32),
        text_vaddr: Some(4096),
        max_stack_bound_bytes: Some(64),
        symbols: vec![
            NpkgMetadataSymbol {
                name: "demo_fn_a".to_string(),
                vaddr: Some(4096),
                exec_offset: None,
                size_bytes: 16,
                stack_bound_bytes: 16,
                isa_required: "x86_64".to_string(),
                artifact_blake3: None,
                nssa_source: Some("kernels/demo_a.nssa".to_string()),
                lean_proof: Some("verification/DemoProof.lean".to_string()),
                lean_def: Some("demoAChunks".to_string()),
                verification_tier: None,
                evidence_scope: None,
                semantic_admission: Some(false),
            },
            NpkgMetadataSymbol {
                name: "demo_fn_b".to_string(),
                vaddr: Some(4112),
                exec_offset: None,
                size_bytes: 32,
                stack_bound_bytes: 64,
                isa_required: "x86_64+avx2".to_string(),
                artifact_blake3: None,
                nssa_source: Some("kernels/demo_b.nssa".to_string()),
                lean_proof: Some("verification/DemoProof.lean".to_string()),
                lean_def: Some("demoBChunks".to_string()),
                verification_tier: None,
                evidence_scope: None,
                semantic_admission: Some(false),
            },
        ],
        isa_slices: Vec::new(),
        recipe_provenance: None,
    }
}

fn recompute_header_hash(buf: &mut [u8]) {
    let h = blake3::hash(&buf[0..NPKG_HEADER_HASH_COVERED]);
    buf[480..512].copy_from_slice(h.as_bytes());
}

#[test]
fn test_npkg_roundtrip_alignment_and_tamper_controls() {
    let code = vec![0xC3u8; 48];
    let elf = build_synthetic_elf64_so(&code);
    let witness = br#"{"kind":"option_b_stub","ok":true}"#;
    let approval = br#"{"schema":"noble-lms-envelope/v1","q":0}"#;

    let (pkg, verified) = pack_npkg(PackInputs {
        elf_bytes: &elf,
        metadata: sample_metadata(),
        witness_bytes: Some(witness),
        approval_bytes: Some(approval),
    })
    .expect("pack_npkg succeeds");

    let h = verified.header();
    assert_eq!(h.exec_text_off % NPKG_PAGE_SIZE, 0);
    assert_eq!(h.payload_off % NPKG_PAGE_SIZE, 0);
    assert_eq!(h.exec_text_len, 48);
    assert_eq!(h.payload_len, u64::try_from(elf.len()).expect("len"));
    assert_eq!(verified.symbols().len(), 2);
    assert_eq!(verified.symbols()[0].offset, 0);
    assert_eq!(verified.symbols()[1].offset, 16);

    // 1. Bad magic
    let mut bad_magic = pkg.clone();
    bad_magic[0] ^= 0x01;
    assert_eq!(
        parse_and_verify_npkg_integrity(&bad_magic),
        Err(NpkgError::BadMagic)
    );

    // 2. 1-bit header tamper
    let mut bad_hdr = pkg.clone();
    bad_hdr[20] ^= 0x01;
    assert_eq!(
        parse_and_verify_npkg_integrity(&bad_hdr),
        Err(NpkgError::HeaderHashMismatch)
    );

    // 3. 1-bit symtab tamper
    let mut bad_sym = pkg.clone();
    bad_sym[usize::try_from(h.symtab_off).expect("off")] ^= 0x01;
    assert_eq!(
        parse_and_verify_npkg_integrity(&bad_sym),
        Err(NpkgError::SectionHashMismatch("symtab"))
    );

    // 4. 1-bit metadata tamper
    let mut bad_meta = pkg.clone();
    bad_meta[usize::try_from(h.metadata_off).expect("off")] ^= 0x01;
    assert_eq!(
        parse_and_verify_npkg_integrity(&bad_meta),
        Err(NpkgError::SectionHashMismatch("metadata"))
    );

    // 5. 1-bit exec_text tamper
    let mut bad_exec = pkg.clone();
    bad_exec[usize::try_from(h.exec_text_off).expect("off")] ^= 0x01;
    assert_eq!(
        parse_and_verify_npkg_integrity(&bad_exec),
        Err(NpkgError::SectionHashMismatch("exec_text"))
    );

    // 6. 1-bit payload tamper
    let mut bad_pay = pkg.clone();
    bad_pay[usize::try_from(h.payload_off).expect("off")] ^= 0x01;
    assert_eq!(
        parse_and_verify_npkg_integrity(&bad_pay),
        Err(NpkgError::SectionHashMismatch("payload"))
    );

    // 7. 1-bit witness tamper
    let mut bad_wit = pkg.clone();
    bad_wit[usize::try_from(h.witness_off).expect("off")] ^= 0x01;
    assert_eq!(
        parse_and_verify_npkg_integrity(&bad_wit),
        Err(NpkgError::SectionHashMismatch("witness"))
    );

    // 8. 1-bit approval tamper
    let mut bad_app = pkg.clone();
    bad_app[usize::try_from(h.approval_off).expect("off")] ^= 0x01;
    assert_eq!(
        parse_and_verify_npkg_integrity(&bad_app),
        Err(NpkgError::SectionHashMismatch("approval"))
    );

    // 9. 1-bit alignment padding tamper
    let pad_off = usize::try_from(h.metadata_off + h.metadata_len).expect("pad_off");
    assert!(pad_off < usize::try_from(h.exec_text_off).expect("exec_off"));
    let mut bad_pad = pkg.clone();
    bad_pad[pad_off] ^= 0x01;
    assert_eq!(
        parse_and_verify_npkg_integrity(&bad_pad),
        Err(NpkgError::NonZeroPaddingByte {
            offset: pad_off,
            value: 0x01
        })
    );

    // 10. Truncated & trailing bytes
    let truncated = &pkg[..pkg.len() - 1];
    assert!(matches!(
        parse_and_verify_npkg_integrity(truncated),
        Err(NpkgError::LengthMismatch { .. })
    ));
    let mut trailing = pkg.clone();
    trailing.push(0x00);
    assert!(matches!(
        parse_and_verify_npkg_integrity(&trailing),
        Err(NpkgError::LengthMismatch { .. })
    ));

    // 11. Unaligned exec_text_off (even with recomputed header hash!)
    let mut unaligned = pkg.clone();
    let bad_exec_off = h.exec_text_off + 16;
    unaligned[192..200].copy_from_slice(&bad_exec_off.to_le_bytes());
    recompute_header_hash(&mut unaligned);
    assert_eq!(
        parse_and_verify_npkg_integrity(&unaligned),
        Err(NpkgError::UnalignedSection {
            name: "exec_text",
            offset: bad_exec_off
        })
    );

    // 12. Overlapping regions (set payload_off == exec_text_off, recompute header hash)
    let mut overlap = pkg.clone();
    overlap[176..184].copy_from_slice(&h.exec_text_off.to_le_bytes());
    recompute_header_hash(&mut overlap);
    assert!(matches!(
        parse_and_verify_npkg_integrity(&overlap),
        Err(NpkgError::OverlappingRegions { .. })
    ));

    // 13. Unknown flag bit
    let mut bad_flags = pkg.clone();
    let bad_fl = h.flags | (1u32 << 31);
    bad_flags[12..16].copy_from_slice(&bad_fl.to_le_bytes());
    recompute_header_hash(&mut bad_flags);
    assert_eq!(
        parse_and_verify_npkg_integrity(&bad_flags),
        Err(NpkgError::UnknownFlags(bad_fl))
    );
}

#[test]
fn test_sql_projection_and_honest_verify() {
    let elf = build_synthetic_elf64_so(&[0x90u8; 64]);
    let (pkg, verified) = pack_npkg(PackInputs {
        elf_bytes: &elf,
        metadata: sample_metadata(),
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect("pack");

    let sql = generate_sqlite_projection(&verified).expect("sql projection");
    assert!(sql.contains("CREATE TABLE IF NOT EXISTS packages"));
    assert!(sql.contains("CREATE TABLE IF NOT EXISTS sections"));
    assert!(sql.contains("CREATE TABLE IF NOT EXISTS symbols"));
    assert!(sql.contains("'demo_fn_a'"));
    assert!(sql.contains("'demo_fn_b'"));

    let run = maybe_query_with_sqlite3(
        &sql,
        "SELECT symbol, size_bytes, stack_bound, isa FROM symbols ORDER BY exec_offset;",
        None,
    )
    .expect("sqlite3 query helper");
    if run.sqlite3_executed {
        let out = run.output.expect("sqlite3 stdout");
        assert!(out.contains("demo_fn_a"));
        assert!(out.contains("demo_fn_b"));
    }

    let report = verify_npkg_bytes(
        &pkg,
        &VerifyOptions {
            witness_bin: None,
            manifest_path: None,
            lms_pubkey_hex: None,
            symbol_receipts_path: None,
            require_replayed: false,
            auth_only: false,
        },
    )
    .expect("verify container-only");
    assert_eq!(report.status, "container_integrity_verified_only");
    assert!(report.container_integrity_verified);
    assert!(!report.authentication.witness_checked);
    assert!(!report.authentication.authenticated);
    assert!(!report.replay.live_replayed);
    assert!(!report.replay.independent_kernel_verified);
    assert!(!report.certified_claim.admitted);
    assert!(!report.certified_claim.verified);
    assert!(report.span_coverage.complete);
    assert_eq!(report.unverified_text_bytes, 0);
}

fn compiler_supports_dlfcn(cc: &Path, probe_dir: &Path) -> bool {
    let probe_c = probe_dir.join("probe_dlfcn.c");
    let probe_out = probe_dir.join("probe_dlfcn.bin");
    if fs::write(
        &probe_c,
        "#include <dlfcn.h>\nint main(void) { return 0; }\n",
    )
    .is_err()
    {
        return false;
    }
    let ok = Command::new(cc)
        .arg("-O2")
        .arg(&probe_c)
        .arg("-ldl")
        .arg("-o")
        .arg(&probe_out)
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    let _ = fs::remove_file(&probe_c);
    let _ = fs::remove_file(&probe_out);
    ok
}

fn find_working_c_compiler(probe_dir: &Path) -> Option<PathBuf> {
    if let Ok(cc) = env::var("NOBLE_PACK_CC") {
        let p = PathBuf::from(cc);
        if p.is_file() && compiler_supports_dlfcn(&p, probe_dir) {
            return Some(p);
        }
    }
    let path_var = env::var_os("PATH")?;
    for name in ["clang", "cc", "gcc"] {
        for dir in env::split_paths(&path_var) {
            let cand = dir.join(name);
            if cand.is_file() && compiler_supports_dlfcn(&cand, probe_dir) {
                return Some(cand);
            }
        }
    }
    None
}

fn run_noble_crypto_so_build(repo_root: &Path, out_dir: &Path) -> std::process::Output {
    let mut candidates: Vec<PathBuf> = Vec::new();
    if let Some(v) = std::env::var_os("NOBLE_TOOLS_BIN") {
        candidates.push(PathBuf::from(v));
    }
    if let Some(ctd) = std::env::var_os("CARGO_TARGET_DIR") {
        let base = PathBuf::from(ctd);
        candidates.push(base.join("release/noble-tools"));
        candidates.push(base.join("debug/noble-tools"));
    }
    candidates.push(repo_root.join("target/release/noble-tools"));
    candidates.push(repo_root.join("target/debug/noble-tools"));
    if let Some(home) = std::env::var_os("HOME") {
        let base = PathBuf::from(home).join(".cargo-target");
        candidates.push(base.join("release/noble-tools"));
        candidates.push(base.join("debug/noble-tools"));
    }
    if let Some(bin) = candidates.into_iter().find(|p| p.is_file()) {
        return Command::new(&bin)
            .current_dir(repo_root)
            .env("NOBLE_PACK_BIN", env!("CARGO_BIN_EXE_noble-pack"))
            .args(["crypto-so", "build", "--no-npkg", "--out-dir"])
            .arg(out_dir)
            .output()
            .expect("run noble-tools crypto-so build");
    }
    Command::new("cargo")
        .current_dir(repo_root)
        .env("NOBLE_PACK_BIN", env!("CARGO_BIN_EXE_noble-pack"))
        .args([
            "run",
            "--offline",
            "--locked",
            "--manifest-path",
            &repo_root.join("Cargo.toml").to_string_lossy(),
            "-p",
            "noble-tools",
            "--bin",
            "noble-tools",
            "--",
            "crypto-so",
            "build",
            "--no-npkg",
            "--out-dir",
        ])
        .arg(out_dir)
        .output()
        .expect("run cargo noble-tools crypto-so build")
}

#[test]
fn test_live_noble_exec_bench_parity_and_tamper_controls() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .expect("repo root")
        .to_path_buf();

    let tmp = unique_temp_dir("live-bench");
    let Some(cc_bin) = find_working_c_compiler(&tmp) else {
        panic!("working C compiler with dlfcn.h not found in PATH for live noble_exec_bench test");
    };

    // 1. Build live 14-kernel libnoble_crypto.so + noble-crypto-manifest.json via Rust noble-tools
    let so_build = run_noble_crypto_so_build(&repo_root, &tmp);
    assert!(
        so_build.status.success(),
        "noble-tools crypto-so build failed: {}",
        String::from_utf8_lossy(&so_build.stderr)
    );

    let so_path = tmp.join("libnoble_crypto.so");
    let manifest_path = tmp.join("noble-crypto-manifest.json");
    let so_bytes = fs::read(&so_path).expect("read libnoble_crypto.so");
    let meta: NpkgMetadata =
        serde_json::from_slice(&fs::read(&manifest_path).expect("read manifest"))
            .expect("parse manifest");
    let (crypto_npkg_bytes, crypto_verified) = pack_npkg(PackInputs {
        elf_bytes: &so_bytes,
        metadata: meta,
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect("pack libnoble_crypto.npkg");
    assert_eq!(crypto_verified.symbols().len(), 14);
    assert_eq!(crypto_verified.header().exec_text_len, 12967);
    assert_eq!(crypto_verified.header().exec_text_off % NPKG_PAGE_SIZE, 0);
    assert_eq!(crypto_verified.header().payload_off % NPKG_PAGE_SIZE, 0);
    let crypto_npkg_path = tmp.join("libnoble_crypto.npkg");
    fs::write(&crypto_npkg_path, &crypto_npkg_bytes).expect("write libnoble_crypto.npkg");

    // 2. Build freestanding static tiny_compute.elf + pack tiny_compute.npkg
    let tiny_src = manifest_dir.join("tiny_compute.c");
    let tiny_elf_path = tmp.join("tiny_compute.elf");
    let mut tiny_cmd = Command::new(&cc_bin);
    tiny_cmd
        .env("NIX_HARDENING_ENABLE", "")
        .args([
            "-Os",
            "-fPIC",
            "-nostdlib",
            "-static",
            // Even an aligned(1) function can get a 16-byte section alignment
            // from its inner loop under -O2 (GCC 16 emits multi-byte `nopl`).
            // -Os + align=1 keeps zero multi-byte padding between symbols.
            "-falign-functions=1",
            "-falign-loops=1",
            "-falign-jumps=1",
            "-falign-labels=1",
            "-fno-stack-protector",
            "-Wl,--build-id=none",
            "-Wl,-z,noexecstack",
            "-Wall",
            "-Wextra",
            "-Werror",
        ])
        .arg(&tiny_src)
        .arg("-o")
        .arg(&tiny_elf_path);
    let tiny_build = tiny_cmd.output().expect("compile tiny_compute.c");
    assert!(
        tiny_build.status.success(),
        "tiny_compute.c compile failed: {}",
        String::from_utf8_lossy(&tiny_build.stderr)
    );

    let tiny_bytes = fs::read(&tiny_elf_path).expect("read tiny_compute.elf");
    // Both entry points contribute executable instructions, in linker-dependent order.
    let symbol = |name: &str| {
        let (sym_va, sym_sz) = find_elf64_symtab_symbol(&tiny_bytes, name).expect("ELF function");
        NpkgMetadataSymbol {
            name: name.to_string(),
            vaddr: Some(sym_va),
            exec_offset: None,
            size_bytes: u32::try_from(sym_sz).expect("sym_sz u32"),
            stack_bound_bytes: 16,
            isa_required: "x86_64".to_string(),
            artifact_blake3: None,
            nssa_source: None,
            lean_proof: None,
            lean_def: None,
            verification_tier: None,
            evidence_scope: None,
            semantic_admission: None,
        }
    };
    let mut symbols = vec![symbol("noble_tiny_compute"), symbol("_start")];
    symbols.sort_by_key(|s| s.vaddr);
    let tiny_meta = NpkgMetadata {
        schema: "npkg-metadata/v1".to_string(),
        package_name: "tiny_compute.elf".to_string(),
        git_commit: None,
        verification_tier: "AUTHENTICATED_BYTES".to_string(),
        evidence_scope: None,
        semantic_admission: None,
        isa_required: "x86_64".to_string(),
        spec_id: "11".repeat(32),
        contract_id: "22".repeat(32),
        abi_id: "33".repeat(32),
        text_vaddr: None,
        max_stack_bound_bytes: Some(16),
        symbols,
        isa_slices: Vec::new(),
        recipe_provenance: None,
    };
    let (tiny_npkg_bytes, _) = pack_npkg(PackInputs {
        elf_bytes: &tiny_bytes,
        metadata: tiny_meta,
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect("pack tiny_compute.npkg");
    let tiny_npkg_path = tmp.join("tiny_compute.npkg");
    fs::write(&tiny_npkg_path, &tiny_npkg_bytes).expect("write tiny_compute.npkg");

    // 3. Compile noble_exec_bench.c with strict -O2 -Wall -Wextra -Werror
    let bench_src = manifest_dir.join("noble_exec_bench.c");
    let bench_bin = tmp.join("noble_exec_bench");
    let bench_build = Command::new(&cc_bin)
        .args(["-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(&bench_src)
        .arg("-ldl")
        .arg("-o")
        .arg(&bench_bin)
        .output()
        .expect("compile noble_exec_bench.c");
    assert!(
        bench_build.status.success(),
        "noble_exec_bench.c compile failed: {}",
        String::from_utf8_lossy(&bench_build.stderr)
    );

    // 4. Run live parity + benchmark + fail-closed tamper controls
    let bench_run = Command::new(&bench_bin)
        .arg("--crypto-so")
        .arg(&so_path)
        .arg("--crypto-npkg")
        .arg(&crypto_npkg_path)
        .arg("--tiny-elf")
        .arg(&tiny_elf_path)
        .arg("--tiny-npkg")
        .arg(&tiny_npkg_path)
        .arg("--tmp-dir")
        .arg(&tmp)
        .arg("--samples")
        .arg("15")
        .arg("--hot-iters")
        .arg("5000")
        .arg("--cpu")
        .arg("2")
        .output()
        .expect("run noble_exec_bench");
    assert!(
        bench_run.status.success(),
        "noble_exec_bench failed: stdout={} stderr={}",
        String::from_utf8_lossy(&bench_run.stdout),
        String::from_utf8_lossy(&bench_run.stderr)
    );

    let report: serde_json::Value =
        serde_json::from_slice(&bench_run.stdout).expect("parse bench JSON");
    assert_eq!(
        report["equivalence_verified"]["chacha20_rfc8439_bit_exact"],
        true
    );
    assert_eq!(
        report["equivalence_verified"]["keccak_sha3_512_fips202_bit_exact"],
        true
    );
    assert_eq!(
        report["equivalence_verified"]["tiny_compute_3way_exact"],
        true
    );
    assert_eq!(report["tamper_controls"]["all_rejected_fail_closed"], true);
    assert_eq!(report["tamper_controls"]["tamper_mmap_prot_exec_calls"], 0);
    assert_eq!(report["tamper_controls"]["tamper_execveat_calls"], 0);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_noble_npkg_h_c99_smoke_and_cli_input_output_flags() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .expect("repo root")
        .to_path_buf();
    let tmp = unique_temp_dir("npkg-h-c99");
    let Some(cc_bin) = find_working_c_compiler(&tmp) else {
        panic!("working C compiler not found in PATH");
    };

    // Build libnoble_crypto.so + manifest via Rust noble-tools
    let so_build = run_noble_crypto_so_build(&repo_root, &tmp);
    assert!(
        so_build.status.success(),
        "noble-tools crypto-so build failed: {}",
        String::from_utf8_lossy(&so_build.stderr)
    );

    // Pack via CLI using --input / --output / --witness / --approval
    let witness_path = tmp.join("witness.json");
    let approval_path = tmp.join("approval.json");
    fs::write(
        &witness_path,
        br#"{"schema":"noble-symbol-receipt-bundle/v1","demo":true}"#,
    )
    .expect("write witness");
    fs::write(
        &approval_path,
        br#"{"schema":"noble-lms-boundary-package-envelope/v1","demo":true}"#,
    )
    .expect("write approval");
    let packed_path = tmp.join("libnoble_crypto_full.npkg");
    let unpkg_path = tmp.join("libnoble_crypto_full.unpkg");

    // Unproved CLI `noble-pack pack` -> `.npkg` without `--nld1-dir` MUST fail closed!
    let pack_denied = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["pack", "--input"])
        .arg(tmp.join("libnoble_crypto.so"))
        .arg("--metadata")
        .arg(tmp.join("noble-crypto-manifest.json"))
        .arg("--witness")
        .arg(&witness_path)
        .arg("--approval")
        .arg(&approval_path)
        .arg("--output")
        .arg(&packed_path)
        .output()
        .expect("run unproved noble-pack pack");
    assert!(
        !pack_denied.status.success(),
        "unproved noble-pack pack -> .npkg must fail closed"
    );
    assert!(
        String::from_utf8_lossy(&pack_denied.stderr).contains("E_NPKG_PROOF_REQUIRED"),
        "expected E_NPKG_PROOF_REQUIRED, got: {}",
        String::from_utf8_lossy(&pack_denied.stderr)
    );

    // Pack unverified container via CLI `pack-unpkg` using --input / --output / --witness / --approval
    let pack_out = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["pack-unpkg", "--input"])
        .arg(tmp.join("libnoble_crypto.so"))
        .arg("--metadata")
        .arg(tmp.join("noble-crypto-manifest.json"))
        .arg("--witness")
        .arg(&witness_path)
        .arg("--approval")
        .arg(&approval_path)
        .arg("--output")
        .arg(&unpkg_path)
        .output()
        .expect("run noble-pack pack-unpkg");
    assert!(
        pack_out.status.success(),
        "noble-pack pack-unpkg failed: {}",
        String::from_utf8_lossy(&pack_out.stderr)
    );
    let pack_json: serde_json::Value =
        serde_json::from_slice(&pack_out.stdout).expect("parse pack-unpkg output JSON");
    assert_eq!(pack_json["kind"], "unpkg_unverified");
    assert_eq!(pack_json["admitted"], false);
    assert_eq!(pack_json["proof_present"], false);
    assert_eq!(pack_json["symbol_count"], 14);
    assert!(pack_json["witness_len"].as_u64().unwrap_or(0) > 0);
    assert!(pack_json["approval_len"].as_u64().unwrap_or(0) > 0);
    assert_eq!(
        pack_json["unpkg_blake3"].as_str(),
        Some(
            blake3::hash(&fs::read(&unpkg_path).expect("read packed unpkg"))
                .to_hex()
                .as_str()
        )
    );

    // Pack library v1 fixture for C99 `noble_npkg.h` header ABI smoke test.
    let so_bytes = fs::read(tmp.join("libnoble_crypto.so")).expect("read so");
    let meta: NpkgMetadata = serde_json::from_slice(
        &fs::read(tmp.join("noble-crypto-manifest.json")).expect("read manifest"),
    )
    .expect("parse manifest");
    let witness_bytes = fs::read(&witness_path).expect("read witness");
    let approval_bytes = fs::read(&approval_path).expect("read approval");
    let (v1_pkg_bytes, _) = pack_npkg(PackInputs {
        elf_bytes: &so_bytes,
        metadata: meta,
        witness_bytes: Some(&witness_bytes),
        approval_bytes: Some(&approval_bytes),
    })
    .expect("pack_npkg library fixture for C99 header smoke");
    fs::write(&packed_path, &v1_pkg_bytes).expect("write v1 fixture for C99 smoke");

    // Compile noble_npkg_c_smoke.c as strict C99 with ZERO -ldl!
    let smoke_src = manifest_dir.join("tests/noble_npkg_c_smoke.c");
    let smoke_bin = tmp.join("noble_npkg_c_smoke");
    let cc_out = Command::new(&cc_bin)
        .args(["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(format!("-I{}", manifest_dir.join("include").display()))
        .arg(&smoke_src)
        .arg("-o")
        .arg(&smoke_bin)
        .output()
        .expect("compile noble_npkg_c_smoke.c");
    assert!(
        cc_out.status.success(),
        "noble_npkg_c_smoke.c compile failed: {}",
        String::from_utf8_lossy(&cc_out.stderr)
    );

    let run_out = Command::new(&smoke_bin)
        .arg(&packed_path)
        .arg(&tmp)
        .output()
        .expect("run noble_npkg_c_smoke");
    assert!(
        run_out.status.success(),
        "noble_npkg_c_smoke failed: stdout={} stderr={}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    let smoke_json: serde_json::Value =
        serde_json::from_slice(&run_out.stdout).expect("parse smoke JSON");
    assert_eq!(smoke_json["passed"], true);
    assert_eq!(smoke_json["zero_copy_mmap"], true);
    assert_eq!(smoke_json["dlopen_used"], false);
    assert_eq!(smoke_json["exec_port_required_fail_closed"], true);
    assert_eq!(smoke_json["tamper_rejected_before_mmap"], true);

    let _ = fs::remove_dir_all(&tmp);
}

fn build_synthetic_elf64_so_for_machine(e_machine: u16, code: &[u8]) -> Vec<u8> {
    let mut elf = build_synthetic_elf64_so(code);
    elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    elf
}

fn build_synthetic_wasm32_module(payload_tail: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(WASM_BINARY_MAGIC.len() + payload_tail.len());
    out.extend_from_slice(&WASM_BINARY_MAGIC);
    out.extend_from_slice(payload_tail);
    out
}

fn fat_symbol_meta(
    name: &str,
    size_bytes: u32,
    stack_bound_bytes: u32,
    isa: IsaProfile,
) -> NpkgMetadataSymbol {
    NpkgMetadataSymbol {
        name: name.to_string(),
        vaddr: None,
        exec_offset: Some(0),
        size_bytes,
        stack_bound_bytes,
        isa_required: isa.as_str().to_string(),
        artifact_blake3: None,
        nssa_source: None,
        lean_proof: None,
        lean_def: None,
        verification_tier: None,
        evidence_scope: None,
        semantic_admission: None,
    }
}

#[test]
fn test_fat_multi_isa_pack_dispatch_and_negative_controls() {
    let spec_id = "aa".repeat(32);
    let contract_id = "bb".repeat(32);

    // Distinct valid code per ISA profile (x86_64: mov eax, <tag>; ret)
    let code_avx512: [u8; 6] = [0xb8, 0x10, 0x05, 0x00, 0x00, 0xc3]; // returns 0x510
    let code_avx2: [u8; 6] = [0xb8, 0x02, 0x02, 0x00, 0x00, 0xc3]; // returns 0x202
    let code_base: [u8; 6] = [0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]; // returns 0x001
    let code_arm64: [u8; 8] = [0x80, 0x08, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6]; // mov x0, #0x44; ret
    let wasm_mod = build_synthetic_wasm32_module(&[0x00, 0x01, 0x00, 0x0b]);

    let elf_avx512 = build_synthetic_elf64_so_for_machine(ELF_MACHINE_X86_64, &code_avx512);
    let elf_avx2 = build_synthetic_elf64_so_for_machine(ELF_MACHINE_X86_64, &code_avx2);
    let elf_base = build_synthetic_elf64_so_for_machine(ELF_MACHINE_X86_64, &code_base);
    let elf_arm64 = build_synthetic_elf64_so_for_machine(ELF_MACHINE_AARCH64, &code_arm64);

    let (fat_bytes, verified) = pack_fat_npkg(FatPackInputs {
        package_name: "fat_demo.npkg".to_string(),
        git_commit: Some("cafebabe".to_string()),
        evidence_scope: Some("authenticated_bytes".to_string()),
        semantic_admission: Some(false),
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        slices: vec![
            FatSliceInput {
                isa_profile: IsaProfile::X86_64Avx512Vl,
                spec_id: spec_id.clone(),
                contract_id: contract_id.clone(),
                abi_id: "11".repeat(32),
                artifact_bytes: &elf_avx512,
                stack_bound_bytes: 32,
                verification_tier: None,
                symbols: vec![fat_symbol_meta(
                    "noble_demo_tag",
                    6,
                    16,
                    IsaProfile::X86_64Avx512Vl,
                )],
            },
            FatSliceInput {
                isa_profile: IsaProfile::X86_64Avx2,
                spec_id: spec_id.clone(),
                contract_id: contract_id.clone(),
                abi_id: "22".repeat(32),
                artifact_bytes: &elf_avx2,
                stack_bound_bytes: 48,
                verification_tier: None,
                symbols: vec![fat_symbol_meta(
                    "noble_demo_tag",
                    6,
                    24,
                    IsaProfile::X86_64Avx2,
                )],
            },
            FatSliceInput {
                isa_profile: IsaProfile::X86_64Baseline,
                spec_id: spec_id.clone(),
                contract_id: contract_id.clone(),
                abi_id: "33".repeat(32),
                artifact_bytes: &elf_base,
                stack_bound_bytes: 64,
                verification_tier: None,
                symbols: vec![fat_symbol_meta(
                    "noble_demo_tag",
                    6,
                    32,
                    IsaProfile::X86_64Baseline,
                )],
            },
            FatSliceInput {
                isa_profile: IsaProfile::Aarch64Neon,
                spec_id: spec_id.clone(),
                contract_id: contract_id.clone(),
                abi_id: "44".repeat(32),
                artifact_bytes: &elf_arm64,
                stack_bound_bytes: 32,
                verification_tier: None,
                symbols: vec![fat_symbol_meta(
                    "noble_demo_tag",
                    8,
                    16,
                    IsaProfile::Aarch64Neon,
                )],
            },
            FatSliceInput {
                isa_profile: IsaProfile::Wasm32,
                spec_id: spec_id.clone(),
                contract_id: contract_id.clone(),
                abi_id: "55".repeat(32),
                artifact_bytes: &wasm_mod,
                stack_bound_bytes: 0,
                verification_tier: Some("T2_PORTABLE_BYTECODE".to_string()),
                symbols: vec![fat_symbol_meta(
                    "noble_demo_tag",
                    u32::try_from(wasm_mod.len()).expect("wasm len"),
                    0,
                    IsaProfile::Wasm32,
                )],
            },
        ],
        recipe_provenance: None,
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect("pack_fat_npkg succeeds for all 5 ISA profiles");

    assert!(verified.is_fat_multi_isa());
    assert_eq!(verified.isa_slices().len(), 5);
    assert_eq!(verified.symbols().len(), 5);

    // Deterministic host-capability dispatch selection
    assert_eq!(
        verified
            .select_best_isa_slice(HostIsaCaps::x86_64_avx512vl())
            .expect("avx512")
            .isa_profile(),
        IsaProfile::X86_64Avx512Vl
    );
    assert_eq!(
        verified
            .select_best_isa_slice(HostIsaCaps::x86_64_avx2())
            .expect("avx2")
            .isa_profile(),
        IsaProfile::X86_64Avx2
    );
    assert_eq!(
        verified
            .select_best_isa_slice(HostIsaCaps::x86_64_baseline())
            .expect("baseline")
            .isa_profile(),
        IsaProfile::X86_64Baseline
    );
    assert_eq!(
        verified
            .select_best_isa_slice(HostIsaCaps::aarch64_neon())
            .expect("neon")
            .isa_profile(),
        IsaProfile::Aarch64Neon
    );
    assert_eq!(
        verified
            .select_best_isa_slice(HostIsaCaps::wasm32())
            .expect("wasm32")
            .isa_profile(),
        IsaProfile::Wasm32
    );

    // Incompatible host CPU caps MUST fail closed with E_NPKG_NO_COMPATIBLE_ISA
    let err_no_neon = verified
        .select_best_isa_slice(HostIsaCaps::aarch64_no_neon())
        .expect_err("aarch64 without neon must fail closed");
    assert!(
        err_no_neon.to_string().contains("E_NPKG_NO_COMPATIBLE_ISA"),
        "got: {err_no_neon}"
    );
    assert!(matches!(
        err_no_neon,
        NpkgError::NoCompatibleIsa {
            host_arch: TargetArch::Aarch64,
            ..
        }
    ));

    // 1-bit tamper in EVERY ISA slice (both exec_text and payload artifact) MUST fail closed!
    let h = verified.header();
    for slice in verified.isa_slices() {
        let mut tampered_exec = fat_bytes.clone();
        let exec_pos = usize::try_from(h.exec_text_off + slice.exec_offset()).expect("pos");
        tampered_exec[exec_pos] ^= 0x01;
        assert_eq!(
            parse_and_verify_npkg_integrity(&tampered_exec),
            Err(NpkgError::SectionHashMismatch("exec_text"))
        );

        let mut tampered_pay = fat_bytes.clone();
        let pay_pos = usize::try_from(h.payload_off + slice.payload_offset()).expect("pos");
        tampered_pay[pay_pos] ^= 0x01;
        assert_eq!(
            parse_and_verify_npkg_integrity(&tampered_pay),
            Err(NpkgError::SectionHashMismatch("payload"))
        );
    }

    // Even if attacker recomputes outer section + header hashes after tampering a slice's exec byte,
    // per-slice BLAKE3 verification MUST catch it!
    let mut deep_tamper = fat_bytes.clone();
    let s1_off =
        usize::try_from(h.exec_text_off + verified.isa_slices()[1].exec_offset()).expect("off");
    deep_tamper[s1_off] ^= 0x80;
    let ex_start = usize::try_from(h.exec_text_off).expect("ex_start");
    let ex_end = ex_start + usize::try_from(h.exec_text_len).expect("ex_len");
    let new_ex_hash = *blake3::hash(&deep_tamper[ex_start..ex_end]).as_bytes();
    deep_tamper[352..384].copy_from_slice(&new_ex_hash);
    recompute_header_hash(&mut deep_tamper);
    assert_eq!(
        parse_and_verify_npkg_integrity(&deep_tamper),
        Err(NpkgError::SliceHashMismatch {
            isa: IsaProfile::X86_64Avx2,
            section: "exec_text",
        })
    );

    // Negative: duplicate ISA profile rejected
    let dup_err = pack_fat_npkg(FatPackInputs {
        package_name: "dup.npkg".to_string(),
        git_commit: None,
        evidence_scope: None,
        semantic_admission: None,
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        slices: vec![
            FatSliceInput {
                isa_profile: IsaProfile::X86_64Avx2,
                spec_id: spec_id.clone(),
                contract_id: contract_id.clone(),
                abi_id: "22".repeat(32),
                artifact_bytes: &elf_avx2,
                stack_bound_bytes: 48,
                verification_tier: None,
                symbols: vec![fat_symbol_meta("f", 6, 16, IsaProfile::X86_64Avx2)],
            },
            FatSliceInput {
                isa_profile: IsaProfile::X86_64Avx2,
                spec_id: spec_id.clone(),
                contract_id: contract_id.clone(),
                abi_id: "23".repeat(32),
                artifact_bytes: &elf_avx2,
                stack_bound_bytes: 48,
                verification_tier: None,
                symbols: vec![fat_symbol_meta("f", 6, 16, IsaProfile::X86_64Avx2)],
            },
        ],
        recipe_provenance: None,
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect_err("duplicate ISA profile must fail closed");
    assert_eq!(
        dup_err,
        NpkgError::DuplicateIsaProfile(IsaProfile::X86_64Avx2)
    );

    // Negative: mismatched spec_id across ISA slices rejected
    let spec_err = pack_fat_npkg(FatPackInputs {
        package_name: "bad_spec.npkg".to_string(),
        git_commit: None,
        evidence_scope: None,
        semantic_admission: None,
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        slices: vec![
            FatSliceInput {
                isa_profile: IsaProfile::X86_64Avx2,
                spec_id: spec_id.clone(),
                contract_id: contract_id.clone(),
                abi_id: "22".repeat(32),
                artifact_bytes: &elf_avx2,
                stack_bound_bytes: 48,
                verification_tier: None,
                symbols: vec![fat_symbol_meta("f", 6, 16, IsaProfile::X86_64Avx2)],
            },
            FatSliceInput {
                isa_profile: IsaProfile::X86_64Baseline,
                spec_id: "ff".repeat(32),
                contract_id: contract_id.clone(),
                abi_id: "33".repeat(32),
                artifact_bytes: &elf_base,
                stack_bound_bytes: 48,
                verification_tier: None,
                symbols: vec![fat_symbol_meta("f", 6, 16, IsaProfile::X86_64Baseline)],
            },
        ],
        recipe_provenance: None,
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect_err("mismatched spec_id across slices must fail closed");
    assert_eq!(
        spec_err,
        NpkgError::SliceSpecIdMismatch {
            isa: IsaProfile::X86_64Baseline
        }
    );

    // Negative: x86_64 ELF passed as aarch64-neon rejected
    let arch_err = pack_fat_npkg(FatPackInputs {
        package_name: "bad_arch.npkg".to_string(),
        git_commit: None,
        evidence_scope: None,
        semantic_admission: None,
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        slices: vec![FatSliceInput {
            isa_profile: IsaProfile::Aarch64Neon,
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: "44".repeat(32),
            artifact_bytes: &elf_avx2,
            stack_bound_bytes: 32,
            verification_tier: None,
            symbols: vec![fat_symbol_meta("f", 6, 16, IsaProfile::Aarch64Neon)],
        }],
        recipe_provenance: None,
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect_err("ELF machine arch mismatch must fail closed");
    assert!(matches!(
        arch_err,
        NpkgError::SliceArchMismatch {
            isa: IsaProfile::Aarch64Neon,
            ..
        }
    ));

    // CLI roundtrip: `noble-pack fat-pack` + `noble-pack inspect-isa`
    let tmp = unique_temp_dir("fat-cli");
    let avx2_so = tmp.join("slice_avx2.so");
    let base_so = tmp.join("slice_base.so");
    fs::write(&avx2_so, &elf_avx2).expect("write avx2 so");
    fs::write(&base_so, &elf_base).expect("write base so");

    let cfg_path = tmp.join("fat_config.json");
    let cfg_json = serde_json::json!({
        "package_name": "cli_fat_demo.npkg",
        "spec_id": spec_id,
        "contract_id": contract_id,
        "slices": [
            {
                "isa_profile": "x86_64-avx2",
                "abi_id": "22".repeat(32),
                "artifact_path": "slice_avx2.so",
                "stack_bound_bytes": 48,
                "symbols": [{
                    "name": "noble_demo_tag",
                    "exec_offset": 0,
                    "size_bytes": 6,
                    "stack_bound_bytes": 24,
                    "isa_required": "x86_64-avx2"
                }]
            },
            {
                "isa_profile": "x86_64-baseline",
                "abi_id": "33".repeat(32),
                "artifact_path": "slice_base.so",
                "stack_bound_bytes": 64,
                "symbols": [{
                    "name": "noble_demo_tag",
                    "exec_offset": 0,
                    "size_bytes": 6,
                    "stack_bound_bytes": 32,
                    "isa_required": "x86_64-baseline"
                }]
            }
        ]
    });
    fs::write(
        &cfg_path,
        serde_json::to_vec_pretty(&cfg_json).expect("json"),
    )
    .expect("write cfg");
    let out_fat = tmp.join("cli_fat_demo.npkg");
    let out_fat_unpkg = tmp.join("cli_fat_demo.unpkg");

    // Unproved CLI `fat-pack` without `--nld1-dir` MUST fail closed with E_NPKG_PROOF_REQUIRED!
    let fp_denied = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["fat-pack", "--config"])
        .arg(&cfg_path)
        .arg("--output")
        .arg(&out_fat)
        .output()
        .expect("run unproved fat-pack");
    assert!(!fp_denied.status.success());
    assert!(String::from_utf8_lossy(&fp_denied.stderr).contains("E_NPKG_PROOF_REQUIRED"));

    let fp_out = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["fat-pack-unpkg", "--config"])
        .arg(&cfg_path)
        .arg("--output")
        .arg(&out_fat_unpkg)
        .output()
        .expect("run fat-pack-unpkg");
    assert!(
        fp_out.status.success(),
        "fat-pack-unpkg failed: {}",
        String::from_utf8_lossy(&fp_out.stderr)
    );
    let fp_val: serde_json::Value =
        serde_json::from_slice(&fp_out.stdout).expect("fat-pack-unpkg json");
    assert_eq!(fp_val["kind"], "unpkg_unverified");
    assert_eq!(fp_val["admitted"], false);
    assert_eq!(fp_val["proof_present"], false);
    assert_eq!(fp_val["is_fat_multi_isa"], true);
    assert_eq!(fp_val["slice_count"], 2);

    // `inspect-isa` on `.unpkg` MUST fail closed with E_UNPKG_NOT_NPKG!
    let insp_unpkg_denied = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["inspect-isa"])
        .arg(&out_fat_unpkg)
        .output()
        .expect("run inspect-isa on unpkg");
    assert!(!insp_unpkg_denied.status.success());
    assert!(String::from_utf8_lossy(&insp_unpkg_denied.stderr).contains("E_UNPKG_NOT_NPKG"));

    // Pack 2-slice library fixture for `inspect-isa` CLI dispatch checks
    let (two_slice_bytes, _) = pack_fat_npkg(FatPackInputs {
        package_name: "cli_fat_demo.npkg".to_string(),
        git_commit: None,
        evidence_scope: None,
        semantic_admission: None,
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        slices: vec![
            FatSliceInput {
                isa_profile: IsaProfile::X86_64Avx2,
                spec_id: spec_id.clone(),
                contract_id: contract_id.clone(),
                abi_id: "22".repeat(32),
                artifact_bytes: &elf_avx2,
                stack_bound_bytes: 48,
                verification_tier: None,
                symbols: vec![NpkgMetadataSymbol {
                    name: "noble_demo_tag".to_string(),
                    vaddr: None,
                    exec_offset: Some(0),
                    size_bytes: 6,
                    stack_bound_bytes: 24,
                    isa_required: "x86_64-avx2".to_string(),
                    artifact_blake3: None,
                    nssa_source: None,
                    lean_proof: None,
                    lean_def: None,
                    verification_tier: None,
                    evidence_scope: None,
                    semantic_admission: None,
                }],
            },
            FatSliceInput {
                isa_profile: IsaProfile::X86_64Baseline,
                spec_id: spec_id.clone(),
                contract_id: contract_id.clone(),
                abi_id: "33".repeat(32),
                artifact_bytes: &elf_base,
                stack_bound_bytes: 64,
                verification_tier: None,
                symbols: vec![NpkgMetadataSymbol {
                    name: "noble_demo_tag".to_string(),
                    vaddr: None,
                    exec_offset: Some(0),
                    size_bytes: 6,
                    stack_bound_bytes: 32,
                    isa_required: "x86_64-baseline".to_string(),
                    artifact_blake3: None,
                    nssa_source: None,
                    lean_proof: None,
                    lean_def: None,
                    verification_tier: None,
                    evidence_scope: None,
                    semantic_admission: None,
                }],
            },
        ],
        recipe_provenance: None,
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect("pack 2-slice fat fixture");
    fs::write(&out_fat, &two_slice_bytes).expect("write 2-slice fat fixture");

    // inspect-isa with --host-isa x86_64-avx512vl picks highest available (x86_64-avx2)
    let insp_ok = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["inspect-isa"])
        .arg(&out_fat)
        .args(["--host-isa", "x86_64-avx512vl"])
        .output()
        .expect("run inspect-isa");
    assert!(
        insp_ok.status.success(),
        "inspect-isa failed: {}",
        String::from_utf8_lossy(&insp_ok.stderr)
    );
    let insp_val: serde_json::Value =
        serde_json::from_slice(&insp_ok.stdout).expect("inspect json");
    assert_eq!(insp_val["selected_isa_profile"], "x86_64-avx2");

    // inspect-isa with incompatible --host-isa aarch64-neon MUST fail closed!
    let insp_bad = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["inspect-isa"])
        .arg(&out_fat)
        .args(["--host-isa", "aarch64-neon"])
        .output()
        .expect("run inspect-isa incompatible");
    assert!(!insp_bad.status.success());
    assert!(String::from_utf8_lossy(&insp_bad.stderr).contains("E_NPKG_NO_COMPATIBLE_ISA"));

    // Live C99 zero-copy multi-ISA dispatch test (`examples/ff-consumer-demo/multi_isa_dispatch_test.c`)
    let fat5_path = tmp.join("fat5_demo.npkg");
    fs::write(&fat5_path, &fat_bytes).expect("write fat5_demo.npkg");
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .expect("repo root")
        .to_path_buf();
    let Some(cc_bin) = find_working_c_compiler(&tmp) else {
        panic!("working C compiler not found in PATH");
    };
    let dispatch_src = repo_root.join("examples/ff-consumer-demo/multi_isa_dispatch_test.c");
    let dispatch_bin = tmp.join("multi_isa_dispatch_test");
    let cc_out = Command::new(&cc_bin)
        .args(["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(format!(
            "-I{}",
            repo_root.join("tools/noble-crypto-so/include").display()
        ))
        .arg(&dispatch_src)
        .arg("-o")
        .arg(&dispatch_bin)
        .output()
        .expect("compile multi_isa_dispatch_test.c");
    assert!(
        cc_out.status.success(),
        "multi_isa_dispatch_test.c compile failed: {}",
        String::from_utf8_lossy(&cc_out.stderr)
    );
    let run_dispatch = Command::new(&dispatch_bin)
        .arg(&fat5_path)
        .output()
        .expect("run multi_isa_dispatch_test");
    assert!(
        run_dispatch.status.success(),
        "multi_isa_dispatch_test failed: stdout={} stderr={}",
        String::from_utf8_lossy(&run_dispatch.stdout),
        String::from_utf8_lossy(&run_dispatch.stderr)
    );
    let disp_val: serde_json::Value =
        serde_json::from_slice(&run_dispatch.stdout).expect("dispatch json");
    assert_eq!(disp_val["passed"], true);
    assert_eq!(disp_val["slices_authenticated"], 5);
    assert_eq!(disp_val["fail_closed_verified"], true);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn authenticated_bytes_declarations_and_verdict_downgrades() {
    use std::os::unix::fs::PermissionsExt;

    let tmp = unique_temp_dir("auth-declarations");
    let code = vec![0xC3u8; 16];
    let elf = build_synthetic_elf64_so(&code);
    let spec = "aa".repeat(32);
    let contract = "bb".repeat(32);
    let abi = "cc".repeat(32);

    // Absent tier defaults to the explicit non-certificate class, never T1.
    let meta_json = format!(
        r#"{{"schema":"npkg-metadata/v1","package_name":"default_tier.npkg","isa_required":"x86_64",
            "spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}",
            "symbols":[{{"name":"entry","exec_offset":0,"size_bytes":16,"stack_bound_bytes":16,"isa_required":"x86_64"}}]}}"#
    );
    let metadata: NpkgMetadata = serde_json::from_str(&meta_json).expect("metadata json");
    assert_eq!(
        metadata.verification_tier,
        noble_pack::format::AUTHENTICATED_BYTES_TIER
    );
    let (pkg, verified) = pack_npkg(PackInputs {
        elf_bytes: &elf,
        metadata,
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect("default tier pack");
    assert_eq!(
        verified.declared_verification_tier(),
        noble_pack::format::AUTHENTICATED_BYTES_TIER
    );
    assert_eq!(
        verified.evidence_depth(),
        noble_pack::format::CONTAINER_INTEGRITY_ONLY_EVIDENCE
    );
    assert_eq!(
        verified.isa_slices()[0]
            .span_coverage()
            .expect("native coverage")
            .symbol_bytes(),
        16
    );

    // Unknown tiers and self-declared semantic admission are refused at pack time.
    let unknown_tier: NpkgMetadata = serde_json::from_str(&meta_json.replace(
        "\"package_name\"",
        "\"verification_tier\":\"T9_NOT_A_TIER\",\"package_name\"",
    ))
    .expect("metadata json");
    let err = pack_npkg(PackInputs {
        elf_bytes: &elf,
        metadata: unknown_tier,
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect_err("unknown tier must be refused");
    assert!(matches!(err, NpkgError::UnsupportedVerificationTier(_)));

    let admitted: NpkgMetadata = serde_json::from_str(&meta_json.replace(
        "\"package_name\"",
        "\"semantic_admission\":true,\"package_name\"",
    ))
    .expect("metadata json");
    let err = pack_npkg(PackInputs {
        elf_bytes: &elf,
        metadata: admitted,
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect_err("semantic_admission=true must be refused");
    assert!(err.to_string().contains("E_NPKG_SELF_DECLARED_ADMISSION"));

    // A declared per-symbol digest or vaddr that disagrees with the bytes is refused.
    let symbol_meta = |extra: &str| -> NpkgMetadata {
        serde_json::from_str(&format!(
            r#"{{"schema":"npkg-metadata/v1","package_name":"bad_symbol.npkg","isa_required":"x86_64",
                "spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}",
                "symbols":[{{"name":"entry","exec_offset":0,"size_bytes":16,"stack_bound_bytes":16,"isa_required":"x86_64"{extra}}}]}}"#
        ))
        .expect("metadata json")
    };
    let wrong_digest = symbol_meta(&format!(r#","artifact_blake3":"{}""#, "ee".repeat(32)));
    let err = pack_npkg(PackInputs {
        elf_bytes: &elf,
        metadata: wrong_digest,
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect_err("wrong declared digest must be refused");
    assert!(err.to_string().contains("artifact_blake3"));

    let wrong_vaddr = symbol_meta(r#","vaddr":2"#);
    let err = pack_npkg(PackInputs {
        elf_bytes: &elf,
        metadata: wrong_vaddr,
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect_err("wrong declared vaddr must be refused");
    assert!(err.to_string().contains("vaddr"));

    // Exercise the CLI boundary with a well-formed response, then corrupt one
    // binding at a time. Successful process exit never upgrades a verdict.
    let witness = |name: &str, verdict: &str| -> PathBuf {
        let path = tmp.join(name);
        fs::write(&path, format!("#!/bin/sh\nprintf '%s\\n' '{verdict}'\n"))
            .expect("write witness");
        let mut perms = fs::metadata(&path).expect("stat witness").permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&path, perms).expect("chmod witness");
        path
    };
    let manifest = tmp.join("manifest.json");
    fs::write(&manifest, br#"{}"#).expect("write manifest");
    let pubkey = "00".repeat(32);
    let verify = |response: &serde_json::Value, auth_only: bool, require_replayed: bool| {
        verify_npkg_bytes(
            &pkg,
            &VerifyOptions {
                witness_bin: Some(witness("checker.sh", &response.to_string())),
                manifest_path: Some(manifest.clone()),
                lms_pubkey_hex: Some(pubkey.clone()),
                symbol_receipts_path: None,
                require_replayed,
                auth_only,
            },
        )
    };
    let mut response = serde_json::json!({
        "schema": "noble-witness-check-npkg/v1", "status": "authenticated_unreplayed",
        "auth_mode": "lms_pubkey", "authenticated": true, "admitted": false, "verified": false,
        "npkg_blake3": blake3::hash(&pkg).to_hex().as_str(),
        "header_blake3": noble_pack::format::hex_encode(&verified.header().header_blake3),
        "exec_text_blake3": noble_pack::format::hex_encode(&verified.header().exec_text_blake3),
        "artifact_blake3": noble_pack::format::hex_encode(&verified.header().artifact_blake3),
        "exported_symbol_count": 1, "authenticated_symbol_count": 1,
        "live_replayed": false, "independent_kernel_verified": false,
        "replayed_symbol_count": 0, "verified_symbol_count": 0,
        // Nothing verified: every exec_text byte is unverified (audit F7).
        "exec_text_len": verified.header().exec_text_len,
        "unverified_text_bytes": verified.header().exec_text_len,
        "uncovered_text_bytes": 0, "wx_clean": true,
    });
    let report = verify(&response, true, false).expect("authenticated only");
    assert!(report.authentication.authenticated && report.span_coverage.complete);
    assert!(!report.certified_claim.admitted && !report.certified_claim.complete_symbol_coverage);
    assert!(!report.replay.live_replayed);
    assert!(verify(&response, false, true).is_err());
    for (field, bad) in [
        ("status", serde_json::json!("verified_static_unreplayed")),
        ("npkg_blake3", serde_json::json!("dd".repeat(32))),
        ("admitted", serde_json::json!(true)),
        ("authenticated", serde_json::json!(false)),
        ("authenticated_symbol_count", serde_json::json!(0)),
        ("verified_symbol_count", serde_json::json!(1)),
        // The old hard-coded 0 claimed verified bytes beside `verified: false` (audit F7).
        ("unverified_text_bytes", serde_json::json!(0)),
        ("exec_text_len", serde_json::Value::Null),
    ] {
        let mut altered = response.clone();
        altered[field] = bad;
        let err = verify(&altered, false, false).expect_err(field);
        assert!(err.starts_with("E_NPKG_WITNESS_MISMATCH"));
    }
    response["status"] = "statement_checked_unadmitted".into();
    response["live_replayed"] = true.into();
    response["independent_kernel_verified"] = true.into();
    response["replayed_symbol_count"] = 1.into();
    let report = verify(&response, false, true).expect("replay is diagnostic");
    assert!(report.replay.live_replayed && report.replay.independent_kernel_verified);
    assert!(!report.certified_claim.admitted && !report.certified_claim.verified);
    assert_eq!(report.certified_claim.verified_symbol_count, 0);
    assert!(verify(&response, true, false).is_err());

    // Relative or omitted --witness-bin MUST be rejected fail-closed (no untrusted PATH lookup)
    let rel_err = verify_npkg_bytes(
        &pkg,
        &VerifyOptions {
            witness_bin: Some(PathBuf::from("noble-witness-check")),
            manifest_path: Some(manifest.clone()),
            lms_pubkey_hex: Some(pubkey.clone()),
            symbol_receipts_path: None,
            require_replayed: false,
            auth_only: true,
        },
    )
    .expect_err("relative --witness-bin must fail closed");
    assert!(rel_err.starts_with("E_NPKG_VERIFY_USAGE"));

    let missing_bin_err = verify_npkg_bytes(
        &pkg,
        &VerifyOptions {
            witness_bin: None,
            manifest_path: Some(manifest.clone()),
            lms_pubkey_hex: Some(pubkey.clone()),
            symbol_receipts_path: None,
            require_replayed: false,
            auth_only: true,
        },
    )
    .expect_err("missing --witness-bin must fail closed");
    assert!(missing_bin_err.starts_with("E_NPKG_VERIFY_USAGE"));
    response["replayed_symbol_count"] = 0.into();
    assert!(verify(&response, false, true).is_err());
    let _ = fs::remove_dir_all(&tmp);
}

fn test_hash_len_prefixed_str(h: &mut blake3::Hasher, s: &str) {
    let len = u64::try_from(s.len()).expect("len u64");
    h.update(&len.to_le_bytes());
    h.update(s.as_bytes());
    h.update(&[0u8]);
}

fn test_escape_json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len().saturating_add(2));
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn flip_one_hex_bit(hex: &str) -> String {
    let mut chars: Vec<char> = hex.chars().collect();
    let flipped = match chars[0] {
        '0' => '1',
        '1' => '0',
        '2' => '3',
        '3' => '2',
        '4' => '5',
        '5' => '4',
        '6' => '7',
        '7' => '6',
        '8' => '9',
        '9' => '8',
        'a' => 'b',
        'b' => 'a',
        'c' => 'd',
        'd' => 'c',
        'e' => 'f',
        'f' => 'e',
        other => panic!("unexpected hex char `{other}`"),
    };
    chars[0] = flipped;
    chars.into_iter().collect()
}

struct CanonicalRecipeArgs<'a> {
    parent_blake3: &'a str,
    ssa_blake3: &'a str,
    contract_id: &'a str,
    abi_id: &'a str,
    toolchain_blake3: &'a str,
    transform: &'a str,
    rule_hashes: &'a [String],
    params_canonical_json: &'a str,
    expected_output_blake3: &'a str,
}

fn canonical_recipe_json_and_value(args: CanonicalRecipeArgs<'_>) -> (serde_json::Value, String) {
    let CanonicalRecipeArgs {
        parent_blake3,
        ssa_blake3,
        contract_id,
        abi_id,
        toolchain_blake3,
        transform,
        rule_hashes,
        params_canonical_json,
        expected_output_blake3,
    } = args;
    let mut h = blake3::Hasher::new();
    h.update(NOBLE_RECIPE_DIGEST_DOMAIN_V1.as_bytes());
    h.update(&[0u8]);
    test_hash_len_prefixed_str(&mut h, NOBLE_RECIPE_SCHEMA_V1);
    test_hash_len_prefixed_str(&mut h, parent_blake3);
    test_hash_len_prefixed_str(&mut h, ssa_blake3);
    test_hash_len_prefixed_str(&mut h, contract_id);
    test_hash_len_prefixed_str(&mut h, abi_id);
    test_hash_len_prefixed_str(&mut h, toolchain_blake3);
    test_hash_len_prefixed_str(&mut h, transform);
    h.update(&(rule_hashes.len() as u64).to_le_bytes());
    for rule in rule_hashes {
        test_hash_len_prefixed_str(&mut h, rule);
    }
    test_hash_len_prefixed_str(&mut h, params_canonical_json);
    test_hash_len_prefixed_str(&mut h, expected_output_blake3);
    test_hash_len_prefixed_str(&mut h, ssa_blake3);
    test_hash_len_prefixed_str(&mut h, contract_id);
    test_hash_len_prefixed_str(&mut h, abi_id);
    let recipe_blake3 = h.finalize().to_hex().to_string();

    let mut rules_buf = String::from("[");
    for (idx, rule) in rule_hashes.iter().enumerate() {
        if idx > 0 {
            rules_buf.push(',');
        }
        rules_buf.push_str(&test_escape_json_string(rule));
    }
    rules_buf.push(']');

    let canon = format!(
        "{{\"schema\":{},\"parent_blake3\":{},\"parent_canonical_ssa_blake3\":{},\"parent_contract_id\":{},\"parent_abi_id\":{},\"pinned_toolchain_blake3\":{},\"transform\":{},\"rule_hashes\":{},\"params_canonical_json\":{},\"expected_output_blake3\":{},\"expected_canonical_ssa_blake3\":{},\"expected_contract_id\":{},\"expected_abi_id\":{},\"recipe_blake3\":{}}}",
        test_escape_json_string(NOBLE_RECIPE_SCHEMA_V1),
        test_escape_json_string(parent_blake3),
        test_escape_json_string(ssa_blake3),
        test_escape_json_string(contract_id),
        test_escape_json_string(abi_id),
        test_escape_json_string(toolchain_blake3),
        test_escape_json_string(transform),
        rules_buf,
        test_escape_json_string(params_canonical_json),
        test_escape_json_string(expected_output_blake3),
        test_escape_json_string(ssa_blake3),
        test_escape_json_string(contract_id),
        test_escape_json_string(abi_id),
        test_escape_json_string(&recipe_blake3),
    );
    let val = serde_json::json!({
        "schema": NOBLE_RECIPE_SCHEMA_V1,
        "parent_blake3": parent_blake3,
        "parent_canonical_ssa_blake3": ssa_blake3,
        "parent_contract_id": contract_id,
        "parent_abi_id": abi_id,
        "pinned_toolchain_blake3": toolchain_blake3,
        "transform": transform,
        "rule_hashes": rule_hashes,
        "params_canonical_json": params_canonical_json,
        "expected_output_blake3": expected_output_blake3,
        "expected_canonical_ssa_blake3": ssa_blake3,
        "expected_contract_id": contract_id,
        "expected_abi_id": abi_id,
        "recipe_blake3": recipe_blake3
    });
    (val, canon)
}

fn build_recipe_provenance_json(
    isa_profile: &str,
    slice_len: u64,
    pkg_contract_id: &str,
    slice_contract_id: &str,
    slice_exec_blake3: &str,
    slice_recipe_expected_output: &str,
) -> serde_json::Value {
    let h = |tag: &[u8]| blake3::hash(tag).to_hex().to_string();
    let (pkg_recipe_val, pkg_recipe_canon) =
        canonical_recipe_json_and_value(CanonicalRecipeArgs {
            parent_blake3: &h(b"parent"),
            ssa_blake3: &h(b"ssa"),
            contract_id: pkg_contract_id,
            abi_id: &h(b"abi"),
            toolchain_blake3: &h(b"tc"),
            transform: "pack_fat_npkg_v2",
            rule_hashes: &[],
            params_canonical_json: "{\"profile\":\"release\"}",
            expected_output_blake3: &h(b"pkg-out"),
        });
    let (slice_recipe_val, slice_recipe_canon) =
        canonical_recipe_json_and_value(CanonicalRecipeArgs {
            parent_blake3: &h(b"parent"),
            ssa_blake3: &h(b"ssa"),
            contract_id: slice_contract_id,
            abi_id: &h(b"abi"),
            toolchain_blake3: &h(b"tc"),
            transform: "lower_x86_regalloc",
            rule_hashes: &[],
            params_canonical_json: "{}",
            expected_output_blake3: slice_recipe_expected_output,
        });

    let mut ph = blake3::Hasher::new();
    ph.update(NPKG_RECIPE_PROVENANCE_DIGEST_DOMAIN_V1.as_bytes());
    ph.update(&[0u8]);
    test_hash_len_prefixed_str(&mut ph, NPKG_RECIPE_PROVENANCE_SCHEMA_V1);
    test_hash_len_prefixed_str(&mut ph, &pkg_recipe_canon);
    ph.update(&1u64.to_le_bytes());
    test_hash_len_prefixed_str(&mut ph, isa_profile);
    test_hash_len_prefixed_str(&mut ph, slice_exec_blake3);
    ph.update(&slice_len.to_le_bytes());
    test_hash_len_prefixed_str(&mut ph, &slice_recipe_canon);
    let provenance_blake3 = ph.finalize().to_hex().to_string();

    serde_json::json!({
        "schema": NPKG_RECIPE_PROVENANCE_SCHEMA_V1,
        "package_recipe": pkg_recipe_val,
        "slice_recipes": [{
            "isa_profile": isa_profile,
            "slice_exec_blake3": slice_exec_blake3,
            "slice_len_bytes": slice_len,
            "recipe": slice_recipe_val
        }],
        "provenance_blake3": provenance_blake3
    })
}

fn sample_recipe_provenance_json(isa_profile: &str, slice_len: u64) -> serde_json::Value {
    let h = |tag: &[u8]| blake3::hash(tag).to_hex().to_string();
    let contract = h(b"contract");
    let slice_exec = h(b"slice-exec");
    build_recipe_provenance_json(
        isa_profile,
        slice_len,
        &contract,
        &contract,
        &slice_exec,
        &slice_exec,
    )
}

fn sample_compact_witness_chunked_json() -> serde_json::Value {
    let h = |tag: &[u8]| blake3::hash(tag).to_hex().to_string();
    let full_proof = h(b"full-proof");
    let root = format!("mantle/castore/{}", h(b"castore-root"));
    let chunk_count: u32 = 12;
    let total_logical_bytes: u64 = 524_288;
    let shared_base_chunks: u32 = 10;

    let mut wh = blake3::Hasher::new();
    wh.update(NPKG_COMPACT_WITNESS_DIGEST_DOMAIN_V1.as_bytes());
    wh.update(&[0u8]);
    test_hash_len_prefixed_str(&mut wh, NPKG_COMPACT_WITNESS_SCHEMA_V1);
    test_hash_len_prefixed_str(&mut wh, "chunked_castore_manifest_ref");
    test_hash_len_prefixed_str(&mut wh, &full_proof);
    test_hash_len_prefixed_str(&mut wh, &root);
    wh.update(&chunk_count.to_le_bytes());
    wh.update(&total_logical_bytes.to_le_bytes());
    wh.update(&shared_base_chunks.to_le_bytes());
    let witness_blake3 = wh.finalize().to_hex().to_string();

    serde_json::json!({
        "schema": NPKG_COMPACT_WITNESS_SCHEMA_V1,
        "witness_kind": {
            "kind": "chunked_castore_manifest_ref",
            "full_proof_blake3": full_proof,
            "manifest_castore_root": root,
            "chunk_count": chunk_count,
            "total_logical_bytes": total_logical_bytes,
            "shared_base_chunks": shared_base_chunks
        },
        "witness_blake3": witness_blake3
    })
}

fn sample_compact_witness_rewrite_json() -> serde_json::Value {
    let h = |tag: &[u8]| blake3::hash(tag).to_hex().to_string();
    let base_slice = h(b"base-slice");
    let opt_slice = h(b"opt-slice");
    let base_receipt = h(b"base-receipt");
    let rule_1 = h(b"rule-1");
    let rule_offsets: [u32; 1] = [0];
    let byte_len_before: u32 = 48;
    let byte_len_after: u32 = 48;

    let mut wh = blake3::Hasher::new();
    wh.update(NPKG_COMPACT_WITNESS_DIGEST_DOMAIN_V1.as_bytes());
    wh.update(&[0u8]);
    test_hash_len_prefixed_str(&mut wh, NPKG_COMPACT_WITNESS_SCHEMA_V1);
    test_hash_len_prefixed_str(&mut wh, "proved_rewrite_trace_witness");
    test_hash_len_prefixed_str(&mut wh, &base_slice);
    test_hash_len_prefixed_str(&mut wh, &opt_slice);
    test_hash_len_prefixed_str(&mut wh, &base_receipt);
    wh.update(&1u64.to_le_bytes());
    test_hash_len_prefixed_str(&mut wh, &rule_1);
    wh.update(&1u64.to_le_bytes());
    wh.update(&rule_offsets[0].to_le_bytes());
    wh.update(&[1u8]);
    wh.update(&[1u8]);
    wh.update(&byte_len_before.to_le_bytes());
    wh.update(&byte_len_after.to_le_bytes());
    let witness_blake3 = wh.finalize().to_hex().to_string();

    serde_json::json!({
        "schema": NPKG_COMPACT_WITNESS_SCHEMA_V1,
        "witness_kind": {
            "kind": "proved_rewrite_trace_witness",
            "base_slice_blake3": base_slice,
            "optimized_slice_blake3": opt_slice,
            "base_receipt_blake3": base_receipt,
            "rule_hashes": [rule_1],
            "rule_offsets": rule_offsets,
            "ct_checked_final_program": true,
            "step_bound_non_increasing": true,
            "byte_len_before": byte_len_before,
            "byte_len_after": byte_len_after
        },
        "witness_blake3": witness_blake3
    })
}

#[test]
fn test_embed_recipe_and_compact_witness_cli_roundtrip_and_negative_controls() {
    let tmp = unique_temp_dir("embed-recipe-witness");
    let code = vec![0xC3u8; 48];
    let elf = build_synthetic_elf64_so(&code);
    let elf_path = tmp.join("demo.so");
    fs::write(&elf_path, &elf).expect("write elf");

    let meta = sample_metadata();
    let meta_path = tmp.join("meta.json");
    fs::write(
        &meta_path,
        serde_json::to_vec_pretty(&meta).expect("serialize meta"),
    )
    .expect("write meta");

    let prov_val = sample_recipe_provenance_json("x86_64-baseline", 48);
    let prov_bytes = serde_json::to_vec(&prov_val).expect("serialize prov");
    let prov_path = tmp.join("recipe_provenance.json");
    fs::write(&prov_path, &prov_bytes).expect("write prov");

    let cw_val = sample_compact_witness_rewrite_json();
    let cw_bytes = serde_json::to_vec(&cw_val).expect("cw");
    let cw_path = tmp.join("compact_witness.json");
    fs::write(&cw_path, &cw_bytes).expect("write cw");

    let legacy_wit_path = tmp.join("legacy_witness.json");
    fs::write(&legacy_wit_path, br#"{"legacy":true}"#).expect("write legacy witness");

    // 1. Backward compatibility: packing without --embed-recipe produces byte-identical metadata
    //    omitting `recipe_provenance` completely (using `pack-unpkg` for unverified containers).
    let legacy_out_path = tmp.join("legacy.unpkg");
    let legacy_cmd = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["pack-unpkg", "--input"])
        .arg(&elf_path)
        .arg("--metadata")
        .arg(&meta_path)
        .arg("--output")
        .arg(&legacy_out_path)
        .output()
        .expect("run legacy pack-unpkg");
    assert!(
        legacy_cmd.status.success(),
        "legacy pack-unpkg failed: {}",
        String::from_utf8_lossy(&legacy_cmd.stderr)
    );
    let legacy_pkg = fs::read(&legacy_out_path).expect("read legacy unpkg");
    let legacy_verified =
        noble_pack::unpkg::parse_and_verify_unpkg_integrity(&legacy_pkg).expect("verify legacy");
    assert!(legacy_verified.metadata().recipe_provenance.is_none());
    let legacy_meta_str =
        core::str::from_utf8(legacy_verified.metadata_bytes()).expect("utf8 meta");
    assert!(!legacy_meta_str.contains("recipe_provenance"));

    // 2. pack-unpkg with --embed-recipe AND --compact-witness succeeds & roundtrips cleanly!
    let prov_out_path = tmp.join("with_recipe_and_cw.unpkg");
    let pack_cmd = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["pack-unpkg", "--input"])
        .arg(&elf_path)
        .arg("--metadata")
        .arg(&meta_path)
        .arg("--embed-recipe")
        .arg(&prov_path)
        .arg("--compact-witness")
        .arg(&cw_path)
        .arg("--output")
        .arg(&prov_out_path)
        .output()
        .expect("run pack-unpkg with --embed-recipe --compact-witness");
    assert!(
        pack_cmd.status.success(),
        "pack-unpkg with --embed-recipe --compact-witness failed: {}",
        String::from_utf8_lossy(&pack_cmd.stderr)
    );
    let pack_json: serde_json::Value =
        serde_json::from_slice(&pack_cmd.stdout).expect("parse pack-unpkg stdout");
    assert_eq!(pack_json["has_recipe_provenance"], true);
    assert_eq!(pack_json["witness_len"], cw_bytes.len() as u64);

    let packed_bytes = fs::read(&prov_out_path).expect("read packed unpkg");
    let verified =
        noble_pack::unpkg::parse_and_verify_unpkg_integrity(&packed_bytes).expect("verify packed");
    assert_eq!(verified.metadata().recipe_provenance.as_ref(), Some(&prov_val));
    assert_eq!(verified.witness(), cw_bytes.as_slice());

    // 3. fat-pack-unpkg with --embed-recipe AND --compact-witness (chunked manifest ref) succeeds!
    let code_base: [u8; 6] = [0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3];
    let code_arm: [u8; 8] = [0x80, 0x08, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6];
    let elf_base = build_synthetic_elf64_so_for_machine(ELF_MACHINE_X86_64, &code_base);
    let elf_arm = build_synthetic_elf64_so_for_machine(ELF_MACHINE_AARCH64, &code_arm);
    fs::write(tmp.join("fat_x86.so"), &elf_base).expect("write fat_x86.so");
    fs::write(tmp.join("fat_arm.so"), &elf_arm).expect("write fat_arm.so");
    let fat_cfg_path = tmp.join("fat_cfg.json");
    let fat_cfg = serde_json::json!({
        "package_name": "fat_provenanced.npkg",
        "spec_id": "aa".repeat(32),
        "contract_id": "bb".repeat(32),
        "slices": [
            {
                "isa_profile": "x86_64-baseline",
                "abi_id": "11".repeat(32),
                "artifact_path": "fat_x86.so",
                "stack_bound_bytes": 32,
                "symbols": [{
                    "name": "noble_demo",
                    "exec_offset": 0,
                    "size_bytes": 6,
                    "stack_bound_bytes": 16,
                    "isa_required": "x86_64-baseline"
                }]
            },
            {
                "isa_profile": "aarch64-neon",
                "abi_id": "22".repeat(32),
                "artifact_path": "fat_arm.so",
                "stack_bound_bytes": 32,
                "symbols": [{
                    "name": "noble_demo",
                    "exec_offset": 0,
                    "size_bytes": 8,
                    "stack_bound_bytes": 16,
                    "isa_required": "aarch64-neon"
                }]
            }
        ]
    });
    fs::write(
        &fat_cfg_path,
        serde_json::to_vec_pretty(&fat_cfg).expect("fat cfg json"),
    )
    .expect("write fat cfg");

    let chunked_cw_val = sample_compact_witness_chunked_json();
    let chunked_cw_bytes = serde_json::to_vec(&chunked_cw_val).expect("chunked cw");
    let chunked_cw_path = tmp.join("chunked_cw.json");
    fs::write(&chunked_cw_path, &chunked_cw_bytes).expect("write chunked cw");

    let fat_out_path = tmp.join("fat_provenanced.unpkg");
    let fat_cmd = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["fat-pack-unpkg", "--config"])
        .arg(&fat_cfg_path)
        .arg("--embed-recipe")
        .arg(&prov_path)
        .arg("--compact-witness")
        .arg(&chunked_cw_path)
        .arg("--output")
        .arg(&fat_out_path)
        .output()
        .expect("run fat-pack-unpkg with --embed-recipe --compact-witness");
    assert!(
        fat_cmd.status.success(),
        "fat-pack-unpkg failed: {}",
        String::from_utf8_lossy(&fat_cmd.stderr)
    );
    let fat_json: serde_json::Value =
        serde_json::from_slice(&fat_cmd.stdout).expect("fat stdout json");
    assert_eq!(fat_json["has_recipe_provenance"], true);
    assert_eq!(fat_json["witness_len"], chunked_cw_bytes.len() as u64);
    let fat_verified =
        noble_pack::unpkg::parse_and_verify_unpkg_integrity(&fs::read(&fat_out_path).expect("read fat"))
            .expect("verify fat");
    assert_eq!(
        fat_verified.metadata().recipe_provenance.as_ref(),
        Some(&prov_val)
    );
    assert_eq!(fat_verified.witness(), chunked_cw_bytes.as_slice());

    // 4. Conflicting --witness + --compact-witness MUST fail closed on BOTH pack-unpkg and fat-pack-unpkg!
    let conflict_pack = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["pack-unpkg", "--input"])
        .arg(&elf_path)
        .arg("--metadata")
        .arg(&meta_path)
        .arg("--witness")
        .arg(&legacy_wit_path)
        .arg("--compact-witness")
        .arg(&cw_path)
        .arg("--output")
        .arg(tmp.join("conflict.unpkg"))
        .output()
        .expect("run conflicting pack-unpkg");
    assert!(!conflict_pack.status.success());
    assert!(
        String::from_utf8_lossy(&conflict_pack.stderr)
            .contains("E_NPKG_CONFLICTING_WITNESS_FLAGS"),
        "stderr: {}",
        String::from_utf8_lossy(&conflict_pack.stderr)
    );

    let conflict_fat = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["fat-pack-unpkg", "--config"])
        .arg(&fat_cfg_path)
        .arg("--witness")
        .arg(&legacy_wit_path)
        .arg("--compact-witness")
        .arg(&chunked_cw_path)
        .arg("--output")
        .arg(tmp.join("conflict_fat.unpkg"))
        .output()
        .expect("run conflicting fat-pack-unpkg");
    assert!(!conflict_fat.status.success());
    assert!(
        String::from_utf8_lossy(&conflict_fat.stderr)
            .contains("E_NPKG_CONFLICTING_WITNESS_FLAGS"),
        "stderr: {}",
        String::from_utf8_lossy(&conflict_fat.stderr)
    );

    // 5. Atomic O_NOFOLLOW symlink rejection for BOTH --embed-recipe and --compact-witness!
    #[cfg(unix)]
    {
        let prov_symlink = tmp.join("prov_symlink.json");
        std::os::unix::fs::symlink(&prov_path, &prov_symlink).expect("create prov symlink");
        let sym_prov_cmd = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
            .args(["pack-unpkg", "--input"])
            .arg(&elf_path)
            .arg("--metadata")
            .arg(&meta_path)
            .arg("--embed-recipe")
            .arg(&prov_symlink)
            .arg("--output")
            .arg(tmp.join("sym_prov.unpkg"))
            .output()
            .expect("run pack-unpkg with symlink --embed-recipe");
        assert!(
            !sym_prov_cmd.status.success(),
            "symlink --embed-recipe MUST be rejected via O_NOFOLLOW"
        );
        let sym_prov_stderr = String::from_utf8_lossy(&sym_prov_cmd.stderr);
        assert!(
            sym_prov_stderr.contains("E_NPKG_PACK_INVALID"),
            "unexpected symlink --embed-recipe stderr: {sym_prov_stderr}"
        );

        let cw_symlink = tmp.join("cw_symlink.json");
        std::os::unix::fs::symlink(&cw_path, &cw_symlink).expect("create cw symlink");
        let sym_cw_cmd = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
            .args(["pack-unpkg", "--input"])
            .arg(&elf_path)
            .arg("--metadata")
            .arg(&meta_path)
            .arg("--compact-witness")
            .arg(&cw_symlink)
            .arg("--output")
            .arg(tmp.join("sym_cw.unpkg"))
            .output()
            .expect("run pack-unpkg with symlink --compact-witness");
        assert!(
            !sym_cw_cmd.status.success(),
            "symlink --compact-witness MUST be rejected via O_NOFOLLOW"
        );
        let sym_cw_stderr = String::from_utf8_lossy(&sym_cw_cmd.stderr);
        assert!(
            sym_cw_stderr.contains("E_NPKG_PACK_INVALID"),
            "unexpected symlink --compact-witness stderr: {sym_cw_stderr}"
        );
    }

    // 6. Pure validator & CLI fail-closed cryptographic digest negative controls for recipe_provenance
    assert!(validate_recipe_provenance_json_for_pack(&[0xff, 0xfe]).is_err());
    assert!(validate_recipe_provenance_json_for_pack(b"[]").is_err());
    let mut bad_schema = prov_val.clone();
    bad_schema["schema"] = serde_json::json!("wrong-schema/v1");
    assert!(
        validate_recipe_provenance_json_for_pack(&serde_json::to_vec(&bad_schema).expect("j"))
            .is_err()
    );
    let mut bad_hex = prov_val.clone();
    bad_hex["provenance_blake3"] = serde_json::json!("AA".repeat(32)); // uppercase rejected
    assert!(
        validate_recipe_provenance_json_for_pack(&serde_json::to_vec(&bad_hex).expect("j"))
            .is_err()
    );
    let mut empty_slices = prov_val.clone();
    empty_slices["slice_recipes"] = serde_json::json!([]);
    assert!(
        validate_recipe_provenance_json_for_pack(&serde_json::to_vec(&empty_slices).expect("j"))
            .is_err()
    );
    let mut extra_field = prov_val.clone();
    extra_field["evil"] = serde_json::json!(true);
    assert!(
        validate_recipe_provenance_json_for_pack(&serde_json::to_vec(&extra_field).expect("j"))
            .is_err()
    );

    // 6a. 1-bit flipped `provenance_blake3` MUST fail closed at pack time!
    let mut flipped_prov = prov_val.clone();
    let orig_prov_hash = flipped_prov["provenance_blake3"]
        .as_str()
        .expect("prov hash")
        .to_string();
    flipped_prov["provenance_blake3"] = serde_json::json!(flip_one_hex_bit(&orig_prov_hash));
    let flipped_prov_bytes = serde_json::to_vec(&flipped_prov).expect("flipped prov bytes");
    let err = validate_recipe_provenance_json_for_pack(&flipped_prov_bytes)
        .expect_err("1-bit flipped provenance_blake3 MUST be rejected");
    assert!(
        err.to_string().contains("E_NPKG_RECIPE_DIGEST_MISMATCH"),
        "unexpected error: {err}"
    );
    let flipped_prov_path = tmp.join("flipped_prov.json");
    fs::write(&flipped_prov_path, &flipped_prov_bytes).expect("write flipped prov");
    let flipped_prov_cmd = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["pack-unpkg", "--input"])
        .arg(&elf_path)
        .arg("--metadata")
        .arg(&meta_path)
        .arg("--embed-recipe")
        .arg(&flipped_prov_path)
        .arg("--output")
        .arg(tmp.join("flipped_prov.unpkg"))
        .output()
        .expect("run pack-unpkg with flipped provenance_blake3");
    assert!(!flipped_prov_cmd.status.success());
    assert!(
        String::from_utf8_lossy(&flipped_prov_cmd.stderr)
            .contains("E_NPKG_RECIPE_DIGEST_MISMATCH"),
        "stderr: {}",
        String::from_utf8_lossy(&flipped_prov_cmd.stderr)
    );

    // 6b. 1-bit flipped nested `package_recipe.recipe_blake3` AND `slice_recipes[0].recipe.recipe_blake3`
    //     MUST fail closed at pack time!
    let mut flipped_pkg_recipe = prov_val.clone();
    let orig_pkg_recipe_hash = flipped_pkg_recipe["package_recipe"]["recipe_blake3"]
        .as_str()
        .expect("pkg recipe hash")
        .to_string();
    flipped_pkg_recipe["package_recipe"]["recipe_blake3"] =
        serde_json::json!(flip_one_hex_bit(&orig_pkg_recipe_hash));
    let err = validate_recipe_provenance_json_for_pack(
        &serde_json::to_vec(&flipped_pkg_recipe).expect("j"),
    )
    .expect_err("1-bit flipped package_recipe.recipe_blake3 MUST be rejected");
    assert!(
        err.to_string().contains("E_NPKG_RECIPE_DIGEST_MISMATCH")
            && err.to_string().contains("package_recipe.recipe_blake3"),
        "unexpected error: {err}"
    );

    let mut flipped_slice_recipe = prov_val.clone();
    let orig_slice_recipe_hash = flipped_slice_recipe["slice_recipes"][0]["recipe"]["recipe_blake3"]
        .as_str()
        .expect("slice recipe hash")
        .to_string();
    flipped_slice_recipe["slice_recipes"][0]["recipe"]["recipe_blake3"] =
        serde_json::json!(flip_one_hex_bit(&orig_slice_recipe_hash));
    let flipped_slice_recipe_bytes = serde_json::to_vec(&flipped_slice_recipe).expect("j");
    let err = validate_recipe_provenance_json_for_pack(&flipped_slice_recipe_bytes)
        .expect_err("1-bit flipped slice_recipes[0].recipe.recipe_blake3 MUST be rejected");
    assert!(
        err.to_string().contains("E_NPKG_RECIPE_DIGEST_MISMATCH")
            && err.to_string().contains("slice_recipes[0].recipe.recipe_blake3"),
        "unexpected error: {err}"
    );

    // 6c. Split-brain `slice_recipes[0].recipe.expected_contract_id != package_recipe.expected_contract_id`
    //     (even with validly recomputed nested `recipe_blake3` and `provenance_blake3`!) MUST fail closed!
    let contract_a = blake3::hash(b"contract-A").to_hex().to_string();
    let contract_b = blake3::hash(b"contract-B").to_hex().to_string();
    let slice_exec = blake3::hash(b"slice-exec").to_hex().to_string();
    let split_brain_prov = build_recipe_provenance_json(
        "x86_64-baseline",
        48,
        &contract_a,
        &contract_b,
        &slice_exec,
        &slice_exec,
    );
    let split_brain_bytes = serde_json::to_vec(&split_brain_prov).expect("split brain bytes");
    let err = validate_recipe_provenance_json_for_pack(&split_brain_bytes)
        .expect_err("split-brain slice expected_contract_id MUST be rejected");
    assert!(
        err.to_string().contains("E_NPKG_RECIPE_CONTRACT_MISMATCH"),
        "unexpected split-brain error: {err}"
    );
    let split_brain_path = tmp.join("split_brain_prov.json");
    fs::write(&split_brain_path, &split_brain_bytes).expect("write split brain prov");
    let split_brain_cmd = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["pack-unpkg", "--input"])
        .arg(&elf_path)
        .arg("--metadata")
        .arg(&meta_path)
        .arg("--embed-recipe")
        .arg(&split_brain_path)
        .arg("--output")
        .arg(tmp.join("split_brain.unpkg"))
        .output()
        .expect("run pack-unpkg with split-brain provenance");
    assert!(!split_brain_cmd.status.success());
    assert!(
        String::from_utf8_lossy(&split_brain_cmd.stderr)
            .contains("E_NPKG_RECIPE_CONTRACT_MISMATCH"),
        "stderr: {}",
        String::from_utf8_lossy(&split_brain_cmd.stderr)
    );

    // 6d. Unbound `slice_recipes[0].recipe.expected_output_blake3 != slice_exec_blake3`
    //     (even with validly recomputed digests!) MUST fail closed!
    let other_out = blake3::hash(b"different-slice-out").to_hex().to_string();
    let unbound_out_prov = build_recipe_provenance_json(
        "x86_64-baseline",
        48,
        &contract_a,
        &contract_a,
        &slice_exec,
        &other_out,
    );
    let err = validate_recipe_provenance_json_for_pack(
        &serde_json::to_vec(&unbound_out_prov).expect("unbound out bytes"),
    )
    .expect_err("unbound slice expected_output_blake3 MUST be rejected");
    assert!(
        err.to_string().contains("E_NPKG_RECIPE_SLICE_MISMATCH"),
        "unexpected unbound-output error: {err}"
    );

    // 7. Pure validator & CLI fail-closed negative controls for compact_witness
    assert!(validate_compact_witness_json_for_pack(&[0xff, 0xfe]).is_err());
    assert!(validate_compact_witness_json_for_pack(b"[]").is_err());
    let mut bad_cw = cw_val.clone();
    bad_cw["schema"] = serde_json::json!("wrong-witness/v1");
    assert!(
        validate_compact_witness_json_for_pack(&serde_json::to_vec(&bad_cw).expect("j")).is_err()
    );
    let mut forged_admission = cw_val.clone();
    forged_admission["trust_role"] = serde_json::json!("execution_admission");
    assert!(validate_compact_witness_json_for_pack(
        &serde_json::to_vec(&forged_admission).expect("j")
    )
    .is_err());
    let mut bad_ct = cw_val.clone();
    bad_ct["witness_kind"]["ct_checked_final_program"] = serde_json::json!(false);
    assert!(
        validate_compact_witness_json_for_pack(&serde_json::to_vec(&bad_ct).expect("j")).is_err()
    );
    // Size > 65_536 bytes MUST be rejected
    let oversized = vec![b' '; NPKG_MAX_COMPACT_WITNESS_BYTES + 1];
    assert!(validate_compact_witness_json_for_pack(&oversized).is_err());

    // 7a. 1-bit flipped `witness_blake3` on BOTH rewrite-trace AND chunked-castore compact witnesses
    //     MUST fail closed with `E_NPKG_WITNESS_DIGEST_MISMATCH`!
    let mut flipped_cw = cw_val;
    let orig_cw_hash = flipped_cw["witness_blake3"]
        .as_str()
        .expect("cw hash")
        .to_string();
    flipped_cw["witness_blake3"] = serde_json::json!(flip_one_hex_bit(&orig_cw_hash));
    let flipped_cw_bytes = serde_json::to_vec(&flipped_cw).expect("flipped cw bytes");
    let err = validate_compact_witness_json_for_pack(&flipped_cw_bytes)
        .expect_err("1-bit flipped rewrite witness_blake3 MUST be rejected");
    assert!(
        err.to_string().contains("E_NPKG_WITNESS_DIGEST_MISMATCH"),
        "unexpected error: {err}"
    );
    let flipped_cw_path = tmp.join("flipped_cw.json");
    fs::write(&flipped_cw_path, &flipped_cw_bytes).expect("write flipped cw");
    let flipped_cw_cmd = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["pack-unpkg", "--input"])
        .arg(&elf_path)
        .arg("--metadata")
        .arg(&meta_path)
        .arg("--compact-witness")
        .arg(&flipped_cw_path)
        .arg("--output")
        .arg(tmp.join("flipped_cw.unpkg"))
        .output()
        .expect("run pack-unpkg with flipped compact witness");
    assert!(!flipped_cw_cmd.status.success());
    assert!(
        String::from_utf8_lossy(&flipped_cw_cmd.stderr)
            .contains("E_NPKG_WITNESS_DIGEST_MISMATCH"),
        "stderr: {}",
        String::from_utf8_lossy(&flipped_cw_cmd.stderr)
    );

    let mut flipped_chunked_cw = chunked_cw_val;
    let orig_chunked_hash = flipped_chunked_cw["witness_blake3"]
        .as_str()
        .expect("chunked cw hash")
        .to_string();
    flipped_chunked_cw["witness_blake3"] = serde_json::json!(flip_one_hex_bit(&orig_chunked_hash));
    let err = validate_compact_witness_json_for_pack(
        &serde_json::to_vec(&flipped_chunked_cw).expect("flipped chunked cw bytes"),
    )
    .expect_err("1-bit flipped chunked witness_blake3 MUST be rejected");
    assert!(
        err.to_string().contains("E_NPKG_WITNESS_DIGEST_MISMATCH"),
        "unexpected error: {err}"
    );

    // CLI rejection of malformed recipe & malformed compact witness files
    let bad_prov_path = tmp.join("bad_prov.json");
    fs::write(&bad_prov_path, br#"{"schema":"wrong"}"#).expect("write bad prov");
    let bad_prov_cmd = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["pack-unpkg", "--input"])
        .arg(&elf_path)
        .arg("--metadata")
        .arg(&meta_path)
        .arg("--embed-recipe")
        .arg(&bad_prov_path)
        .arg("--output")
        .arg(tmp.join("bad_prov.unpkg"))
        .output()
        .expect("run bad prov");
    assert!(!bad_prov_cmd.status.success());

    let bad_cw_path = tmp.join("bad_cw.json");
    fs::write(&bad_cw_path, br#"{"schema":"noble-npkg-compact-witness/v1","witness_blake3":"short"}"#)
        .expect("write bad cw");
    let bad_cw_cmd = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["pack-unpkg", "--input"])
        .arg(&elf_path)
        .arg("--metadata")
        .arg(&meta_path)
        .arg("--compact-witness")
        .arg(&bad_cw_path)
        .arg("--output")
        .arg(tmp.join("bad_cw.unpkg"))
        .output()
        .expect("run bad cw");
    assert!(!bad_cw_cmd.status.success());

    let _ = fs::remove_dir_all(&tmp);
}
