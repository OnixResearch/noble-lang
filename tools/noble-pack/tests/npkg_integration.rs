#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_pack::elf::find_elf64_symtab_symbol;
use noble_pack::format::{
    pack_npkg, parse_and_verify_npkg_integrity, NpkgError, NpkgMetadata, NpkgMetadataSymbol,
    PackInputs, NPKG_HEADER_HASH_COVERED, NPKG_PAGE_SIZE,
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
                artifact_blake3: Some("11".repeat(32)),
                nssa_source: Some("kernels/demo_a.nssa".to_string()),
                lean_proof: Some("verification/DemoProof.lean".to_string()),
                lean_def: Some("demoAChunks".to_string()),
            },
            NpkgMetadataSymbol {
                name: "demo_fn_b".to_string(),
                vaddr: Some(4112),
                exec_offset: None,
                size_bytes: 32,
                stack_bound_bytes: 64,
                isa_required: "x86_64+avx2".to_string(),
                artifact_blake3: Some("22".repeat(32)),
                nssa_source: Some("kernels/demo_b.nssa".to_string()),
                lean_proof: Some("verification/DemoProof.lean".to_string()),
                lean_def: Some("demoBChunks".to_string()),
            },
        ],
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
    assert_eq!(parse_and_verify_npkg_integrity(&bad_magic), Err(NpkgError::BadMagic));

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
    let elf = build_synthetic_elf64_so(&vec![0x90u8; 64]);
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
        },
    )
    .expect("verify container-only");
    assert_eq!(report.status, "container_integrity_verified_only");
    assert!(report.container_integrity_verified);
    assert!(!report.witness_checked);
    assert!(!report.live_replayed);
    assert!(!report.independent_kernel_verified);
}

fn find_in_path(bin: &str) -> Option<PathBuf> {
    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        let cand = dir.join(bin);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

fn compiler_supports_dlfcn(cc: &Path, probe_dir: &Path) -> bool {
    let probe_c = probe_dir.join("probe_dlfcn.c");
    let probe_out = probe_dir.join("probe_dlfcn.bin");
    if fs::write(&probe_c, "#include <dlfcn.h>\nint main(void) { return 0; }\n").is_err() {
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

#[test]
fn test_live_noble_exec_bench_parity_and_tamper_controls() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .expect("repo root")
        .to_path_buf();
    let build_so = repo_root.join("tools/noble-crypto-so/build-so.mjs");
    assert!(build_so.is_file(), "expected {}", build_so.display());

    let Some(bun_bin) = find_in_path("bun") else {
        panic!("bun not found in PATH for live noble_exec_bench integration test");
    };
    let tmp = unique_temp_dir("live-bench");
    let Some(cc_bin) = find_working_c_compiler(&tmp) else {
        panic!("working C compiler with dlfcn.h not found in PATH for live noble_exec_bench test");
    };

    // 1. Build live 9-kernel libnoble_crypto.so + noble-crypto-manifest.json
    let so_build = Command::new(&bun_bin)
        .env("NOBLE_PACK_BIN", env!("CARGO_BIN_EXE_noble-pack"))
        .arg(&build_so)
        .arg("--out-dir")
        .arg(&tmp)
        .output()
        .expect("run build-so.mjs");
    assert!(
        so_build.status.success(),
        "build-so.mjs failed: {}",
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
    assert_eq!(crypto_verified.symbols().len(), 13);
    assert_eq!(crypto_verified.header().exec_text_len, 12540);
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
            "-O2",
            "-fPIC",
            "-nostdlib",
            "-static",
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
    let (sym_va, sym_sz) =
        find_elf64_symtab_symbol(&tiny_bytes, "noble_tiny_compute").expect("find noble_tiny_compute");
    let tiny_meta = NpkgMetadata {
        schema: "npkg-metadata/v1".to_string(),
        package_name: "tiny_compute.elf".to_string(),
        git_commit: None,
        verification_tier: "T1_NATIVE_BYTES".to_string(),
        isa_required: "x86_64".to_string(),
        spec_id: "11".repeat(32),
        contract_id: "22".repeat(32),
        abi_id: "33".repeat(32),
        text_vaddr: None,
        max_stack_bound_bytes: Some(16),
        symbols: vec![NpkgMetadataSymbol {
            name: "noble_tiny_compute".to_string(),
            vaddr: Some(sym_va),
            exec_offset: None,
            size_bytes: u32::try_from(sym_sz).expect("sym_sz u32"),
            stack_bound_bytes: 16,
            isa_required: "x86_64".to_string(),
            artifact_blake3: None,
            nssa_source: None,
            lean_proof: None,
            lean_def: None,
        }],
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
    assert_eq!(report["equivalence_verified"]["chacha20_rfc8439_bit_exact"], true);
    assert_eq!(report["equivalence_verified"]["keccak_sha3_512_fips202_bit_exact"], true);
    assert_eq!(report["equivalence_verified"]["tiny_compute_3way_exact"], true);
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
    let build_so = repo_root.join("tools/noble-crypto-so/build-so.mjs");
    let Some(bun_bin) = find_in_path("bun") else {
        panic!("bun not found in PATH");
    };
    let tmp = unique_temp_dir("npkg-h-c99");
    let Some(cc_bin) = find_working_c_compiler(&tmp) else {
        panic!("working C compiler not found in PATH");
    };

    // Build libnoble_crypto.so + manifest
    let so_build = Command::new(&bun_bin)
        .env("NOBLE_PACK_BIN", env!("CARGO_BIN_EXE_noble-pack"))
        .arg(&build_so)
        .arg("--out-dir")
        .arg(&tmp)
        .output()
        .expect("run build-so.mjs");
    assert!(
        so_build.status.success(),
        "build-so.mjs failed: {}",
        String::from_utf8_lossy(&so_build.stderr)
    );

    // Pack via CLI using --input / --output / --witness / --approval
    let witness_path = tmp.join("witness.json");
    let approval_path = tmp.join("approval.json");
    fs::write(&witness_path, br#"{"schema":"noble-symbol-receipt-bundle/v1","demo":true}"#)
        .expect("write witness");
    fs::write(&approval_path, br#"{"schema":"noble-lms-boundary-package-envelope/v1","demo":true}"#)
        .expect("write approval");
    let packed_path = tmp.join("libnoble_crypto_full.npkg");

    let pack_out = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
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
        .expect("run noble-pack pack");
    assert!(
        pack_out.status.success(),
        "noble-pack pack failed: {}",
        String::from_utf8_lossy(&pack_out.stderr)
    );
    let pack_json: serde_json::Value =
        serde_json::from_slice(&pack_out.stdout).expect("parse pack output JSON");
    assert_eq!(pack_json["symbol_count"], 13);
    assert!(pack_json["witness_len"].as_u64().unwrap_or(0) > 0);
    assert!(pack_json["approval_len"].as_u64().unwrap_or(0) > 0);
    assert_eq!(
        pack_json["npkg_blake3"].as_str(),
        Some(
            blake3::hash(&fs::read(&packed_path).expect("read packed"))
                .to_hex()
                .as_str()
        )
    );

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
    assert_eq!(smoke_json["chacha20_kat_exact"], true);
    assert_eq!(smoke_json["tamper_rejected_before_mmap"], true);

    let _ = fs::remove_dir_all(&tmp);
}
