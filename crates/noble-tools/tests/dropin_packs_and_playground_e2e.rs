#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_tools::stdlib_ffi_pack::{
    build_canonical_dropin_pack_suite, export_ffi_pack, verify_dropin_pack_suite_admitted,
    verify_dropin_pack_suite_with_out_of_band_pins, verify_ffi_pack, DropInPackSuite,
    FfiPackConfig, StdlibFfiKernelId, DROPIN_EVIDENCE_TIER_CODE_DIGEST_BOUND_ONLY,
    DROPIN_PACK_ADMISSION_REPORT_SCHEMA_V1, E_DROPIN_PACK_PIN_MISMATCH,
    E_FFI_PACK_DUPLICATE_KERNEL, E_FFI_PACK_FORGED_ADMISSION, E_FFI_PACK_INVALID_MANIFEST,
    E_FFI_PACK_SYMLINK_FORBIDDEN,
};
use noble_tools::wasm_playground::{
    cached_bytearray_ref_base_env, render_playground_html_page,
    replay_playground_wasm_bytearray_ref, run_playground_session, PlaygroundMemoryRegion,
    PlaygroundRequest, PlaygroundStage, PlaygroundZ3Status, E_PLAYGROUND_MEMORY_OVERLAP,
    PLAYGROUND_HONESTY_NOTE, PLAYGROUND_RESPONSE_SCHEMA_V1, PLAYGROUND_TIER_T2,
};
use noble_verify_core::lean_kernel_nostd::BYTEARRAY_REF_MAX_CIC_STEPS;
use noble_verify_core::pqc_lms::encode_hex;

static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Self {
        let pid = std::process::id();
        let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("noble-track-e-{label}-{pid}-{seq}"));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp test dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn walk_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let entries = fs::read_dir(dir).expect("read_dir");
    for entry in entries {
        let entry = entry.expect("dir entry");
        let p = entry.path();
        if p.is_dir() {
            walk_files(&p, out);
        } else {
            out.push(p);
        }
    }
}

#[test]
fn dropin_pack_suites_build_admit_and_reject_1bit_tamper() {
    for suite in DropInPackSuite::ALL {
        let tmp = TempDirGuard::new(suite.as_str());
        let built = build_canonical_dropin_pack_suite(suite, tmp.path()).unwrap_or_else(|e| {
            panic!(
                "build_canonical_dropin_pack_suite({}) failed: {e}",
                suite.as_str()
            )
        });

        assert_eq!(built.suite, suite);
        assert!(
            !built.execution_admitted,
            "producer build must pin execution_admitted=false"
        );
        assert!(built.npkg_path.is_file());
        assert!(built.admission_policy_path.is_file());
        assert!(built.pinned_spec_manifest_path.is_file());
        assert!(built.manifest_path.is_file());
        assert!(
            built.symbol_count >= 3,
            "suite {} should contain >=3 symbols",
            suite.as_str()
        );

        // Check C / Rust / Go / Bun (.bun.ts) bindings exist and contain ZERO .mjs / .sh / .py / PROT_EXEC.
        let slug = suite.as_str();
        let c_header = fs::read_to_string(tmp.path().join(format!("include/{slug}.h")))
            .expect("read C header");
        let rs_bind = fs::read_to_string(tmp.path().join(format!("bindings/{slug}.rs")))
            .expect("read Rust binding");
        let go_bind = fs::read_to_string(tmp.path().join(format!("bindings/{slug}.go")))
            .expect("read Go binding");
        let bun_bind = fs::read_to_string(tmp.path().join(format!("bindings/{slug}.bun.ts")))
            .expect("read Bun TS binding");
        assert!(c_header.contains("noble_npkg_open_admitted_v3"));
        assert!(rs_bind.contains("verify_npkg_v3_embed_admitted"));
        assert!(go_bind.contains("noble_npkg_open_admitted_v3"));
        assert!(bun_bind.contains("noble_npkg_open_admitted_v3"));

        let mut all_files = Vec::new();
        walk_files(tmp.path(), &mut all_files);
        for f in &all_files {
            let ext = f.extension().and_then(|s| s.to_str()).unwrap_or("");
            assert!(
                !matches!(ext, "mjs" | "sh" | "py"),
                "Gate 22 forbids .{ext} file in pack: {}",
                f.display()
            );
            if matches!(ext, "h" | "rs" | "go" | "ts" | "json") {
                let txt = fs::read_to_string(f).expect("read text artifact");
                assert!(
                    !txt.contains("PROT_EXEC"),
                    "Gate 17 forbids PROT_EXEC mention in emitted binding {}",
                    f.display()
                );
            }
        }

        // Copy pins and policy to an out-of-band consumer directory and verify with explicit base pin.
        let base_env = cached_bytearray_ref_base_env().expect("cached base env");
        let base_closure_hex = encode_hex(&base_env.checkpoint.closure_blake3());
        let oob_dir = TempDirGuard::new(&format!("{}-oob", suite.as_str()));
        let oob_pins = oob_dir.path().join("pinned-spec-manifest.json");
        let oob_policy = oob_dir.path().join("admission-policy.json");
        fs::copy(&built.pinned_spec_manifest_path, &oob_pins).expect("copy oob pins");
        fs::copy(&built.admission_policy_path, &oob_policy).expect("copy oob policy");

        let report = verify_dropin_pack_suite_with_out_of_band_pins(
            tmp.path(),
            &oob_pins,
            &oob_policy,
            &base_closure_hex,
        )
        .unwrap_or_else(|e| {
            panic!(
                "verify_dropin_pack_suite_with_out_of_band_pins({}) failed: {e}",
                suite.as_str()
            )
        });
        assert_eq!(report.schema(), DROPIN_PACK_ADMISSION_REPORT_SCHEMA_V1);
        assert_eq!(report.suite(), suite);
        assert!(
            !report.admitted(),
            "Eq c c pack MUST NOT mint admitted=true"
        );
        assert!(
            !report.spec_verified(),
            "Eq c c pack MUST NOT mint spec_verified=true"
        );
        assert!(report.integrity_bound());
        assert!(report.bytearray_ref_digest_bound());
        assert_eq!(
            report.evidence_tier(),
            DROPIN_EVIDENCE_TIER_CODE_DIGEST_BOUND_ONLY
        );
        assert!(!report.self_attested_in_bundle_only());
        assert!(report.code_bound());
        assert!(report.authenticated());
        assert!(!report.independent_kernel_verified());
        assert_eq!(report.replayed_symbol_count(), report.symbol_count());
        assert_eq!(report.bytearray_ref_verified_count(), report.symbol_count());
        assert!(
            report.max_bytearray_ref_cic_steps() > 0
                && report.max_bytearray_ref_cic_steps() < BYTEARRAY_REF_MAX_CIC_STEPS,
            "suite {} ByteArrayRef CIC steps {} must be in 1..{}",
            suite.as_str(),
            report.max_bytearray_ref_cic_steps(),
            BYTEARRAY_REF_MAX_CIC_STEPS
        );

        // Self-attested in-bundle wrapper must honestly flag self_attested_in_bundle_only=true,
        // authenticated=false, admitted=false, spec_verified=false!
        let in_bundle_report = verify_dropin_pack_suite_admitted(tmp.path()).unwrap_or_else(|e| {
            panic!(
                "verify_dropin_pack_suite_admitted({}) failed: {e}",
                suite.as_str()
            )
        });
        assert!(in_bundle_report.self_attested_in_bundle_only());
        assert!(!in_bundle_report.authenticated());
        assert!(!in_bundle_report.admitted());
        assert!(!in_bundle_report.spec_verified());
        assert!(in_bundle_report.integrity_bound());
        assert!(in_bundle_report.bytearray_ref_digest_bound());
        assert_eq!(
            in_bundle_report.evidence_tier(),
            DROPIN_EVIDENCE_TIER_CODE_DIGEST_BOUND_ONLY
        );

        // Out-of-band verifier MUST refuse in-bundle pin/policy paths!
        let err_in_bundle_oob = verify_dropin_pack_suite_with_out_of_band_pins(
            tmp.path(),
            &built.pinned_spec_manifest_path,
            &oob_policy,
            &base_closure_hex,
        )
        .expect_err("in-bundle oob_pins_path must be rejected fail-closed");
        assert_eq!(err_in_bundle_oob.code, E_DROPIN_PACK_PIN_MISMATCH);

        println!(
            "[Track E Pack] suite={} symbols={} isas={:?} max_bref_cic_steps={} bref_replay_us={} tier={} admitted={} spec_verified={}",
            suite.as_str(),
            report.symbol_count(),
            report.isa_profiles(),
            report.max_bytearray_ref_cic_steps(),
            report.bytearray_ref_replay_us(),
            report.evidence_tier(),
            report.admitted(),
            report.spec_verified()
        );

        // Optional live CLI cross-check with `noble-pack verify-bundle --bundle-dir <pack_dir>`.
        if let Some(noble_pack_bin) = env::var_os("NOBLE_PACK_BIN").filter(|v| !v.is_empty()) {
            // Unpinned drop-in pack MUST fail closed when --base-closure-blake3 is omitted!
            let out_unpinned = std::process::Command::new(&noble_pack_bin)
                .args(["verify-bundle", "--bundle-dir"])
                .arg(tmp.path())
                .env_remove("NOBLE_BASE_CLOSURE_BLAKE3")
                .output()
                .expect("run unpinned noble-pack verify-bundle");
            assert!(
                !out_unpinned.status.success(),
                "unpinned drop-in pack verify-bundle must fail closed"
            );

            // Pinned drop-in pack passes honestly with admitted=false spec_verified=false!
            let out = std::process::Command::new(&noble_pack_bin)
                .args(["verify-bundle", "--bundle-dir"])
                .arg(tmp.path())
                .args(["--base-closure-blake3", &base_closure_hex])
                .output()
                .expect("run noble-pack verify-bundle");
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                out.status.success(),
                "noble-pack verify-bundle failed for {}:\nstdout={stdout}\nstderr={stderr}",
                suite.as_str()
            );
            assert!(
                stdout.contains(
                    "admitted=false spec_verified=false evidence_tier=CODE_DIGEST_BOUND_ONLY"
                ),
                "noble-pack verify-bundle missing honest CODE_DIGEST_BOUND_ONLY verdict:\n{stdout}"
            );
            assert!(
                stdout.contains(&format!("bytearray_ref_verified={}", report.symbol_count())),
                "noble-pack verify-bundle missing bytearray_ref_verified count:\n{stdout}"
            );
        }

        // Negative control 1: 1-bit tamper in `.npkg` container MUST fail closed.
        let orig_npkg = fs::read(&built.npkg_path).expect("read orig npkg");
        let mut bad_npkg = orig_npkg.clone();
        let mid = bad_npkg.len() / 2;
        bad_npkg[mid] ^= 0x01;
        fs::write(&built.npkg_path, &bad_npkg).expect("write tampered npkg");
        let err_npkg = verify_dropin_pack_suite_with_out_of_band_pins(
            tmp.path(),
            &oob_pins,
            &oob_policy,
            &base_closure_hex,
        )
        .expect_err("1-bit tampered .npkg must fail verification");
        assert!(!err_npkg.code.is_empty());
        fs::write(&built.npkg_path, &orig_npkg).expect("restore orig npkg");

        // Negative control 2: 1-bit tamper in a ByteArrayRef `.nld1` file MUST fail closed.
        let bref_file = all_files
            .iter()
            .find(|p| p.extension().and_then(|s| s.to_str()) == Some("nld1"))
            .expect("pack must contain ByteArrayRef .nld1 proofs")
            .clone();
        let orig_bref = fs::read(&bref_file).expect("read orig nld1");
        let mut bad_bref = orig_bref.clone();
        let bmid = bad_bref.len() / 2;
        bad_bref[bmid] ^= 0x01;
        fs::write(&bref_file, &bad_bref).expect("write tampered nld1");
        let err_bref = verify_dropin_pack_suite_with_out_of_band_pins(
            tmp.path(),
            &oob_pins,
            &oob_policy,
            &base_closure_hex,
        )
        .expect_err("1-bit tampered ByteArrayRef .nld1 must fail verification");
        assert!(!err_bref.code.is_empty());
        fs::write(&bref_file, &orig_bref).expect("restore orig nld1");

        // Negative control 3: Forging execution_admitted=true in manifest.json MUST fail closed.
        let orig_manifest = fs::read_to_string(&built.manifest_path).expect("read manifest");
        let forged_manifest = orig_manifest.replace(
            "\"execution_admitted\": false",
            "\"execution_admitted\": true",
        );
        assert_ne!(forged_manifest, orig_manifest);
        fs::write(&built.manifest_path, &forged_manifest).expect("write forged manifest");
        let err_forged = verify_dropin_pack_suite_with_out_of_band_pins(
            tmp.path(),
            &oob_pins,
            &oob_policy,
            &base_closure_hex,
        )
        .expect_err("forged execution_admitted=true manifest must fail");
        assert_eq!(err_forged.code, E_FFI_PACK_FORGED_ADMISSION);
        fs::write(&built.manifest_path, &orig_manifest).expect("restore manifest");

        // Negative control 4: Mismatched expected_contract_id / expected_abi_id /
        // expected_proof_table_blake3 MUST fail closed!
        let orig_oob_pins = fs::read_to_string(&oob_pins).expect("read oob pins");
        let bad_digest = "0".repeat(64);
        for field in [
            "expected_contract_id",
            "expected_abi_id",
            "expected_proof_table_blake3",
        ] {
            let mut val: serde_json::Value =
                serde_json::from_str(&orig_oob_pins).expect("parse pins");
            val[field] = serde_json::Value::String(bad_digest.clone());
            fs::write(&oob_pins, serde_json::to_vec_pretty(&val).unwrap()).expect("write pins");
            let err_pin = verify_dropin_pack_suite_with_out_of_band_pins(
                tmp.path(),
                &oob_pins,
                &oob_policy,
                &base_closure_hex,
            )
            .expect_err(&format!("mismatched {field} must fail closed"));
            assert_eq!(err_pin.code, E_DROPIN_PACK_PIN_MISMATCH, "field={field}");
        }
        fs::write(&oob_pins, &orig_oob_pins).expect("restore oob pins");

        // Negative control 5: Duplicate (isa, sym) in pins/policy MUST fail closed!
        let mut dup_pins: serde_json::Value =
            serde_json::from_str(&orig_oob_pins).expect("parse pins");
        let first_sym = dup_pins["symbols"][0].clone();
        dup_pins["symbols"].as_array_mut().unwrap().push(first_sym);
        fs::write(&oob_pins, serde_json::to_vec_pretty(&dup_pins).unwrap())
            .expect("write dup pins");
        let err_dup = verify_dropin_pack_suite_with_out_of_band_pins(
            tmp.path(),
            &oob_pins,
            &oob_policy,
            &base_closure_hex,
        )
        .expect_err("duplicate (isa, sym) in pins must fail closed");
        assert_eq!(err_dup.code, E_FFI_PACK_DUPLICATE_KERNEL);
        fs::write(&oob_pins, &orig_oob_pins).expect("restore oob pins");

        // Negative control 6 (Audit1-M6): Universe level > 64 and ambiguous AST JSON keys MUST fail!
        let orig_oob_policy = fs::read_to_string(&oob_policy).expect("read oob policy");
        let mut bad_lvl_pol: serde_json::Value =
            serde_json::from_str(&orig_oob_policy).expect("parse policy");
        bad_lvl_pol["symbols"][0]["expected_statement"] = serde_json::json!({
            "const": "Foo",
            "levels": [65]
        });
        fs::write(
            &oob_policy,
            serde_json::to_vec_pretty(&bad_lvl_pol).unwrap(),
        )
        .expect("write bad level policy");
        let err_lvl = verify_dropin_pack_suite_with_out_of_band_pins(
            tmp.path(),
            &oob_pins,
            &oob_policy,
            &base_closure_hex,
        )
        .expect_err("universe level > 64 must fail closed");
        assert_eq!(err_lvl.code, E_FFI_PACK_INVALID_MANIFEST);

        let mut ambig_pol: serde_json::Value =
            serde_json::from_str(&orig_oob_policy).expect("parse policy");
        ambig_pol["symbols"][0]["expected_statement"] = serde_json::json!({
            "const": "Foo",
            "app": { "fn": { "const": "A" }, "arg": { "const": "B" } }
        });
        fs::write(&oob_policy, serde_json::to_vec_pretty(&ambig_pol).unwrap())
            .expect("write ambiguous policy");
        let err_ambig = verify_dropin_pack_suite_with_out_of_band_pins(
            tmp.path(),
            &oob_pins,
            &oob_policy,
            &base_closure_hex,
        )
        .expect_err("ambiguous multi-key AST JSON must fail closed");
        assert_eq!(err_ambig.code, E_FFI_PACK_INVALID_MANIFEST);
        fs::write(&oob_policy, &orig_oob_policy).expect("restore oob policy");
    }
}

#[test]
fn ffi_pack_elf64_dt_symtab_pf_x_and_symlink_negative_controls() {
    let tmp = TempDirGuard::new("ffi-elf-audit");
    let exported = export_ffi_pack(&FfiPackConfig {
        out_dir: tmp.path().to_path_buf(),
        kernels: vec![StdlibFfiKernelId::Blake3],
    })
    .expect("export blake3 ffi pack");
    assert_eq!(exported.manifest.kernels.len(), 1);

    let report = verify_ffi_pack(tmp.path()).expect("real ELF64 PF_X + DT_SYMTAB check must pass");
    assert!(report.integrity_verified());
    assert!(!report.admitted());
    assert!(!report.independent_kernel_verified());
    assert_eq!(report.kernel_count(), 1);

    // Symlink target rejection (Audit1-M1)
    #[cfg(unix)]
    {
        let sym_tmp = TempDirGuard::new("ffi-symlink");
        let real_dir = sym_tmp.path().join("real");
        let link_dir = sym_tmp.path().join("link");
        fs::create_dir_all(&real_dir).expect("mkdir real");
        std::os::unix::fs::symlink(&real_dir, &link_dir).expect("create symlink");
        let err_sym = export_ffi_pack(&FfiPackConfig {
            out_dir: link_dir,
            kernels: vec![StdlibFfiKernelId::Blake3],
        })
        .expect_err("export_ffi_pack into symlink directory must fail closed");
        assert_eq!(err_sym.code, E_FFI_PACK_SYMLINK_FORBIDDEN);
    }
}

#[test]
fn wasm_playground_nsrc_scalar_packed_wire_and_ct_tag_parity_plus_bytearray_ref() {
    // 1. Scalar .nsrc kernel
    let scalar_src = r#"
fn mix_u64(a: u64, b: u64) -> i64 {
    let x = a ^ b;
    let y = x + 41;
    let z = y & 0xFFFF;
    return z;
}
"#;
    let req = PlaygroundRequest::from_nsrc(scalar_src, vec![0x1234, 0x00FF]);
    let resp = run_playground_session(&req).expect("scalar .nsrc playground run");
    assert_eq!(resp.schema(), PLAYGROUND_RESPONSE_SCHEMA_V1);
    assert_eq!(resp.fn_name(), "mix_u64");
    assert_eq!(resp.return_value(), ((0x1234u64 ^ 0x00FFu64) + 41) & 0xFFFF);
    assert_eq!(resp.flat_eval_return_value(), resp.return_value());
    assert!(resp.parity_ok());
    assert!(resp.bytearray_ref_verified());
    assert!(resp.cic_steps() > 0 && resp.cic_steps() < BYTEARRAY_REF_MAX_CIC_STEPS);
    assert_eq!(resp.tier(), PLAYGROUND_TIER_T2);
    assert!(!resp.execution_admitted());
    assert!(!resp.independent_kernel_verified());
    assert!(resp.merkle_blake3().is_some());
    assert_eq!(resp.wasm_bytes_len(), resp.wasm_bytes().len());
    assert!(resp.wasm_bytes().starts_with(b"\0asm"));

    // 2. Packed big-endian wire struct .nsrc kernel with writable output region
    let wire_src = r#"
#[repr(packed)]
struct Frame {
    magic: u32be,
    len: u16be,
    flags: u16be,
}

@pre readable_const(rx, 16)
@pre writable_const(tx, 16)
fn parse_and_reply_frame(rx: &[u8], tx: &mut [u8]) -> i64 {
    let hdr = Frame::view(rx, 0);
    let mut out = Frame::view_mut(tx, 0);
    let magic = hdr.magic;
    let len = hdr.len;
    let flags = hdr.flags;
    let mut status = 0;
    if magic == 0x4E4F424C {
        let new_flags = flags | 1;
        out.magic = magic;
        out.len = len;
        out.flags = new_flags;
        status = len;
    } else {
        status = 9999;
    }
    return status;
}
"#;
    let mut rx_buf = vec![0u8; 16];
    rx_buf[0..4].copy_from_slice(&0x4E4F424Cu32.to_be_bytes());
    rx_buf[4..6].copy_from_slice(&128u16.to_be_bytes());
    rx_buf[6..8].copy_from_slice(&0x0002u16.to_be_bytes());
    let wire_req = PlaygroundRequest::from_nsrc(wire_src, vec![0x1000, 0x2000])
        .with_memory_regions(vec![
            PlaygroundMemoryRegion::read_only(0x1000, rx_buf),
            PlaygroundMemoryRegion::writable(0x2000, vec![0u8; 16]),
        ]);
    let wire_resp = run_playground_session(&wire_req).expect("packed wire struct playground run");
    assert_eq!(wire_resp.packed_struct_count(), 1);
    assert_eq!(wire_resp.return_value(), 128);
    assert_eq!(wire_resp.flat_eval_return_value(), 128);
    assert!(wire_resp.parity_ok());
    assert!(wire_resp.bytearray_ref_verified());
    assert!(wire_resp.cic_steps() < BYTEARRAY_REF_MAX_CIC_STEPS);
    assert!(!wire_resp.execution_admitted());

    // 3. RFC 8439 constant-time tag verify (.nsrc with @invariant) — match & 1-bit mismatch
    let ct_src = r#"
@pre readable_const(expected, 16)
@pre readable_const(actual, 16)
fn rfc8439_ct_tag_verify(expected: &[u8], actual: &[u8]) -> i64 {
    let mut diff = 0;
    @invariant(i <= 16)
    for i in 0..16 {
        let a = expected[i];
        let b = actual[i];
        let x = a ^ b;
        diff = diff | x;
    }
    let ok = diff == 0;
    return ok;
}
"#;
    let tag: Vec<u8> = (0u8..16u8)
        .map(|i| i.wrapping_mul(13).wrapping_add(5))
        .collect();
    let mut bad_tag = tag.clone();
    bad_tag[7] ^= 0x10;

    let ct_ok = run_playground_session(
        &PlaygroundRequest::from_nsrc(ct_src, vec![0x1000, 0x2000]).with_memory_regions(vec![
            PlaygroundMemoryRegion::read_only(0x1000, tag.clone()),
            PlaygroundMemoryRegion::read_only(0x2000, tag.clone()),
        ]),
    )
    .expect("CT verify match");
    assert_eq!(ct_ok.loop_invariant_count(), 1);
    assert_eq!(ct_ok.return_value(), 1);
    assert!(ct_ok.parity_ok());
    assert!(ct_ok.cic_steps() < BYTEARRAY_REF_MAX_CIC_STEPS);

    let ct_bad = run_playground_session(
        &PlaygroundRequest::from_nsrc(ct_src, vec![0x1000, 0x2000]).with_memory_regions(vec![
            PlaygroundMemoryRegion::read_only(0x1000, tag),
            PlaygroundMemoryRegion::read_only(0x2000, bad_tag),
        ]),
    )
    .expect("CT verify mismatch");
    assert_eq!(ct_bad.return_value(), 0);
    assert!(ct_bad.parity_ok());
    assert!(ct_bad.cic_steps() < BYTEARRAY_REF_MAX_CIC_STEPS);

    println!(
        "[Track E Playground] scalar_cic={} wire_cic={} ct_cic={} ct_wasm_bytes={} ct_wasm_steps={}",
        resp.cic_steps(),
        wire_resp.cic_steps(),
        ct_ok.cic_steps(),
        ct_ok.wasm_bytes_len(),
        ct_ok.wasm_steps_executed()
    );
}

#[test]
fn wasm_playground_live_z3_counterexample_and_unsat() {
    let buggy_nssa = r#"
@ensures ret > %x
fn add_one(%x: u64) -> u64 {
  %c1 = const 1
  %r = i64.add %x, %c1
  ret %r
}
"#;
    let buggy_resp = run_playground_session(
        &PlaygroundRequest::from_nssa(buggy_nssa, vec![41]).with_z3_check(true),
    )
    .expect("buggy annotated .nssa playground run");
    assert_eq!(buggy_resp.return_value(), 42);
    assert!(buggy_resp.parity_ok());
    assert!(buggy_resp.cic_steps() < BYTEARRAY_REF_MAX_CIC_STEPS);
    assert!(!buggy_resp.execution_admitted());
    match buggy_resp.z3_status() {
        PlaygroundZ3Status::Counterexample {
            bindings,
            failing_clause,
        } => {
            assert_eq!(bindings.get("%x").copied(), Some(u64::MAX));
            assert!(failing_clause.contains("ret > %x"));
        }
        PlaygroundZ3Status::SolverUnavailable { searched } => {
            panic!(
                "expected live Z3 binary (searched: {searched}; pass VERUS_Z3_PATH or z3 on PATH)"
            );
        }
        other => panic!("expected Z3 Counterexample for wraparound bug, got {other:?}"),
    }

    let fixed_nssa = r#"
@requires %x < 0xffffffffffffffff
@ensures ret > %x
@ensures ret == %x + 1
fn add_one(%x: u64) -> u64 {
  %c1 = const 1
  %r = i64.add %x, %c1
  ret %r
}
"#;
    let fixed_resp = run_playground_session(
        &PlaygroundRequest::from_nssa(fixed_nssa, vec![41]).with_z3_check(true),
    )
    .expect("fixed annotated .nssa playground run");
    assert_eq!(fixed_resp.return_value(), 42);
    assert!(fixed_resp.parity_ok());
    assert!(fixed_resp.cic_steps() < BYTEARRAY_REF_MAX_CIC_STEPS);
    match fixed_resp.z3_status() {
        PlaygroundZ3Status::UnsatHintOnly { checked_clauses } => {
            assert_eq!(*checked_clauses, 2);
        }
        other => panic!("expected Z3 UnsatHintOnly, got {other:?}"),
    }
}

#[test]
fn wasm_playground_negative_controls_and_self_contained_html() {
    // 1. Syntax error in .nsrc reports exact (line, col).
    let syntax_err = run_playground_session(&PlaygroundRequest::from_nsrc(
        "fn broken(x: u64) -> i64 {\n  let y = ;\n  return x;\n}\n",
        vec![1],
    ))
    .expect_err("syntax error must fail closed");
    assert_eq!(syntax_err.stage, PlaygroundStage::ParseNsrc);
    assert!(syntax_err.line.is_some());
    assert!(syntax_err.col.is_some());

    // 2. Frozen parent access inside split_mut reports E_STRUCTURED_PARENT_FROZEN with (line, col).
    let frozen_src = concat!(
        "@pre writable_const(buf, 16)\n",
        "fn bad(buf: &mut [u8]) -> i64 {\n",
        "    split_mut(buf, 8) { |l, r| buf[0] = 1; }\n",
        "    return 0;\n",
        "}\n",
    );
    let frozen_err = run_playground_session(&PlaygroundRequest::from_nsrc(frozen_src, vec![0]))
        .expect_err("frozen parent access must fail closed");
    assert_eq!(frozen_err.stage, PlaygroundStage::ParseNsrc);
    assert_eq!(frozen_err.code, "E_STRUCTURED_PARENT_FROZEN");
    assert_eq!(frozen_err.line, Some(3));
    assert!(frozen_err.col.is_some());

    // 3. 1-bit tampered wasm bytes rejected fail-closed by ByteArrayRef NoStdLeanKernel replay.
    let ok_resp = run_playground_session(&PlaygroundRequest::from_nsrc(
        "fn inc(x: u64) -> i64 { let r = x + 1; return r; }\n",
        vec![10],
    ))
    .expect("valid inc playground run");
    let mut tampered_wasm = ok_resp.wasm_bytes().to_vec();
    let idx = tampered_wasm.len() / 2;
    tampered_wasm[idx] ^= 0x01;
    let base = cached_bytearray_ref_base_env().expect("cached base env");
    let mut mc = [0u8; 32];
    let mc_hex = ok_resp.meaning_closure_blake3().as_bytes();
    assert_eq!(mc_hex.len(), 64);
    for (slot, pair) in mc.iter_mut().zip(mc_hex.chunks_exact(2)) {
        let s = std::str::from_utf8(pair).expect("hex utf8");
        *slot = u8::from_str_radix(s, 16).expect("hex byte");
    }
    let replay_err = replay_playground_wasm_bytearray_ref(
        &base.checkpoint,
        ok_resp.nld1_bytes(),
        &tampered_wasm,
        mc,
    )
    .expect_err("1-bit tampered wasm bytes must fail ByteArrayRef replay");
    assert_eq!(replay_err.stage, PlaygroundStage::ByteArrayRefReplay);

    // 4. Overlapping memory_regions MUST fail closed with E_PLAYGROUND_MEMORY_OVERLAP (Audit1-M4).
    let overlap_err = run_playground_session(
        &PlaygroundRequest::from_nsrc("fn noop(a: u64) -> i64 { return a; }\n", vec![0])
            .with_memory_regions(vec![
                PlaygroundMemoryRegion::read_only(0x1000, vec![1u8; 16]),
                PlaygroundMemoryRegion::writable(0x1008, vec![2u8; 16]),
            ]),
    )
    .expect_err("overlapping memory_regions must fail closed");
    assert_eq!(overlap_err.code, E_PLAYGROUND_MEMORY_OVERLAP);
    assert_eq!(overlap_err.stage, PlaygroundStage::WasmInterp);

    // 5. Self-contained HTML page & honesty note have zero external .mjs files and honest
    //    digest-binding-only disclaimers (not semantic refinement).
    assert!(PLAYGROUND_HONESTY_NOTE.contains("digest-binding"));
    assert!(PLAYGROUND_HONESTY_NOTE.contains("NOT semantic refinement"));
    let html = render_playground_html_page();
    assert!(html.starts_with("<!DOCTYPE html>"));
    assert!(html.contains("/api/playground/run"));
    assert!(html.contains(PLAYGROUND_TIER_T2));
    assert!(html.contains("execution_admitted"));
    assert!(html.contains("digest-binding ONLY"));
    assert!(!html.contains(".mjs"));
}
