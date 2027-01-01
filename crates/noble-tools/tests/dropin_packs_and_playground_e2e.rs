#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_tools::native_refine_cli::NOBLE_LEAN_OLEAN_DIR_ENV;
use noble_tools::stdlib_ffi_pack::{
    build_behavioral_spec_verified_dropin_pack, build_canonical_dropin_pack_suite, export_ffi_pack,
    resolve_canonical_dropin_olean_dir, verify_behavioral_dropin_pack_with_out_of_band_policy,
    verify_canonical_dropin_packs_source_pin, verify_dropin_pack_suite_admitted,
    verify_dropin_pack_suite_with_out_of_band_pins, verify_ffi_pack, DropInPackSuite,
    FfiPackConfig, StdlibFfiKernelId, CANONICAL_DROPIN_SOURCE_PIN_REPORT_SCHEMA,
    DROPIN_EVIDENCE_TIER_CODE_DIGEST_BOUND_ONLY,
    DROPIN_EVIDENCE_TIER_SPEC_VERIFIED_BEHAVIORAL_CANONICAL_ISA,
    DROPIN_PACK_ADMISSION_REPORT_SCHEMA_V1, E_DROPIN_PACK_ADMISSION_FAILED,
    E_DROPIN_PACK_PIN_MISMATCH, E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN, E_FFI_PACK_DUPLICATE_KERNEL,
    E_FFI_PACK_FORGED_ADMISSION, E_FFI_PACK_INVALID_MANIFEST, E_FFI_PACK_SYMLINK_FORBIDDEN,
    NOBLE_CANONICAL_DROPIN_OLEAN_DIR_ENV, PINNED_CANONICAL_DROPIN_PACKS_MEANING_BLAKE3,
    PINNED_CANONICAL_DROPIN_PACKS_SOURCE_BLAKE3,
};
use noble_tools::wasm_playground::{
    cached_bytearray_ref_base_env, render_playground_html_page,
    replay_playground_wasm_bytearray_ref, run_playground_session, PlaygroundMemoryRegion,
    PlaygroundRequest, PlaygroundStage, PlaygroundZ3Status, E_PLAYGROUND_MEMORY_OVERLAP,
    PLAYGROUND_HONESTY_NOTE, PLAYGROUND_RESPONSE_SCHEMA_V1, PLAYGROUND_TIER_T2,
};
use noble_verify_core::lean_kernel_nostd::BYTEARRAY_REF_MAX_CIC_STEPS;
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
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
        assert!(c_header.contains("noble_npkg_open_integrity_v3"));
        assert!(!c_header.contains("noble_npkg_open_admitted_v3"));
        assert!(rs_bind.contains("verify_npkg_v3_and_admit_integrity_only"));
        assert!(rs_bind.contains("noble_npkg_open_integrity_v3"));
        assert!(go_bind.contains("noble_npkg_open_integrity_v3"));
        assert!(bun_bind.contains("noble_npkg_open_integrity_v3"));

        let mut all_files = Vec::new();
        walk_files(tmp.path(), &mut all_files);
        for f in &all_files {
            let ext = f.extension().and_then(|s| s.to_str()).unwrap_or("");
            assert!(
                !matches!(ext, "mjs" | "sh" | "py"),
                "Gate 22 forbids .{ext} file in pack: {}",
                f.display()
            );
            assert_ne!(
                ext,
                "nld1",
                "single-payload ByteArrayRef pack must not emit duplicate sidecar .nld1 file: {}",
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
        let policy_doc: serde_json::Value = serde_json::from_slice(
            &fs::read(&built.admission_policy_path).expect("read admission policy"),
        )
        .expect("parse admission policy");
        for sym in policy_doc["symbols"].as_array().expect("policy symbols") {
            assert_eq!(sym["code_layout"], "blake3_bytearray_ref");
            assert!(
                sym.get("bytearray_ref").is_none(),
                "single-payload ByteArrayRef policy must not carry duplicate sidecar block"
            );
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
        assert_eq!(
            report.max_bytearray_ref_cic_steps(),
            148,
            "suite {} single-payload ByteArrayRef CIC steps must be exactly 148 (< {})",
            suite.as_str(),
            BYTEARRAY_REF_MAX_CIC_STEPS
        );

        // Digest-bound Eq c c pack MUST be rejected from SPEC_VERIFIED_BEHAVIORAL_EXT6!
        let err_digest_as_beh = verify_behavioral_dropin_pack_with_out_of_band_policy(
            tmp.path(),
            &oob_pins,
            &oob_policy,
            &base_closure_hex,
            Some(&base_env.checkpoint),
        )
        .expect_err("digest-bound Eq c c pack MUST NOT earn SPEC_VERIFIED_BEHAVIORAL_EXT6");
        assert_eq!(err_digest_as_beh.code, E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN);

        // Audit #2B P3-6.3: Omitting `base_closure_blake3` in `admission-policy.json` MUST fail closed!
        let orig_oob_pol_str = fs::read_to_string(&oob_policy).expect("read oob policy");
        let mut missing_base_pol: serde_json::Value =
            serde_json::from_str(&orig_oob_pol_str).expect("parse oob policy");
        missing_base_pol
            .as_object_mut()
            .expect("policy obj")
            .remove("base_closure_blake3");
        fs::write(
            &oob_policy,
            serde_json::to_vec_pretty(&missing_base_pol).unwrap(),
        )
        .expect("write policy missing base_closure_blake3");
        let err_missing_base = verify_dropin_pack_suite_with_out_of_band_pins(
            tmp.path(),
            &oob_pins,
            &oob_policy,
            &base_closure_hex,
        )
        .expect_err("admission-policy missing base_closure_blake3 MUST fail closed");
        assert_eq!(err_missing_base.code, E_FFI_PACK_INVALID_MANIFEST);
        fs::write(&oob_policy, &orig_oob_pol_str).expect("restore oob policy");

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
                stdout.contains(&format!("symbols={}", report.symbol_count())),
                "noble-pack verify-bundle missing symbols count:\n{stdout}"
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

        // Negative control 2: 1-bit tamper in embedded NPTB proof region of `.npkg` MUST fail closed.
        let mut bad_nptb = orig_npkg.clone();
        let nptb_idx = bad_nptb.len().saturating_sub(32);
        bad_nptb[nptb_idx] ^= 0x01;
        fs::write(&built.npkg_path, &bad_nptb).expect("write NPTB-tampered npkg");
        let err_bref = verify_dropin_pack_suite_with_out_of_band_pins(
            tmp.path(),
            &oob_pins,
            &oob_policy,
            &base_closure_hex,
        )
        .expect_err("1-bit tampered embedded NPTB ByteArrayRef proof must fail verification");
        assert!(!err_bref.code.is_empty());
        fs::write(&built.npkg_path, &orig_npkg).expect("restore orig npkg");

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

fn resolve_canonical_dropin_test_olean_dir() -> PathBuf {
    if let Some(p) = resolve_canonical_dropin_olean_dir(None) {
        return p;
    }
    panic!(
        "NobleCanonicalDropInPacks.olean required for behavioral drop-in pack E2E \
         (set {NOBLE_CANONICAL_DROPIN_OLEAN_DIR_ENV} or {NOBLE_LEAN_OLEAN_DIR_ENV})"
    );
}

fn rust_ref_canonical_dropin_spec(symbol: &str, a0: u64, a1: u64, a2: u64, a3: u64) -> u64 {
    match symbol {
        // Suite 1: noble-crypto
        "noble_blake3_g_mix_step" => {
            let x = ((a2 ^ a0.wrapping_add(a1).wrapping_add(a3)) & 0xffff_ffff) as u32;
            u64::from(x.rotate_right(16))
        }
        "noble_chacha20_qr_mix" => {
            let d0 = ((a3 ^ a0.wrapping_add(a1)) & 0xffff_ffff) as u32;
            let d1 = u64::from(d0.rotate_left(16));
            let b0 = ((a1 ^ a2.wrapping_add(d1)) & 0xffff_ffff) as u32;
            u64::from(b0.rotate_left(12))
        }
        "noble_fnv1a_step_u64" => (a0 ^ (a1 & 0xff)).wrapping_mul(0x0000_0100_0000_01b3),
        "noble_ct_eq_mask_u64" => {
            if a0 == a1 {
                u64::MAX
            } else {
                0
            }
        }
        "noble_poly1305_clamp_r" => {
            if a1 == 0 {
                a0 & 0x0fff_fffc_0fff_ffff
            } else {
                a0 & 0x0fff_fffc_0fff_fffc
            }
        }
        // Suite 2: noble-parse
        "noble_http1_crlf_tag" => u64::from((a0 & 0xffff) == 0x0a0d),
        "noble_http1_is_tchar_mask" => {
            let b = (a0 & 0xff) as u8;
            let ok = b.is_ascii_alphanumeric()
                || matches!(
                    b,
                    b'!' | b'#'
                        | b'$'
                        | b'%'
                        | b'&'
                        | b'\''
                        | b'*'
                        | b'+'
                        | b'-'
                        | b'.'
                        | b'^'
                        | b'_'
                        | b'`'
                        | b'|'
                        | b'~'
                );
            u64::from(ok)
        }
        "noble_dns_label_header_check" => {
            let b = a0 & 0xff;
            if b == 0 {
                0
            } else if b <= 63 {
                1
            } else if (b & 0xc0) == 0xc0 {
                2
            } else {
                3
            }
        }
        "noble_utf8_is_ascii_word" => u64::from((a0 & 0x8080_8080_8080_8080) == 0),
        "noble_resp2_prefix_classify" => match (a0 & 0xff) as u8 {
            b'+' => 1,
            b'-' => 2,
            b':' => 3,
            b'$' => 4,
            b'*' => 5,
            _ => 0,
        },
        // Suite 3: noble-db-kernels
        "noble_varint_u64_class" => {
            let b = a0 & 0xff;
            let cont = u64::from((b & 0x80) != 0);
            (cont << 8) | (b & 0x7f)
        }
        "noble_adler32_word_mix" => {
            let s1 = a0.wrapping_add(a2 & 0xff) & 0xffff_ffff;
            let s2 = a1.wrapping_add(s1) & 0xffff_ffff;
            (s2 << 32) | s1
        }
        "noble_btree_key_cmp_u64" => match a0.cmp(&a1) {
            std::cmp::Ordering::Less => u64::MAX,
            std::cmp::Ordering::Equal => 0,
            std::cmp::Ordering::Greater => 1,
        },
        "noble_crc32_xor_mix_u64" => {
            let x = (a0 ^ a1) & 0xffff_ffff;
            let mask = 0u64.wrapping_sub(x & 1);
            (x >> 1) ^ (mask & 0x82f6_3b78)
        }
        "noble_page_slot_bounds_ok" => u64::from(a0 <= a2 && a1 <= (a2 - a0)),
        other => panic!("unexpected canonical drop-in symbol `{other}`"),
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn exec_admitted_x86_64_4arg_silicon(
    work_dir: &Path,
    tag: &str,
    admitted_code: &[u8],
    vectors: &[(u64, u64, u64, u64)],
) -> Vec<u64> {
    use std::os::unix::fs::PermissionsExt;

    const EHDR_LEN: usize = 64;
    const PHENT_LEN: usize = 56;
    const PH_COUNT: usize = 4;
    const ENTRY_OFF: usize = 0x1000;
    const VADDR_CODE: u64 = 0x0040_0000;

    fn align_up(v: usize, a: usize) -> usize {
        (v + (a - 1)) & !(a - 1)
    }

    let n = vectors.len() as u64;
    let out_seg_len = vectors.len() * 16;
    let in_seg_len = vectors.len() * 32;

    // Build pure-register x86-64 harness stub:
    //   r12 = in_ptr, r13 = out_ptr, r14 = count,
    //   rbx/rbp/r15 = fixed canaries verified against stack-saved copies after every call.
    //   Caller-saved scratch regs (rax, r8, r9, r10, r11) are poisoned before every call!
    let mut stub: Vec<u8> = Vec::with_capacity(256);
    // mov r12, VADDR_IN (patched below)
    stub.extend_from_slice(&[0x49, 0xBC]);
    let in_imm_off = stub.len();
    stub.extend_from_slice(&0u64.to_le_bytes());
    // mov r13, VADDR_OUT (patched below)
    stub.extend_from_slice(&[0x49, 0xBD]);
    let out_imm1_off = stub.len();
    stub.extend_from_slice(&0u64.to_le_bytes());
    // mov r14, n
    stub.extend_from_slice(&[0x49, 0xBE]);
    stub.extend_from_slice(&n.to_le_bytes());
    // mov rbx, 0x1122334455667788
    stub.extend_from_slice(&[0x48, 0xBB]);
    stub.extend_from_slice(&0x1122_3344_5566_7788u64.to_le_bytes());
    // mov rbp, 0x2233445566778899
    stub.extend_from_slice(&[0x48, 0xBD]);
    stub.extend_from_slice(&0x2233_4455_6677_8899u64.to_le_bytes());
    // mov r15, 0x33445566778899aa
    stub.extend_from_slice(&[0x49, 0xBF]);
    stub.extend_from_slice(&0x3344_5566_7788_99aau64.to_le_bytes());

    let loop_off = stub.len();
    // Save all 6 callee-saved regs on stack to detect any clobber after kernel returns.
    // push rbx; push rbp; push r12; push r13; push r14; push r15 (6*8=48 -> 16B aligned)
    stub.extend_from_slice(&[0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57]);
    // Load System V AMD64 4 args from [r12 + 0/8/16/24]
    stub.extend_from_slice(&[0x49, 0x8B, 0x3C, 0x24]); // mov rdi, [r12]
    stub.extend_from_slice(&[0x49, 0x8B, 0x74, 0x24, 0x08]); // mov rsi, [r12 + 8]
    stub.extend_from_slice(&[0x49, 0x8B, 0x54, 0x24, 0x10]); // mov rdx, [r12 + 16]
    stub.extend_from_slice(&[0x49, 0x8B, 0x4C, 0x24, 0x18]); // mov rcx, [r12 + 24]
                                                             // Pre-fill a 128-byte poisoned stack frame below rsp ([rsp-128..rsp]) with 0xA5A5A5A5DEADBEEF
                                                             // before every kernel call (aligned with AGENTS.md §4 #3 / Invariant #17).
    stub.extend_from_slice(&[0x48, 0xB8]);
    stub.extend_from_slice(&0xa5a5_a5a5_dead_beefu64.to_le_bytes()); // mov rax, poison
    stub.extend_from_slice(&[0x49, 0xC7, 0xC0, 0x10, 0x00, 0x00, 0x00]); // mov r8, 16
    stub.extend_from_slice(&[0x4C, 0x8D, 0x4C, 0x24, 0x80]); // lea r9, [rsp - 128]
    stub.extend_from_slice(&[0x49, 0x89, 0x01]); // mov [r9], rax
    stub.extend_from_slice(&[0x49, 0x83, 0xC1, 0x08]); // add r9, 8
    stub.extend_from_slice(&[0x49, 0xFF, 0xC8]); // dec r8
    stub.extend_from_slice(&[0x75, 0xF4]); // jnz -12
                                           // Poison caller-saved scratch registers (rax, r8, r9, r10, r11) with non-zero garbage!
    stub.extend_from_slice(&[0x48, 0xB8]);
    stub.extend_from_slice(&0xdead_beef_cafe_babeu64.to_le_bytes()); // mov rax, ...
    stub.extend_from_slice(&[0x49, 0xB8]);
    stub.extend_from_slice(&0xfeed_face_1234_5678u64.to_le_bytes()); // mov r8, ...
    stub.extend_from_slice(&[0x49, 0xB9]);
    stub.extend_from_slice(&0x8765_4321_abcd_ef01u64.to_le_bytes()); // mov r9, ...
    stub.extend_from_slice(&[0x49, 0xBA]);
    stub.extend_from_slice(&0x0f0e_0d0c_0b0a_0908u64.to_le_bytes()); // mov r10, ...
    stub.extend_from_slice(&[0x49, 0xBB]);
    stub.extend_from_slice(&0xf0e0_d0c0_b0a0_9080u64.to_le_bytes()); // mov r11, ...
                                                                     // call rel32 (patched below)
    stub.push(0xE8);
    let call_rel_off = stub.len();
    stub.extend_from_slice(&0i32.to_le_bytes());

    // Compute clobber_mask across all 6 callee-saved regs into r8:
    // Stack layout: [rsp+0]=r15, [rsp+8]=r14, [rsp+16]=r13, [rsp+24]=r12, [rsp+32]=rbp, [rsp+40]=rbx
    stub.extend_from_slice(&[0x4D, 0x31, 0xC0]); // xor r8, r8
    stub.extend_from_slice(&[0x4C, 0x89, 0xF9, 0x48, 0x33, 0x0C, 0x24, 0x49, 0x09, 0xC8]); // r15
    stub.extend_from_slice(&[
        0x4C, 0x89, 0xF1, 0x48, 0x33, 0x4C, 0x24, 0x08, 0x49, 0x09, 0xC8,
    ]); // r14
    stub.extend_from_slice(&[
        0x4C, 0x89, 0xE9, 0x48, 0x33, 0x4C, 0x24, 0x10, 0x49, 0x09, 0xC8,
    ]); // r13
    stub.extend_from_slice(&[
        0x4C, 0x89, 0xE1, 0x48, 0x33, 0x4C, 0x24, 0x18, 0x49, 0x09, 0xC8,
    ]); // r12
    stub.extend_from_slice(&[
        0x48, 0x89, 0xE9, 0x48, 0x33, 0x4C, 0x24, 0x20, 0x49, 0x09, 0xC8,
    ]); // rbp
    stub.extend_from_slice(&[
        0x48, 0x89, 0xD9, 0x48, 0x33, 0x4C, 0x24, 0x28, 0x49, 0x09, 0xC8,
    ]); // rbx
        // Restore all 6 callee-saved regs from stack
    stub.extend_from_slice(&[0x41, 0x5F, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x5D, 0x5B]);
    // Store [r13 + 0] = rax (retVal), [r13 + 8] = r8 (clobber_mask)
    stub.extend_from_slice(&[0x49, 0x89, 0x45, 0x00]); // mov [r13 + 0], rax
    stub.extend_from_slice(&[0x4D, 0x89, 0x45, 0x08]); // mov [r13 + 8], r8
                                                       // Advance pointers and loop
    stub.extend_from_slice(&[0x49, 0x83, 0xC4, 0x20]); // add r12, 32
    stub.extend_from_slice(&[0x49, 0x83, 0xC5, 0x10]); // add r13, 16
    stub.extend_from_slice(&[0x49, 0xFF, 0xCE]); // dec r14
                                                 // jnz loop_off
    stub.extend_from_slice(&[0x0F, 0x85]);
    let jnz_rel_off = stub.len();
    stub.extend_from_slice(&0i32.to_le_bytes());
    let jnz_rel = (loop_off as isize - (stub.len() as isize)) as i32;
    stub[jnz_rel_off..jnz_rel_off + 4].copy_from_slice(&jnz_rel.to_le_bytes());

    // sys_write(1, VADDR_OUT, out_seg_len)
    stub.extend_from_slice(&[0xB8, 0x01, 0x00, 0x00, 0x00]); // mov eax, 1
    stub.extend_from_slice(&[0xBF, 0x01, 0x00, 0x00, 0x00]); // mov edi, 1
    stub.extend_from_slice(&[0x48, 0xBE]); // mov rsi, VADDR_OUT
    let out_imm2_off = stub.len();
    stub.extend_from_slice(&0u64.to_le_bytes());
    stub.extend_from_slice(&[0x48, 0xBA]); // mov rdx, out_seg_len
    stub.extend_from_slice(&(out_seg_len as u64).to_le_bytes());
    stub.extend_from_slice(&[0x0F, 0x05]); // syscall
                                           // sys_exit(0)
    stub.extend_from_slice(&[0xB8, 0x3C, 0x00, 0x00, 0x00]); // mov eax, 60
    stub.extend_from_slice(&[0x31, 0xFF]); // xor edi, edi
    stub.extend_from_slice(&[0x0F, 0x05]); // syscall

    let kernel_off = ENTRY_OFF + align_up(stub.len(), 16);
    let call_rel = (kernel_off as isize - ((ENTRY_OFF + call_rel_off + 4) as isize)) as i32;
    stub[call_rel_off..call_rel_off + 4].copy_from_slice(&call_rel.to_le_bytes());

    let code_seg_len = kernel_off + admitted_code.len();
    let out_file_off = align_up(code_seg_len, 4096);
    let in_file_off = align_up(out_file_off + out_seg_len.max(1), 4096);
    let total_file_len = in_file_off + in_seg_len;

    let vaddr_out = VADDR_CODE + align_up(code_seg_len, 0x10000) as u64 + 0x10000;
    let vaddr_in = vaddr_out + align_up(out_seg_len.max(1), 0x10000) as u64 + 0x10000;

    stub[in_imm_off..in_imm_off + 8].copy_from_slice(&vaddr_in.to_le_bytes());
    stub[out_imm1_off..out_imm1_off + 8].copy_from_slice(&vaddr_out.to_le_bytes());
    stub[out_imm2_off..out_imm2_off + 8].copy_from_slice(&vaddr_out.to_le_bytes());

    let mut elf = vec![0u8; total_file_len];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&(VADDR_CODE + ENTRY_OFF as u64).to_le_bytes());
    elf[32..40].copy_from_slice(&(EHDR_LEN as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&(EHDR_LEN as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&(PHENT_LEN as u16).to_le_bytes());
    elf[56..58].copy_from_slice(&(PH_COUNT as u16).to_le_bytes());

    let write_ph = |buf: &mut [u8], idx: usize, pt: u32, fl: u32, off: u64, va: u64, sz: u64| {
        let b = EHDR_LEN + idx * PHENT_LEN;
        buf[b..b + 4].copy_from_slice(&pt.to_le_bytes());
        buf[b + 4..b + 8].copy_from_slice(&fl.to_le_bytes());
        buf[b + 8..b + 16].copy_from_slice(&off.to_le_bytes());
        buf[b + 16..b + 24].copy_from_slice(&va.to_le_bytes());
        buf[b + 24..b + 32].copy_from_slice(&va.to_le_bytes());
        buf[b + 32..b + 40].copy_from_slice(&sz.to_le_bytes());
        buf[b + 40..b + 48].copy_from_slice(&sz.to_le_bytes());
        buf[b + 48..b + 56].copy_from_slice(&0x1000u64.to_le_bytes());
    };
    write_ph(&mut elf, 0, 1, 5, 0, VADDR_CODE, code_seg_len as u64);
    write_ph(
        &mut elf,
        1,
        1,
        6,
        out_file_off as u64,
        vaddr_out,
        out_seg_len.max(1) as u64,
    );
    write_ph(
        &mut elf,
        2,
        1,
        4,
        in_file_off as u64,
        vaddr_in,
        in_seg_len as u64,
    );
    write_ph(&mut elf, 3, 0x6474_e551, 6, 0, 0, 0);

    elf[ENTRY_OFF..ENTRY_OFF + stub.len()].copy_from_slice(&stub);
    elf[kernel_off..kernel_off + admitted_code.len()].copy_from_slice(admitted_code);
    for (i, &(a0, a1, a2, a3)) in vectors.iter().enumerate() {
        let base = in_file_off + i * 32;
        elf[base..base + 8].copy_from_slice(&a0.to_le_bytes());
        elf[base + 8..base + 16].copy_from_slice(&a1.to_le_bytes());
        elf[base + 16..base + 24].copy_from_slice(&a2.to_le_bytes());
        elf[base + 24..base + 32].copy_from_slice(&a3.to_le_bytes());
    }

    let elf_path = work_dir.join(format!("silicon-{tag}.elf"));
    fs::write(&elf_path, &elf).expect("write silicon runner elf");
    fs::set_permissions(&elf_path, fs::Permissions::from_mode(0o700)).expect("chmod 0700 elf");
    let out = std::process::Command::new(&elf_path)
        .output()
        .expect("run live x86-64 silicon runner");
    let _ = fs::remove_file(&elf_path);
    assert!(
        out.status.success(),
        "live x86-64 silicon runner failed for {tag}: status={:?}",
        out.status
    );
    assert_eq!(out.stdout.len(), out_seg_len);

    let mut results = Vec::with_capacity(vectors.len());
    for i in 0..vectors.len() {
        let base = i * 16;
        let ret_val = u64::from_le_bytes(out.stdout[base..base + 8].try_into().unwrap());
        let clobber = u64::from_le_bytes(out.stdout[base + 8..base + 16].try_into().unwrap());
        assert_eq!(
            clobber, 0,
            "symbol {tag} vector {i} clobbered System V callee-saved reg (mask=0x{clobber:016x})"
        );
        results.push(ret_val);
    }
    results
}

fn generate_domain_test_vectors() -> Vec<(u64, u64, u64, u64)> {
    let mut vecs = vec![
        (0, 0, 0, 0),
        (1, 0, 0, 0),
        (0, 1, 0, 0),
        (u64::MAX, u64::MAX, u64::MAX, u64::MAX),
        (u64::MAX, 0, u64::MAX, 1),
        (0x0a0d, 0, 0, 0),
        (0x1234_0a0d, 0, 0, 0),
        (0x0d0a, 0, 0, 0),
        (0x7f7f_7f7f_7f7f_7f7f, 0, 0, 0),
        (0x8000_0000_0000_0000, 0, 0, 0),
        (0x0000_0000_0000_0080, 0, 0, 0),
        (0xdead_beef_cafe_babe, 0xdead_beef_cafe_babe, 0, 0),
        (0xdead_beef_cafe_babe, 0xdead_beef_cafe_babf, 1, 0),
        (100, 200, 300, 0),
        (100, 201, 300, 0),
        (301, 0, 300, 0),
        (u64::MAX - 5, 10, u64::MAX, 0),
    ];
    // Cover ALL 256 byte values (0..=255) for byte-level parsers/varint/tchar/DNS/RESP2!
    for b in 0u64..=255 {
        vecs.push((
            b,
            b ^ 0xa5,
            (b.wrapping_mul(37)) & 0xffff,
            b.wrapping_mul(13),
        ));
    }
    // Add 64 deterministic pseudo-random 4-arg 64-bit vectors (splitmix64).
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next_u64 = || {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    };
    for _ in 0..64 {
        vecs.push((next_u64(), next_u64(), next_u64(), next_u64()));
    }
    vecs
}

#[test]
fn canonical_dropin_source_pin_verifies_live_repo_and_rejects_tamper() {
    let proofs_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .join("verification/gpu-lower/proofs");
    let report = verify_canonical_dropin_packs_source_pin(&proofs_dir)
        .expect("live NobleCanonicalIsaBase + NobleCanonicalDropInPacks source pin must verify");
    assert_eq!(report.schema(), CANONICAL_DROPIN_SOURCE_PIN_REPORT_SCHEMA);
    assert!(!report.admitted());
    assert!(!report.execution_admitted());
    assert_eq!(report.base_pin().module_count(), 5);
    assert_eq!(report.base_pin().total_loc(), 9877);
    assert_eq!(
        report.dropin_packs_source_blake3(),
        PINNED_CANONICAL_DROPIN_PACKS_SOURCE_BLAKE3
    );
    assert!(report.dropin_packs_loc() > 500);
    assert_eq!(report.total_closure_loc(), 9877 + report.dropin_packs_loc());

    // 1-byte tamper on NobleCanonicalDropInPacks.lean MUST fail closed!
    let tmp = TempDirGuard::new("canon-dropin-src-tamper");
    for name in [
        "NobleCanonicalIsaBase.lean",
        "NobleCanonicalX86Sem.lean",
        "NobleByteArrayReflectSem.lean",
        "NobleMemSem.lean",
        "X86_64MemSem.lean",
        "NobleCanonicalDropInPacks.lean",
    ] {
        fs::copy(proofs_dir.join(name), tmp.path().join(name)).expect("copy proof module");
    }
    verify_canonical_dropin_packs_source_pin(tmp.path()).expect("intact copy verifies");
    let mut bad = fs::read(tmp.path().join("NobleCanonicalDropInPacks.lean")).unwrap();
    bad.push(b' ');
    fs::write(tmp.path().join("NobleCanonicalDropInPacks.lean"), &bad).unwrap();
    let err = verify_canonical_dropin_packs_source_pin(tmp.path())
        .expect_err("1-byte tampered NobleCanonicalDropInPacks.lean must fail closed");
    assert_eq!(err.code, E_DROPIN_PACK_PIN_MISMATCH);

    // Symlinked olean_dir MUST fail closed (`E_FFI_PACK_SYMLINK_FORBIDDEN`)!
    #[cfg(unix)]
    {
        let olean_real = resolve_canonical_dropin_test_olean_dir();
        let sym_tmp = TempDirGuard::new("canon-dropin-olean-sym");
        let sym_link = sym_tmp.path().join("oleans-link");
        std::os::unix::fs::symlink(&olean_real, &sym_link).expect("create olean_dir symlink");
        let out_tmp = TempDirGuard::new("canon-dropin-olean-sym-out");
        let err_sym = match build_behavioral_spec_verified_dropin_pack(
            DropInPackSuite::NobleCrypto,
            out_tmp.path(),
            Some(&sym_link),
        ) {
            Ok(_) => panic!("symlinked olean_dir MUST fail closed"),
            Err(e) => e,
        };
        assert_eq!(err_sym.code, E_FFI_PACK_SYMLINK_FORBIDDEN);
    }
}

#[test]
fn behavioral_spec_verified_canonical_isa_dropin_packs_all_15_and_negative_controls() {
    let olean_dir = resolve_canonical_dropin_test_olean_dir();
    let expected_pin = PINNED_CANONICAL_DROPIN_PACKS_MEANING_BLAKE3;
    let test_vectors = generate_domain_test_vectors();
    let mut total_verified_symbols = 0usize;

    for (idx, suite) in DropInPackSuite::ALL.iter().enumerate() {
        let pack_tmp = TempDirGuard::new(&format!("beh-canon-{}", suite.as_str()));
        let built =
            build_behavioral_spec_verified_dropin_pack(*suite, pack_tmp.path(), Some(&olean_dir))
                .unwrap_or_else(|e| {
                    panic!(
                        "build_behavioral_spec_verified_dropin_pack({}) failed: {e}",
                        suite.as_str()
                    )
                });
        assert!(!built.execution_admitted());
        let _toolchain_pinned: bool = built.toolchain_pinned();
        assert_eq!(built.base_closure_blake3(), expected_pin);
        assert_eq!(
            built.symbol_count(),
            5,
            "suite {} must contain 5 real domain kernels",
            suite.as_str()
        );
        assert!(built.npkg_path().is_file());
        assert!(pack_tmp
            .path()
            .join("proofs/base-checkpoint.ndjson")
            .is_file());

        // Check emitted C / Rust / Go / Bun bindings carry all 5 real domain symbols + FullIsaAdmitted API!
        let slug = suite.as_str();
        let c_header = fs::read_to_string(pack_tmp.path().join(format!("include/{slug}.h")))
            .expect("read behavioral C header");
        let rs_bind = fs::read_to_string(pack_tmp.path().join(format!("bindings/{slug}.rs")))
            .expect("read behavioral Rust binding");
        let go_bind = fs::read_to_string(pack_tmp.path().join(format!("bindings/{slug}.go")))
            .expect("read behavioral Go binding");
        let bun_bind = fs::read_to_string(pack_tmp.path().join(format!("bindings/{slug}.bun.ts")))
            .expect("read behavioral Bun TS binding");
        assert!(c_header.contains("noble_npkg_open_admitted_v3"));
        assert!(!c_header.contains("noble_npkg_open_integrity_v3"));
        assert!(rs_bind.contains("verify_npkg_v3_embed_admitted"));
        assert!(rs_bind.contains("noble_npkg_open_admitted_v3"));
        assert!(go_bind.contains("noble_npkg_open_admitted_v3"));
        assert!(bun_bind.contains("noble_npkg_open_admitted_v3"));

        let expected_beh_syms: &[&str] = match suite {
            DropInPackSuite::NobleCrypto => &[
                "noble_blake3_g_mix_step",
                "noble_chacha20_qr_mix",
                "noble_fnv1a_step_u64",
                "noble_ct_eq_mask_u64",
                "noble_poly1305_clamp_r",
            ],
            DropInPackSuite::NobleParse => &[
                "noble_http1_crlf_tag",
                "noble_http1_is_tchar_mask",
                "noble_dns_label_header_check",
                "noble_utf8_is_ascii_word",
                "noble_resp2_prefix_classify",
            ],
            DropInPackSuite::NobleDbKernels => &[
                "noble_varint_u64_class",
                "noble_adler32_word_mix",
                "noble_btree_key_cmp_u64",
                "noble_crc32_xor_mix_u64",
                "noble_page_slot_bounds_ok",
            ],
        };
        for sym in expected_beh_syms {
            assert!(c_header.contains(sym), "C header missing {sym}");
            assert!(rs_bind.contains(sym), "Rust binding missing {sym}");
            assert!(go_bind.contains(sym), "Go binding missing {sym}");
            assert!(bun_bind.contains(sym), "Bun binding missing {sym}");
        }

        // Stage out-of-band consumer pins + policy strictly outside pack_dir.
        let oob_tmp = TempDirGuard::new(&format!("beh-canon-oob-{}", suite.as_str()));
        let oob_pins = oob_tmp.path().join("pinned-spec-manifest.json");
        let oob_policy = oob_tmp.path().join("admission-policy.json");
        fs::copy(built.pinned_spec_manifest_path(), &oob_pins).expect("copy oob pins");
        fs::copy(built.admission_policy_path(), &oob_policy).expect("copy oob policy");

        // 1. Genuine Gate-17 FullIsaAdmit verification -> admitted=true, spec_verified=true,
        //    evidence_tier="SPEC_VERIFIED_BEHAVIORAL_CANONICAL_ISA"!
        let report = verify_behavioral_dropin_pack_with_out_of_band_policy(
            pack_tmp.path(),
            &oob_pins,
            &oob_policy,
            expected_pin,
            Some(built.base_checkpoint()),
        )
        .unwrap_or_else(|e| {
            panic!(
                "verify_behavioral_dropin_pack_with_out_of_band_policy({}) failed: {e}",
                suite.as_str()
            )
        });
        assert_eq!(report.schema(), DROPIN_PACK_ADMISSION_REPORT_SCHEMA_V1);
        assert_eq!(report.suite(), *suite);
        assert!(report.admitted());
        assert!(report.spec_verified());
        assert!(report.integrity_bound());
        assert!(!report.bytearray_ref_digest_bound());
        assert_eq!(
            report.evidence_tier(),
            DROPIN_EVIDENCE_TIER_SPEC_VERIFIED_BEHAVIORAL_CANONICAL_ISA
        );
        assert!(!report.self_attested_in_bundle_only());
        assert!(report.code_bound());
        assert!(report.authenticated());
        assert!(!report.independent_kernel_verified());
        assert_eq!(report.symbol_count(), 5);
        assert_eq!(report.replayed_symbol_count(), 5);
        total_verified_symbols += report.replayed_symbol_count();

        // 2. LIVE host x86-64 silicon execution parity across all 5 admitted symbols in this suite!
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let npkg_bytes = fs::read(built.npkg_path()).expect("read admitted npkg");
            let view = verify_npkg_v3_structural_bytes(&npkg_bytes).expect("parse admitted npkg");
            let exec_text = view.exec_text_slice();
            let silicon_tmp = TempDirGuard::new(&format!("silicon-{}", suite.as_str()));
            for sym in view.symbols() {
                let start = sym.exec_offset() as usize;
                let end = start + sym.size_bytes() as usize;
                let code_slice = &exec_text[start..end];
                let got = exec_admitted_x86_64_4arg_silicon(
                    silicon_tmp.path(),
                    sym.name(),
                    code_slice,
                    &test_vectors,
                );
                for (vi, (&(a0, a1, a2, a3), &actual)) in
                    test_vectors.iter().zip(got.iter()).enumerate()
                {
                    let expected = rust_ref_canonical_dropin_spec(sym.name(), a0, a1, a2, a3);
                    assert_eq!(
                        actual,
                        expected,
                        "LIVE x86-64 silicon mismatch on {} vec#{vi} \
                         (a0=0x{a0:016x}, a1=0x{a1:016x}, a2=0x{a2:016x}, a3=0x{a3:016x})",
                        sym.name()
                    );
                }
            }
        }

        // Also verify standalone cold load from `proofs/base-checkpoint.ndjson` (`None`) on first suite.
        if idx == 0 {
            let cold_report = verify_behavioral_dropin_pack_with_out_of_band_policy(
                pack_tmp.path(),
                &oob_pins,
                &oob_policy,
                expected_pin,
                None,
            )
            .expect("standalone cold verification from proofs/base-checkpoint.ndjson must pass");
            assert!(cold_report.admitted());
            assert!(cold_report.spec_verified());
            assert_eq!(
                cold_report.evidence_tier(),
                DROPIN_EVIDENCE_TIER_SPEC_VERIFIED_BEHAVIORAL_CANONICAL_ISA
            );
        }

        // Negative control 1: In-bundle policy OR in-bundle pins MUST fail closed!
        let err_in_bundle_pol = verify_behavioral_dropin_pack_with_out_of_band_policy(
            pack_tmp.path(),
            &oob_pins,
            built.admission_policy_path(),
            expected_pin,
            Some(built.base_checkpoint()),
        )
        .expect_err("in-bundle policy MUST be rejected");
        assert_eq!(err_in_bundle_pol.code, E_DROPIN_PACK_PIN_MISMATCH);

        let err_in_bundle_pins = verify_behavioral_dropin_pack_with_out_of_band_policy(
            pack_tmp.path(),
            built.pinned_spec_manifest_path(),
            &oob_policy,
            expected_pin,
            Some(built.base_checkpoint()),
        )
        .expect_err("in-bundle pins MUST be rejected");
        assert_eq!(err_in_bundle_pins.code, E_DROPIN_PACK_PIN_MISMATCH);

        // Negative control 2: 1-bit tamper in `.npkg` MUST fail closed (pin check AND Gate-17 replay)!
        let orig_npkg = fs::read(built.npkg_path()).expect("read behavioral npkg");
        let mut bad_npkg = orig_npkg.clone();
        let flip_idx = bad_npkg.len() / 2;
        bad_npkg[flip_idx] ^= 0x01;
        fs::write(built.npkg_path(), &bad_npkg).expect("write tampered behavioral npkg");
        let err_tamper_pin = verify_behavioral_dropin_pack_with_out_of_band_policy(
            pack_tmp.path(),
            &oob_pins,
            &oob_policy,
            expected_pin,
            Some(built.base_checkpoint()),
        )
        .expect_err("1-bit tampered .npkg MUST fail closed");
        assert_eq!(err_tamper_pin.code, E_DROPIN_PACK_PIN_MISMATCH);

        let orig_pins_str = fs::read_to_string(&oob_pins).expect("read oob pins");
        let mut rehashed_pins: serde_json::Value =
            serde_json::from_str(&orig_pins_str).expect("parse oob pins");
        rehashed_pins["expected_npkg_blake3"] =
            serde_json::Value::String(encode_hex(blake3::hash(&bad_npkg).as_bytes()));
        fs::write(
            &oob_pins,
            serde_json::to_vec_pretty(&rehashed_pins).unwrap(),
        )
        .expect("write rehashed pins");
        let err_tamper_g17 = verify_behavioral_dropin_pack_with_out_of_band_policy(
            pack_tmp.path(),
            &oob_pins,
            &oob_policy,
            expected_pin,
            Some(built.base_checkpoint()),
        )
        .expect_err("1-bit tampered .npkg with updated pin MUST still fail Gate-17");
        assert_eq!(err_tamper_g17.code, E_DROPIN_PACK_ADMISSION_FAILED);
        fs::write(&oob_pins, &orig_pins_str).expect("restore oob pins");
        fs::write(built.npkg_path(), &orig_npkg).expect("restore behavioral npkg");

        // Negative control 3: Cross-spec swap (binding symbol[0] to a different
        // CanonicalDropInSpecId ctor, e.g. noble_blake3_g_mix_step -> utf8IsAsciiWord) MUST fail
        // closed at policy symbol-to-specId binding!
        let orig_pol_str = fs::read_to_string(&oob_policy).expect("read oob policy");
        let orig_pol_doc: serde_json::Value =
            serde_json::from_str(&orig_pol_str).expect("parse oob policy");
        let head_pred = "NobleCanonicalDropInPacks.CanonicalDropInBehavioralCert";
        let code_def_name = orig_pol_doc["symbols"][0]["code_def"]
            .as_str()
            .expect("symbol code_def")
            .to_string();
        let wrong_spec_ctor = match suite {
            DropInPackSuite::NobleCrypto => {
                "NobleCanonicalDropInPacks.CanonicalDropInSpecId.utf8IsAsciiWord"
            }
            DropInPackSuite::NobleParse => {
                "NobleCanonicalDropInPacks.CanonicalDropInSpecId.poly1305ClampR"
            }
            DropInPackSuite::NobleDbKernels => {
                "NobleCanonicalDropInPacks.CanonicalDropInSpecId.blake3GMixStep"
            }
        };
        let mut wrong_spec_pol = orig_pol_doc.clone();
        wrong_spec_pol["symbols"][0]["expected_statement"] = serde_json::json!({
            "app": {
                "fn": {
                    "app": {
                        "fn": { "const": head_pred },
                        "arg": { "const": code_def_name }
                    }
                },
                "arg": { "const": wrong_spec_ctor }
            }
        });
        fs::write(
            &oob_policy,
            serde_json::to_vec_pretty(&wrong_spec_pol).unwrap(),
        )
        .expect("write wrong specId policy");
        let err_wrong_spec = verify_behavioral_dropin_pack_with_out_of_band_policy(
            pack_tmp.path(),
            &oob_pins,
            &oob_policy,
            expected_pin,
            Some(built.base_checkpoint()),
        )
        .expect_err("cross-spec swap MUST be rejected fail-closed");
        assert_eq!(err_wrong_spec.code, E_DROPIN_PACK_PIN_MISMATCH);
        fs::write(&oob_policy, &orig_pol_str).expect("restore oob policy");

        // Negative control 3b: Missing `embedded_nld1_blake3` in `pinned-spec-manifest.json`
        // MUST fail closed (`E_FFI_PACK_INVALID_MANIFEST`)!
        let mut missing_nld1_pins: serde_json::Value =
            serde_json::from_str(&orig_pins_str).expect("parse oob pins");
        missing_nld1_pins["symbols"][0]
            .as_object_mut()
            .expect("pinned symbol obj")
            .remove("embedded_nld1_blake3");
        fs::write(
            &oob_pins,
            serde_json::to_vec_pretty(&missing_nld1_pins).unwrap(),
        )
        .expect("write missing embedded_nld1_blake3 pins");
        let err_missing_nld1 = verify_behavioral_dropin_pack_with_out_of_band_policy(
            pack_tmp.path(),
            &oob_pins,
            &oob_policy,
            expected_pin,
            Some(built.base_checkpoint()),
        )
        .expect_err("missing embedded_nld1_blake3 in pinned-spec-manifest MUST fail closed");
        assert_eq!(err_missing_nld1.code, E_FFI_PACK_INVALID_MANIFEST);
        fs::write(&oob_pins, &orig_pins_str).expect("restore oob pins");

        // Negative control 3c: Mismatched `policy["suite"]` MUST fail closed!
        let other_suite = match suite {
            DropInPackSuite::NobleCrypto => "noble-parse",
            DropInPackSuite::NobleParse => "noble-db-kernels",
            DropInPackSuite::NobleDbKernels => "noble-crypto",
        };
        let mut mismatched_suite_pol = orig_pol_doc.clone();
        mismatched_suite_pol["suite"] = serde_json::json!(other_suite);
        fs::write(
            &oob_policy,
            serde_json::to_vec_pretty(&mismatched_suite_pol).unwrap(),
        )
        .expect("write mismatched suite policy");
        let err_mismatched_suite = verify_behavioral_dropin_pack_with_out_of_band_policy(
            pack_tmp.path(),
            &oob_pins,
            &oob_policy,
            expected_pin,
            Some(built.base_checkpoint()),
        )
        .expect_err("mismatched policy[suite] MUST fail closed");
        assert_eq!(err_mismatched_suite.code, E_DROPIN_PACK_PIN_MISMATCH);
        fs::write(&oob_policy, &orig_pol_str).expect("restore oob policy");

        // Negative control 3d: Partial suite (only 4/5 symbols in policy & pins) MUST fail closed!
        let mut partial_pol = orig_pol_doc.clone();
        partial_pol["symbols"]
            .as_array_mut()
            .expect("policy symbols arr")
            .pop();
        let mut partial_pins: serde_json::Value =
            serde_json::from_str(&orig_pins_str).expect("parse oob pins");
        partial_pins["symbols"]
            .as_array_mut()
            .expect("pins symbols arr")
            .pop();
        fs::write(
            &oob_policy,
            serde_json::to_vec_pretty(&partial_pol).unwrap(),
        )
        .expect("write partial policy");
        fs::write(&oob_pins, serde_json::to_vec_pretty(&partial_pins).unwrap())
            .expect("write partial pins");
        let err_partial = verify_behavioral_dropin_pack_with_out_of_band_policy(
            pack_tmp.path(),
            &oob_pins,
            &oob_policy,
            expected_pin,
            Some(built.base_checkpoint()),
        )
        .expect_err("partial 4/5 canonical drop-in suite MUST fail closed");
        assert_eq!(err_partial.code, E_DROPIN_PACK_PIN_MISMATCH);
        fs::write(&oob_policy, &orig_pol_str).expect("restore oob policy");
        fs::write(&oob_pins, &orig_pins_str).expect("restore oob pins");

        // Negative control 4: Missing `base_closure_blake3` in `admission-policy.json` MUST fail closed!
        let mut missing_base_pol = orig_pol_doc.clone();
        missing_base_pol
            .as_object_mut()
            .expect("policy obj")
            .remove("base_closure_blake3");
        fs::write(
            &oob_policy,
            serde_json::to_vec_pretty(&missing_base_pol).unwrap(),
        )
        .expect("write missing base policy");
        let err_missing_base = verify_behavioral_dropin_pack_with_out_of_band_policy(
            pack_tmp.path(),
            &oob_pins,
            &oob_policy,
            expected_pin,
            Some(built.base_checkpoint()),
        )
        .expect_err("missing base_closure_blake3 in admission-policy.json MUST fail closed");
        assert_eq!(err_missing_base.code, E_FFI_PACK_INVALID_MANIFEST);

        // Negative control 5: `Eq c c` reflexivity statement MUST be rejected!
        let mut eq_pol = orig_pol_doc.clone();
        eq_pol["symbols"][0]["expected_statement"] = serde_json::json!({
            "app": {
                "fn": {
                    "app": {
                        "fn": { "const": "Eq" },
                        "arg": { "const": "NobleAutoCode" }
                    }
                },
                "arg": { "const": "NobleAutoCode" }
            }
        });
        fs::write(&oob_policy, serde_json::to_vec_pretty(&eq_pol).unwrap())
            .expect("write Eq c c policy");
        let err_eq = verify_behavioral_dropin_pack_with_out_of_band_policy(
            pack_tmp.path(),
            &oob_pins,
            &oob_policy,
            expected_pin,
            Some(built.base_checkpoint()),
        )
        .expect_err("Eq c c reflexivity statement MUST be rejected");
        assert_eq!(err_eq.code, E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN);

        // Negative control 6: Digest-only `blake3_bytearray_ref` layout MUST be rejected!
        let mut bref_pol = orig_pol_doc.clone();
        bref_pol["symbols"][0]["code_layout"] = serde_json::json!("blake3_bytearray_ref");
        fs::write(&oob_policy, serde_json::to_vec_pretty(&bref_pol).unwrap())
            .expect("write bref layout policy");
        let err_bref_lay = verify_behavioral_dropin_pack_with_out_of_band_policy(
            pack_tmp.path(),
            &oob_pins,
            &oob_policy,
            expected_pin,
            Some(built.base_checkpoint()),
        )
        .expect_err("blake3_bytearray_ref layout MUST be rejected");
        assert_eq!(err_bref_lay.code, E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN);

        // Negative control 7: Vacuous `ForallE` wrappers and displaced `code_def` MUST fail closed!
        let orig_stmt = orig_pol_doc["symbols"][0]["expected_statement"].clone();
        let mut vacuous_false_pol = orig_pol_doc.clone();
        vacuous_false_pol["symbols"][0]["expected_statement"] = serde_json::json!({
            "forall": {
                "ty": { "const": "False" },
                "body": orig_stmt
            }
        });
        fs::write(
            &oob_policy,
            serde_json::to_vec_pretty(&vacuous_false_pol).unwrap(),
        )
        .expect("write vacuous False forall policy");
        let err_vacuous_false = verify_behavioral_dropin_pack_with_out_of_band_policy(
            pack_tmp.path(),
            &oob_pins,
            &oob_policy,
            expected_pin,
            Some(built.base_checkpoint()),
        )
        .expect_err("vacuous `∀ (_ : False), CanonicalDropInBehavioralCert ...` MUST be rejected");
        assert_eq!(err_vacuous_false.code, E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN);

        let mut displaced_pol = orig_pol_doc.clone();
        displaced_pol["symbols"][0]["expected_statement"] = serde_json::json!({
            "app": {
                "fn": {
                    "app": {
                        "fn": { "const": head_pred },
                        "arg": { "const": "BenignCode" }
                    }
                },
                "arg": { "const": code_def_name }
            }
        });
        fs::write(
            &oob_policy,
            serde_json::to_vec_pretty(&displaced_pol).unwrap(),
        )
        .expect("write displaced code_def policy");
        let err_displaced = verify_behavioral_dropin_pack_with_out_of_band_policy(
            pack_tmp.path(),
            &oob_pins,
            &oob_policy,
            expected_pin,
            Some(built.base_checkpoint()),
        )
        .expect_err("displaced non-arg0 code_def MUST be rejected fail-closed");
        assert_eq!(err_displaced.code, E_DROPIN_PACK_REFLEXIVITY_FORBIDDEN);
        fs::write(&oob_policy, &orig_pol_str).expect("restore oob policy");

        // Negative control 8: Forged `execution_admitted: true` in manifest.json MUST fail closed!
        let orig_man = fs::read_to_string(built.manifest_path()).expect("read manifest");
        let forged_man = orig_man.replace(
            "\"execution_admitted\": false",
            "\"execution_admitted\": true",
        );
        fs::write(built.manifest_path(), &forged_man).expect("write forged manifest");
        let err_forged = verify_behavioral_dropin_pack_with_out_of_band_policy(
            pack_tmp.path(),
            &oob_pins,
            &oob_policy,
            expected_pin,
            Some(built.base_checkpoint()),
        )
        .expect_err("forged execution_admitted=true manifest MUST fail closed");
        assert_eq!(err_forged.code, E_FFI_PACK_FORGED_ADMISSION);
        fs::write(built.manifest_path(), &orig_man).expect("restore manifest");

        println!(
            "[V15-P2 Canonical ISA Drop-In] suite={} symbols={} vectors_per_sym={} tier={} admitted={} spec_verified={} replay_us={}",
            suite.as_str(),
            report.symbol_count(),
            test_vectors.len(),
            report.evidence_tier(),
            report.admitted(),
            report.spec_verified(),
            report.bytearray_ref_replay_us(),
        );
    }

    assert_eq!(
        total_verified_symbols, 15,
        "all 3 flagship suites must verify 15 real domain symbols total"
    );
}
