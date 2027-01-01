#![forbid(unsafe_code)]

use std::fs;
#[cfg(unix)]
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_iroh_store::mantle_adapter::{
    publish_npkg_v3_to_mantle_store, resolve_host_mantle_store_entry,
    verify_published_mantle_npkg_v3, MANTLE_NPKG_V3_ARTIFACT_FILE,
};
use noble_iroh_store::mantle_compat::{
    encode_mantle_blob_ticket_v0_raw, parse_mantle_blob_ticket_ref, parse_mantle_store_entry_path,
    MantleError, MantleHwRootOfTrust, MantleProvV1Header, MantleRepoManifestSummary,
    MANTLE_NATIVE_STORE_PREFIX, MANTLE_PROV_V1_VERSION,
};
use noble_iroh_store::mantle_native_bridge::{
    adopt_artifact_into_mantle_store, eval_mantle_manifest_json, generate_mantle_cyclonedx_sbom,
    resolve_mantle_bin, run_mantle_test_cached, MANTLE_ADOPT_RECEIPT_SCHEMA_V1,
};

static E2E_SEQ: AtomicU64 = AtomicU64::new(1);

fn ephemeral_dir(label: &str) -> PathBuf {
    let seq = E2E_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-mantle-e2e-{label}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create ephemeral test dir");
    #[cfg(unix)]
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).expect("chmod 0700 ephemeral dir");
    dir
}

#[test]
fn live_resolve_verus_and_clang_from_host_mantle_store() {
    let store_root = Path::new("/mantle/store");
    assert!(
        store_root.is_dir(),
        "expected native /mantle/store on aspen3 host"
    );

    let verus_entry = resolve_host_mantle_store_entry(store_root, "octet-production-verus")
        .expect("scan /mantle/store for octet-production-verus")
        .expect("octet-production-verus must exist in /mantle/store");
    assert!(verus_entry.join("bin/verus").is_file());
    let verus_name = verus_entry
        .file_name()
        .and_then(|n| n.to_str())
        .expect("utf-8 verus dir");
    let parsed_verus =
        parse_mantle_store_entry_path(&format!("{MANTLE_NATIVE_STORE_PREFIX}{verus_name}"))
            .expect("canonical /mantle/store path for verus");
    assert!(parsed_verus
        .package_name()
        .starts_with("octet-production-verus"));

    let clang_entry = resolve_host_mantle_store_entry(store_root, "clang-21.1.8")
        .expect("scan /mantle/store for clang-21.1.8")
        .expect("clang-21.1.8 must exist in /mantle/store");
    assert!(clang_entry.join("bin/clang").is_file());
    let clang_name = clang_entry
        .file_name()
        .and_then(|n| n.to_str())
        .expect("utf-8 clang dir");
    let parsed_clang =
        parse_mantle_store_entry_path(&format!("{MANTLE_NATIVE_STORE_PREFIX}{clang_name}"))
            .expect("canonical /mantle/store path for clang");
    assert_eq!(parsed_clang.package_name(), "clang-21.1.8");
}

#[test]
fn live_publish_verify_npkg_v3_and_tamper_symlink_rejection() {
    let work = ephemeral_dir("npkg-v3");
    let store_root = work.join("user-mantle-store");

    let npkg_bytes = b"NPKG\x03\x00\x00\x00live-e2e-noble-npkg-v3-verified-bundle";
    let expected_blake3 = *blake3::hash(npkg_bytes).as_bytes();
    let prov = MantleProvV1Header {
        version: MANTLE_PROV_V1_VERSION,
        artifact_blake3: expected_blake3,
        hw_root_of_trust: MantleHwRootOfTrust::SwEphemeral,
        ed25519_pubkey: [0x55u8; 32],
        ed25519_signature: [0x99u8; 64],
    }
    .encode_canonical_bytes()
    .expect("encode MANTLEPROV01");

    // Also confirm BlobTicket binding roundtrips for the exact same .npkg v3 BLAKE3.
    let ticket_str = encode_mantle_blob_ticket_v0_raw(&[0x33u8; 32], &expected_blake3)
        .expect("encode BlobTicket");
    let ticket_ref = parse_mantle_blob_ticket_ref(&ticket_str, &expected_blake3)
        .expect("verify BlobTicket binding");
    assert_eq!(ticket_ref.npkg_blake3(), &expected_blake3);

    let published =
        publish_npkg_v3_to_mantle_store(&store_root, "noble-e2e-kernel", npkg_bytes, Some(&prov))
            .expect("publish .npkg v3 into ephemeral Mantle store");
    let verified = verify_published_mantle_npkg_v3(published.entry_dir(), &expected_blake3)
        .expect("verify published .npkg v3");
    assert_eq!(verified, published);

    // 1-bit tamper fails closed.
    let art_path = published.entry_dir().join(MANTLE_NPKG_V3_ARTIFACT_FILE);
    let mut tampered = fs::read(&art_path).expect("read artifact.npkg");
    tampered[9] ^= 0x01;
    fs::write(&art_path, &tampered).expect("write 1-bit tampered artifact");
    assert!(matches!(
        verify_published_mantle_npkg_v3(published.entry_dir(), &expected_blake3),
        Err(MantleError::CasitaEnvelopeInvalid(_))
    ));

    // Symlink injection fails closed.
    #[cfg(unix)]
    {
        let decoy = work.join("decoy-art.npkg");
        fs::write(&decoy, npkg_bytes).expect("write decoy");
        fs::remove_file(&art_path).expect("remove tampered art");
        symlink(&decoy, &art_path).expect("inject symlink");
        assert!(matches!(
            verify_published_mantle_npkg_v3(published.entry_dir(), &expected_blake3),
            Err(MantleError::CasitaEnvelopeInvalid(_))
        ));
    }

    let _ = fs::remove_dir_all(&work);
}

#[test]
fn live_mantle_adopt_relocates_real_elf64_and_stamps_provenance() {
    let mantle_bin = resolve_mantle_bin().expect("resolve mantle binary in PATH");
    let work = ephemeral_dir("adopt");
    let dest_store = work.join("adopted-store");

    // Adopt the live compiled ELF64 test binary itself via pure-Rust `$ORIGIN` relocation +
    // `MANTLEPROV01` stamping (zero patchelf/readelf/nix-daemon).
    let current_elf = std::env::current_exe().expect("current test ELF64 binary");
    let report = adopt_artifact_into_mantle_store(
        &mantle_bin,
        &current_elf,
        &dest_store,
        "noble-e2e-elf-probe",
    )
    .expect("live mantle adopt must succeed on compiled ELF64 binary");

    assert_eq!(report.schema(), MANTLE_ADOPT_RECEIPT_SCHEMA_V1);
    assert_eq!(report.package_name(), "noble-e2e-elf-probe");
    assert!(report.origin_relocatable());
    assert_eq!(report.nix_store_elf_refs_remaining(), 0);
    assert_eq!(report.patchelf_invocations(), 0);
    assert_eq!(report.readelf_invocations(), 0);
    assert!(report.elf_files_verified() >= 1);
    assert!(report.elf_executables_stamped() >= 1);
    assert!(report.store_entry_path().is_dir());

    let _ = fs::remove_dir_all(&work);
}

#[test]
fn live_mantle_test_cached_executes_then_hits_cas_cache() {
    let mantle_bin = resolve_mantle_bin().expect("resolve mantle binary in PATH");
    let work = ephemeral_dir("test-cached");
    let cache_dir = work.join("cas-cache");

    // Leading dash in test_name must be rejected fail-closed.
    assert!(run_mantle_test_cached(
        &mantle_bin,
        &cache_dir,
        "--evil-flag",
        &["/bin/sh", "-c", "true"],
    )
    .is_err());

    let run1 = run_mantle_test_cached(
        &mantle_bin,
        &cache_dir,
        "noble_deterministic_probe",
        &["/bin/sh", "-c", "printf 'noble-cas-ok\\n'"],
    )
    .expect("run 1 mantle test-cached");
    assert_eq!(run1.passed(), 1);
    assert_eq!(run1.failed(), 0);
    assert_eq!(run1.executed(), 1);
    assert_eq!(run1.cache_hits(), 0);
    assert!(!run1.was_cache_hit());

    let run2 = run_mantle_test_cached(
        &mantle_bin,
        &cache_dir,
        "noble_deterministic_probe",
        &["/bin/sh", "-c", "printf 'noble-cas-ok\\n'"],
    )
    .expect("run 2 mantle test-cached");
    assert_eq!(run2.passed(), 1);
    assert_eq!(run2.failed(), 0);
    assert_eq!(run2.cache_hits(), 1);
    assert_eq!(run2.executed(), 0);
    assert!(run2.was_cache_hit());
    assert_eq!(run1.key_digest(), run2.key_digest());

    let _ = fs::remove_dir_all(&work);
}

#[test]
fn live_mantle_sbom_generates_deterministic_cyclonedx_1_5() {
    let mantle_bin = resolve_mantle_bin().expect("resolve mantle binary in PATH");
    let work = ephemeral_dir("sbom");
    let cargo_lock = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .join("Cargo.lock");
    assert!(cargo_lock.is_file(), "workspace Cargo.lock must exist");

    // Insecure 0o755 parent directory must be rejected fail-closed on Unix.
    #[cfg(unix)]
    {
        let loose_parent = work.join("loose-sbom-dir");
        fs::create_dir_all(&loose_parent).expect("mkdir loose");
        fs::set_permissions(&loose_parent, fs::Permissions::from_mode(0o755)).expect("chmod 755");
        assert!(generate_mantle_cyclonedx_sbom(
            &mantle_bin,
            &cargo_lock,
            &loose_parent.join("bad.cdx.json"),
        )
        .is_err());
    }

    let out1 = work.join("noble-1.cdx.json");
    let out2 = work.join("noble-2.cdx.json");

    let rep1 = generate_mantle_cyclonedx_sbom(&mantle_bin, &cargo_lock, &out1)
        .expect("generate CycloneDX SBOM run 1");
    let rep2 = generate_mantle_cyclonedx_sbom(&mantle_bin, &cargo_lock, &out2)
        .expect("generate CycloneDX SBOM run 2");

    assert_eq!(rep1.format(), "cyclonedx");
    assert_eq!(rep1.spec_version(), "1.5");
    assert!(rep1.component_count() > 0);
    assert_eq!(rep1.component_count(), rep2.component_count());
    assert_eq!(
        rep1.sbom_blake3(),
        rep2.sbom_blake3(),
        "CycloneDX 1.5 SBOM generation must be bit-for-bit deterministic"
    );

    let _ = fs::remove_dir_all(&work);
}

#[test]
fn live_mantle_eval_validates_zero_nix_repo_manifest() {
    let mantle_bin = resolve_mantle_bin().expect("resolve mantle binary in PATH");
    let work = ephemeral_dir("eval-ncl");
    let manifest_ncl = work.join("mantle.ncl");
    fs::write(
        &manifest_ncl,
        r#"{
          schema = "mantle.repo.v1",
          repo = { org = "OnixResearch", name = "noble-lang" },
          devShell = { schema = "mantle.devshell.v1", nix_invocations_allowed = 0 },
          packages = { noble-pcc = { store_prefix = "/mantle/store" } },
          checks = {
            tcb_hygiene = { command = ["cargo", "xtask", "check-tcb-hygiene"], nix_invocations_cap = 0 },
          },
        }"#,
    )
    .expect("write ephemeral mantle.ncl");

    let val = eval_mantle_manifest_json(&mantle_bin, &manifest_ncl)
        .expect("live mantle eval on mantle.ncl");
    let summary = MantleRepoManifestSummary::from_json_value(&val)
        .expect("validate evaluated mantle.repo.v1 summary");
    assert_eq!(summary.schema(), "mantle.repo.v1");
    assert_eq!(summary.repo_name(), Some("noble-lang"));
    assert_eq!(summary.devshell_nix_invocations_allowed(), 0);
    assert_eq!(summary.check_names(), &["tcb_hygiene"]);

    for bad_name in ["a/../b", "a/b", "a\\b", "foo..bar"] {
        assert!(
            run_mantle_test_cached(&mantle_bin, &work, bad_name, &["true"]).is_err(),
            "expected path-separator/traversal rejection for `{bad_name}`"
        );
    }

    let _ = fs::remove_dir_all(&work);
}
