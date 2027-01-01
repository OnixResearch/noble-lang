#![forbid(unsafe_code)]

use noble_store_core::mantle_compat::{
    encode_mantle_blob_ticket_v0_raw, parse_and_validate_mantle_repo_manifest_json,
    parse_mantle_blob_ticket_ref, parse_mantle_prov_v1_structural, parse_mantle_store_entry_path,
    MantleError, MantleHwRootOfTrust, MantleProvV1Header, MantleStoreHashKind,
    MANTLE_NATIVE_STORE_PREFIX, MANTLE_PROV_V1_ENCODED_LEN, MANTLE_PROV_V1_VERSION,
    MANTLE_REPO_MANIFEST_SCHEMA_V1,
};

fn encode_base32_lower_nopad_test(bytes: &[u8]) -> String {
    const ALPH: &[u8; 32] = b"abcdefghijklmnopqrstuvwxyz234567";
    let mut out = String::with_capacity((bytes.len() * 8).div_ceil(5));
    let mut buf: u32 = 0;
    let mut bits: u8 = 0;
    for &b in bytes {
        buf = (buf << 8) | u32::from(b);
        bits += 8;
        while bits >= 5 {
            bits -= 5;
            out.push(ALPH[((buf >> bits) & 0x1f) as usize] as char);
        }
    }
    if bits > 0 {
        out.push(ALPH[((buf << (5 - bits)) & 0x1f) as usize] as char);
    }
    out
}

#[test]
fn mantle_store_entry_path_accepts_canonical_hashes_and_roundtrips() {
    let nixb32 = format!(
        "{MANTLE_NATIVE_STORE_PREFIX}01xldjq2qkr0xamww5id6w6mmmyjgj53-octet-production-verus-0.2026.05.17.e479cce"
    );
    let parsed_nixb32 = parse_mantle_store_entry_path(&nixb32).expect("valid nixbase32 path");
    assert_eq!(parsed_nixb32.hash_kind(), MantleStoreHashKind::NixBase32);
    assert_eq!(parsed_nixb32.hash_tag(), "01xldjq2qkr0xamww5id6w6mmmyjgj53");
    assert_eq!(
        parsed_nixb32.package_name(),
        "octet-production-verus-0.2026.05.17.e479cce"
    );
    assert_eq!(parsed_nixb32.format_mantle_store_entry_path(), nixb32);

    let hex32 = format!("{MANTLE_NATIVE_STORE_PREFIX}9bcef4ef1df6f8b5ed6c746dbc9bc434-noble-pcc");
    let parsed_hex32 = parse_mantle_store_entry_path(&hex32).expect("valid 32-hex path");
    assert_eq!(
        parsed_hex32.hash_kind(),
        MantleStoreHashKind::Blake3Hex32Prefix
    );
    assert_eq!(parsed_hex32.format_mantle_store_entry_path(), hex32);

    let hex64 = format!(
        "{MANTLE_NATIVE_STORE_PREFIX}9bcef4ef1df6f8b5ed6c746dbc9bc43486cb3fd4755e947a744b199c30099b6b-noble_pkg+1.0"
    );
    let parsed_hex64 = parse_mantle_store_entry_path(&hex64).expect("valid 64-hex path");
    assert_eq!(parsed_hex64.hash_kind(), MantleStoreHashKind::Blake3Hex64);
    assert_eq!(parsed_hex64.format_mantle_store_entry_path(), hex64);
}

#[test]
fn mantle_store_entry_path_rejects_foreign_store_traversal_leading_dash_and_bad_hashes() {
    let foreign_prefix = format!("/{}/store/", "nix");
    let foreign_path = format!("{foreign_prefix}01xldjq2qkr0xamww5id6w6mmmyjgj53-verus");
    let bad_cases = [
        foreign_path,
        format!("{MANTLE_NATIVE_STORE_PREFIX}9bcef4ef1df6f8b5ed6c746dbc9bc434-../escape"),
        format!("{MANTLE_NATIVE_STORE_PREFIX}9bcef4ef1df6f8b5ed6c746dbc9bc434-foo/bar"),
        format!("{MANTLE_NATIVE_STORE_PREFIX}9bcef4ef1df6f8b5ed6c746dbc9bc434-foo\0bar"),
        format!("{MANTLE_NATIVE_STORE_PREFIX}9BCEF4EF1DF6F8B5ED6C746DBC9BC434-upper"),
        format!("{MANTLE_NATIVE_STORE_PREFIX}9bcef4ef1df6f8b5ed6c746dbc9bc434--leading-dash"),
        format!("{MANTLE_NATIVE_STORE_PREFIX}9bcef4ef1df6f8b5ed6c746dbc9bc434-.leading-dot"),
        format!("{MANTLE_NATIVE_STORE_PREFIX}short-pkg"),
        format!("{MANTLE_NATIVE_STORE_PREFIX}9bcef4ef1df6f8b5ed6c746dbc9bc434-"),
        format!("{MANTLE_NATIVE_STORE_PREFIX}9bcef4ef1df6f8b5ed6c746dbc9bc434-bad$name"),
        format!(
            "{MANTLE_NATIVE_STORE_PREFIX}9bcef4ef1df6f8b5ed6c746dbc9bc434-{}",
            "a".repeat(129)
        ),
    ];
    for case in bad_cases {
        let err = parse_mantle_store_entry_path(&case).expect_err("must reject invalid path");
        assert!(
            matches!(err, MantleError::StorePathInvalid(_)),
            "unexpected error for `{case}`: {err}"
        );
    }
}

#[test]
fn mantle_prov_v1_validates_all_hw_roots_and_rejects_tamper() {
    let artifact_digest = *blake3::hash(b"NPKG\x03\x00\x00\x00noble-test-payload").as_bytes();
    let pubkey = [0x42u8; 32];
    let signature = [0xa5u8; 64];

    for hw in [
        MantleHwRootOfTrust::Tpm2,
        MantleHwRootOfTrust::AppleM1n1,
        MantleHwRootOfTrust::SwEphemeral,
    ] {
        let header = MantleProvV1Header {
            version: MANTLE_PROV_V1_VERSION,
            artifact_blake3: artifact_digest,
            hw_root_of_trust: hw,
            ed25519_pubkey: pubkey,
            ed25519_signature: signature,
        };
        let encoded = header
            .encode_canonical_bytes()
            .expect("encode MANTLEPROV01");
        assert_eq!(encoded.len(), MANTLE_PROV_V1_ENCODED_LEN);

        let parsed =
            parse_mantle_prov_v1_structural(&encoded, &artifact_digest).expect("parse valid");
        assert_eq!(parsed.version(), MANTLE_PROV_V1_VERSION);
        assert_eq!(parsed.artifact_blake3(), &artifact_digest);
        assert_eq!(parsed.hw_root_of_trust(), hw);
        assert_eq!(parsed.ed25519_pubkey(), &pubkey);
        assert_eq!(parsed.ed25519_signature(), &signature);
    }

    let valid = MantleProvV1Header {
        version: MANTLE_PROV_V1_VERSION,
        artifact_blake3: artifact_digest,
        hw_root_of_trust: MantleHwRootOfTrust::Tpm2,
        ed25519_pubkey: pubkey,
        ed25519_signature: signature,
    }
    .encode_canonical_bytes()
    .expect("encode baseline");

    let mut bad_digest = artifact_digest;
    bad_digest[31] ^= 0x01;
    assert!(matches!(
        parse_mantle_prov_v1_structural(&valid, &bad_digest),
        Err(MantleError::ProvenanceInvalid(_))
    ));

    let mut bad_magic = valid;
    bad_magic[11] = b'2';
    assert!(matches!(
        parse_mantle_prov_v1_structural(&bad_magic, &artifact_digest),
        Err(MantleError::ProvenanceInvalid(_))
    ));

    let mut bad_ver = valid;
    bad_ver[12] = 2;
    assert!(matches!(
        parse_mantle_prov_v1_structural(&bad_ver, &artifact_digest),
        Err(MantleError::ProvenanceInvalid(_))
    ));

    let mut bad_hw = valid;
    bad_hw[48..52].copy_from_slice(b"fake");
    assert!(matches!(
        parse_mantle_prov_v1_structural(&bad_hw, &artifact_digest),
        Err(MantleError::ProvenanceInvalid(_))
    ));

    let mut zero_pk = valid;
    zero_pk[64..96].fill(0);
    assert!(matches!(
        parse_mantle_prov_v1_structural(&zero_pk, &artifact_digest),
        Err(MantleError::ProvenanceInvalid(_))
    ));

    let mut zero_sig = valid;
    zero_sig[96..160].fill(0);
    assert!(matches!(
        parse_mantle_prov_v1_structural(&zero_sig, &artifact_digest),
        Err(MantleError::ProvenanceInvalid(_))
    ));

    let mut trailing = valid.to_vec();
    trailing.push(0x00);
    assert!(matches!(
        parse_mantle_prov_v1_structural(&trailing, &artifact_digest),
        Err(MantleError::ProvenanceInvalid(_))
    ));
}

#[test]
fn mantle_iroh_blob_ticket_ref_parses_node_addr_and_rejects_trailing_hash_smuggling() {
    let endpoint_id = [0x7bu8; 32];
    let npkg_digest = *blake3::hash(b"NPKG\x03\x00\x00\x00iroh-ticket-bound").as_bytes();
    let ticket = encode_mantle_blob_ticket_v0_raw(&endpoint_id, &npkg_digest)
        .expect("encode canonical v0 raw BlobTicket");
    assert!(ticket.starts_with("blob"));

    let verified = parse_mantle_blob_ticket_ref(&ticket, &npkg_digest).expect("verify ticket");
    assert_eq!(verified.ticket_str(), ticket);
    assert_eq!(verified.endpoint_id(), &endpoint_id);
    assert_eq!(verified.npkg_blake3(), &npkg_digest);

    // Positive test: valid postcard NodeAddr with relay_url + IPv4 + IPv6 direct_addresses.
    let mut full_wire = Vec::new();
    full_wire.push(0x00); // Variant0
    full_wire.extend_from_slice(&endpoint_id);
    full_wire.push(0x01); // relay_url = Some
    let relay = b"https://relay.example.org/";
    full_wire.push(relay.len() as u8);
    full_wire.extend_from_slice(relay);
    full_wire.push(0x02); // direct_addresses len = 2
    full_wire.push(0x00); // SocketAddr::V4
    full_wire.extend_from_slice(&[127, 0, 0, 1]);
    full_wire.extend_from_slice(&[0xc1, 0x23]); // varint u16 port = 4545
    full_wire.push(0x01); // SocketAddr::V6
    full_wire.extend_from_slice(&[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
    full_wire.push(0x50); // varint u16 port = 80
    full_wire.push(0x00); // BlobFormat::Raw
    full_wire.extend_from_slice(&npkg_digest);
    let full_ticket = format!("blob{}", encode_base32_lower_nopad_test(&full_wire));
    let full_parsed =
        parse_mantle_blob_ticket_ref(&full_ticket, &npkg_digest).expect("valid full NodeAddr");
    assert_eq!(full_parsed.npkg_blake3(), &npkg_digest);

    // P1 #1 Negative test: 101-byte trailing-hash smuggling exploit MUST be rejected fail-closed!
    // Layout: 0x00 || endpoint(32) || 0x00 || 0x00 || 0x00 || EVIL_HASH(32) || 0x00 || EXPECTED_HASH(32)
    let evil_hash = [0xeeu8; 32];
    let mut smuggled = Vec::with_capacity(101);
    smuggled.push(0x00);
    smuggled.extend_from_slice(&endpoint_id);
    smuggled.push(0x00); // relay_url = None
    smuggled.push(0x00); // direct_addresses = 0
    smuggled.push(0x00); // real BlobFormat::Raw
    smuggled.extend_from_slice(&evil_hash); // real hash read by iroh-blobs!
    smuggled.push(0x00); // fake trailing BlobFormat::Raw
    smuggled.extend_from_slice(&npkg_digest); // fake trailing expected hash!
    assert_eq!(smuggled.len(), 101);
    let smuggled_ticket = format!("blob{}", encode_base32_lower_nopad_test(&smuggled));
    assert!(matches!(
        parse_mantle_blob_ticket_ref(&smuggled_ticket, &npkg_digest),
        Err(MantleError::BlobTicketInvalid(_))
    ));

    // 1-bit digest mismatch fails closed.
    let mut other_digest = npkg_digest;
    other_digest[0] ^= 0x80;
    assert!(matches!(
        parse_mantle_blob_ticket_ref(&ticket, &other_digest),
        Err(MantleError::BlobTicketInvalid(_))
    ));

    // Wrong prefix fails closed.
    let bad_prefix = ticket.replacen("blob", "node", 1);
    assert!(matches!(
        parse_mantle_blob_ticket_ref(&bad_prefix, &npkg_digest),
        Err(MantleError::BlobTicketInvalid(_))
    ));

    // Uppercase non-canonical base32 fails closed.
    let upper = format!("blob{}", ticket[4..].to_ascii_uppercase());
    assert!(matches!(
        parse_mantle_blob_ticket_ref(&upper, &npkg_digest),
        Err(MantleError::BlobTicketInvalid(_))
    ));
}

#[test]
fn mantle_repo_manifest_summary_enforces_zero_nix_policy() {
    let valid_json = br#"{
      "schema": "mantle.repo.v1",
      "repo": { "org": "OnixResearch", "name": "noble-lang" },
      "devShell": { "schema": "mantle.devshell.v1", "nix_invocations_allowed": 0 },
      "packages": { "noble-pcc": { "store_prefix": "/mantle/store" } },
      "checks": {
        "tcb_hygiene": { "command": ["cargo", "xtask", "check-tcb-hygiene"], "nix_invocations_cap": 0 },
        "zero_posix": { "command": ["cargo", "xtask", "check-zero-posix"], "nix_invocations_cap": 0 }
      }
    }"#;
    let summary = parse_and_validate_mantle_repo_manifest_json(valid_json)
        .expect("valid zero-Nix mantle.repo.v1");
    assert_eq!(summary.schema(), MANTLE_REPO_MANIFEST_SCHEMA_V1);
    assert_eq!(summary.repo_name(), Some("noble-lang"));
    assert_eq!(summary.devshell_nix_invocations_allowed(), 0);
    assert_eq!(summary.check_names(), &["tcb_hygiene", "zero_posix"]);
    assert_eq!(summary.package_names(), &["noble-pcc"]);

    // Missing or wrong devShell.schema fails closed.
    let bad_devshell_schema = br#"{
      "schema": "mantle.repo.v1",
      "devShell": { "schema": "mantle.devshell.v0", "nix_invocations_allowed": 0 },
      "checks": { "ok": { "command": ["cargo", "test"], "nix_invocations_cap": 0 } }
    }"#;
    assert!(matches!(
        parse_and_validate_mantle_repo_manifest_json(bad_devshell_schema),
        Err(MantleError::RepoManifestInvalid(_))
    ));

    // Empty checks map fails closed.
    let empty_checks = br#"{
      "schema": "mantle.repo.v1",
      "devShell": { "schema": "mantle.devshell.v1", "nix_invocations_allowed": 0 },
      "checks": {}
    }"#;
    assert!(matches!(
        parse_and_validate_mantle_repo_manifest_json(empty_checks),
        Err(MantleError::RepoManifestInvalid(_))
    ));

    // Non-zero devShell nix_invocations_allowed fails closed.
    let bad_devshell = br#"{
      "schema": "mantle.repo.v1",
      "devShell": { "schema": "mantle.devshell.v1", "nix_invocations_allowed": 1 },
      "checks": { "ok": { "command": ["cargo", "test"], "nix_invocations_cap": 0 } }
    }"#;
    assert!(matches!(
        parse_and_validate_mantle_repo_manifest_json(bad_devshell),
        Err(MantleError::RepoManifestInvalid(_))
    ));

    // Non-zero check nix_invocations_cap fails closed.
    let bad_cap = br#"{
      "schema": "mantle.repo.v1",
      "devShell": { "schema": "mantle.devshell.v1", "nix_invocations_allowed": 0 },
      "checks": { "leak": { "command": ["cargo", "test"], "nix_invocations_cap": 1 } }
    }"#;
    assert!(matches!(
        parse_and_validate_mantle_repo_manifest_json(bad_cap),
        Err(MantleError::RepoManifestInvalid(_))
    ));

    // Forbidden nix commands in argv[0], nested argv (env nix-build), or sh -c script fail closed.
    for cmd_json in [
        r#"["nix", "build"]"#,
        r#"["nix-build", "."]"#,
        r#"["nix-shell", "-p", "hello"]"#,
        r#"["/usr/bin/nix-build", "."]"#,
        r#"["env", "nix-build", "."]"#,
        r#"["sh", "-c", "echo ok && nix-shell -p foo"]"#,
    ] {
        let bad_cmd = format!(
            r#"{{
              "schema": "mantle.repo.v1",
              "devShell": {{ "schema": "mantle.devshell.v1", "nix_invocations_allowed": 0 }},
              "checks": {{ "legacy": {{ "command": {cmd_json}, "nix_invocations_cap": 0 }} }}
            }}"#
        );
        assert!(
            matches!(
                parse_and_validate_mantle_repo_manifest_json(bad_cmd.as_bytes()),
                Err(MantleError::RepoManifestInvalid(_))
            ),
            "must reject forbidden command `{cmd_json}`"
        );
    }

    // Wrong schema fails closed.
    let bad_schema = br#"{
      "schema": "mantle.repo.v0",
      "devShell": { "schema": "mantle.devshell.v1", "nix_invocations_allowed": 0 },
      "checks": { "ok": { "command": ["cargo", "test"], "nix_invocations_cap": 0 } }
    }"#;
    assert!(matches!(
        parse_and_validate_mantle_repo_manifest_json(bad_schema),
        Err(MantleError::RepoManifestInvalid(_))
    ));
}

#[cfg(feature = "std")]
mod std_adapter_tests {
    use std::fs;
    #[cfg(unix)]
    use std::os::unix::fs::{symlink, PermissionsExt};
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use noble_store_core::mantle_adapter::{
        publish_npkg_v3_to_mantle_store, resolve_host_mantle_store_entry,
        verify_published_mantle_npkg_v3, MANTLE_NPKG_V3_ARTIFACT_FILE,
        MANTLE_NPKG_V3_PROVENANCE_FILE,
    };
    use noble_store_core::mantle_compat::{
        MantleError, MantleHwRootOfTrust, MantleProvV1Header, MANTLE_PROV_V1_VERSION,
    };

    static SEQ: AtomicU64 = AtomicU64::new(1);

    fn temp_store_dir(label: &str) -> PathBuf {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-mantle-native-{label}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        dir
    }

    #[test]
    fn publish_and_verify_npkg_v3_rejects_tamper_symlinks_insecure_modes_and_non_v3() {
        let store_root = temp_store_dir("publish");
        let npkg_v3 = b"NPKG\x03\x00\x00\x00sample-verified-npkg-v3-payload-bytes";
        let expected_blake3 = *blake3::hash(npkg_v3).as_bytes();
        let prov = MantleProvV1Header {
            version: MANTLE_PROV_V1_VERSION,
            artifact_blake3: expected_blake3,
            hw_root_of_trust: MantleHwRootOfTrust::Tpm2,
            ed25519_pubkey: [0x19u8; 32],
            ed25519_signature: [0x88u8; 64],
        }
        .encode_canonical_bytes()
        .expect("encode MANTLEPROV01");

        // Reject retired secondary container magic and legacy v2 magic fail-closed.
        let secondary_magic: [u8; 12] = [
            b'N', b'S', b'T', b'O', 0x01, 0x00, 0x00, 0x00, 0xaa, 0xbb, 0xcc, 0xdd,
        ];
        assert!(matches!(
            publish_npkg_v3_to_mantle_store(&store_root, "retired-pkg", &secondary_magic, None),
            Err(MantleError::CasitaEnvelopeInvalid(_))
        ));
        let legacy_v2 = b"NPKG\x02\x00\x00\x00legacy-v2-payload";
        assert!(matches!(
            publish_npkg_v3_to_mantle_store(&store_root, "legacy-v2", legacy_v2, None),
            Err(MantleError::CasitaEnvelopeInvalid(_))
        ));

        // Reject insecure 0o755 existing store_root fail-closed on Unix.
        #[cfg(unix)]
        {
            let loose_root = temp_store_dir("loose-root");
            fs::create_dir_all(&loose_root).expect("mkdir loose");
            fs::set_permissions(&loose_root, fs::Permissions::from_mode(0o755)).expect("chmod 755");
            assert!(matches!(
                publish_npkg_v3_to_mantle_store(&loose_root, "noble-kernel-v3", npkg_v3, None),
                Err(MantleError::StorePathInvalid(_))
            ));
            let _ = fs::remove_dir_all(&loose_root);
        }

        // Publish valid .npkg v3 with structural MANTLEPROV01 sidecar.
        let published =
            publish_npkg_v3_to_mantle_store(&store_root, "noble-kernel-v3", npkg_v3, Some(&prov))
                .expect("publish valid .npkg v3");
        assert_eq!(published.package_name(), "noble-kernel-v3");
        assert_eq!(published.npkg_blake3().as_bytes(), &expected_blake3);
        assert_eq!(published.npkg_byte_len(), npkg_v3.len() as u64);
        assert!(published.provenance().is_some());

        #[cfg(unix)]
        {
            let mode = fs::symlink_metadata(published.entry_dir())
                .expect("stat entry dir")
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(mode, 0o700, "published entry dir must enforce 0o700 mode");

            // Weakening entry_dir permissions to 0o755 must fail verification.
            fs::set_permissions(published.entry_dir(), fs::Permissions::from_mode(0o755))
                .expect("chmod 755 entry");
            assert!(matches!(
                verify_published_mantle_npkg_v3(published.entry_dir(), &expected_blake3),
                Err(MantleError::StorePathInvalid(_))
            ));
            fs::set_permissions(published.entry_dir(), fs::Permissions::from_mode(0o700))
                .expect("restore 700 entry");
        }

        // Idempotent re-publish succeeds and matches.
        let republished =
            publish_npkg_v3_to_mantle_store(&store_root, "noble-kernel-v3", npkg_v3, Some(&prov))
                .expect("idempotent re-publish");
        assert_eq!(republished, published);

        // Fresh re-verification succeeds.
        let verified = verify_published_mantle_npkg_v3(published.entry_dir(), &expected_blake3)
            .expect("verify published .npkg v3");
        assert_eq!(verified, published);

        // 1-bit tamper on provenance sidecar must fail closed.
        let prov_path = published.entry_dir().join(MANTLE_NPKG_V3_PROVENANCE_FILE);
        let mut tampered_prov = fs::read(&prov_path).expect("read prov");
        tampered_prov[100] ^= 0x01;
        fs::write(&prov_path, &tampered_prov).expect("write tampered prov");
        assert!(matches!(
            verify_published_mantle_npkg_v3(published.entry_dir(), &expected_blake3),
            Err(MantleError::ProvenanceInvalid(_))
        ));
        fs::write(&prov_path, prov).expect("restore prov");

        // 1-bit tamper on artifact.npkg must fail closed.
        let art_path = published.entry_dir().join(MANTLE_NPKG_V3_ARTIFACT_FILE);
        let mut tampered_art = fs::read(&art_path).expect("read art");
        let last = tampered_art.len() - 1;
        tampered_art[last] ^= 0x01;
        fs::write(&art_path, &tampered_art).expect("write tampered art");
        assert!(matches!(
            verify_published_mantle_npkg_v3(published.entry_dir(), &expected_blake3),
            Err(MantleError::CasitaEnvelopeInvalid(_))
        ));

        // Symlink swap attack on artifact.npkg must fail closed.
        #[cfg(unix)]
        {
            let decoy = store_root.join("decoy.npkg");
            fs::write(&decoy, npkg_v3).expect("write decoy");
            fs::remove_file(&art_path).expect("remove art");
            symlink(&decoy, &art_path).expect("symlink art");
            assert!(matches!(
                verify_published_mantle_npkg_v3(published.entry_dir(), &expected_blake3),
                Err(MantleError::CasitaEnvelopeInvalid(_))
            ));
        }

        let _ = fs::remove_dir_all(&store_root);
    }

    #[test]
    fn resolve_host_mantle_store_entry_prefers_exact_and_rejects_symlinks() {
        let store_root = temp_store_dir("resolve");
        fs::create_dir_all(&store_root).expect("create root");
        let lib_dir = store_root.join("00000000000000000000000000000001-clang-21.1.8-lib");
        let exact_dir = store_root.join("ffffffffffffffffffffffffffffffff-clang-21.1.8");
        let doc_dir = store_root.join("00000000000000000000000000000002-clang-21.1.8-doc");
        let drv_file = store_root.join("00000000000000000000000000000003-clang-21.1.8.drv");
        fs::create_dir_all(&lib_dir).expect("mkdir lib");
        fs::create_dir_all(&exact_dir).expect("mkdir exact");
        fs::create_dir_all(&doc_dir).expect("mkdir doc");
        fs::write(&drv_file, b"drv").expect("write drv");

        let resolved = resolve_host_mantle_store_entry(&store_root, "clang-21.1.8")
            .expect("resolve clang-21.1.8");
        assert_eq!(resolved.as_deref(), Some(exact_dir.as_path()));

        #[cfg(unix)]
        {
            let sym_entry = store_root.join("00000000000000000000000000000004-evil-pkg");
            symlink(&exact_dir, &sym_entry).expect("create symlink entry");
            assert!(matches!(
                resolve_host_mantle_store_entry(&store_root, "evil-pkg"),
                Err(MantleError::StorePathInvalid(_))
            ));
        }

        let _ = fs::remove_dir_all(&store_root);
    }

    #[test]
    fn repo_manifest_rejects_shell_c_clusters_commands_and_redirections() {
        for bad_cmd in [
            r#"["sh", "-ec", "echo ok && nix build"]"#,
            r#"["sh", "-ce", "nix-shell"]"#,
            r#"["nu", "--commands", "nix build"]"#,
            r#"["nu", "--commands=nix build"]"#,
            r#"["sh", "--command=nix-build"]"#,
            r#"["sh", "-c", "nix>/dev/null"]"#,
        ] {
            let json = format!(
                r#"{{
                  "schema": "mantle.repo.v1",
                  "devShell": {{ "schema": "mantle.devshell.v1", "nix_invocations_allowed": 0 }},
                  "checks": {{
                    "sneaky": {{ "command": {bad_cmd}, "nix_invocations_cap": 0 }}
                  }}
                }}"#
            );
            assert!(
                matches!(
                    noble_store_core::mantle_compat::parse_and_validate_mantle_repo_manifest_json(
                        json.as_bytes()
                    ),
                    Err(MantleError::RepoManifestInvalid(_))
                ),
                "expected rejection for {bad_cmd}"
            );
        }
    }
}
