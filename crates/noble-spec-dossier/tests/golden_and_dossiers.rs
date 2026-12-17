#![forbid(unsafe_code)]
//! Golden canonicalization vector suite (`fixtures/identity-canonicalization-golden.json`)
//! and full 23-file committed dossier verification under `tools/noble-spec-dossier/dossiers/`.

use std::fs;
use std::path::{Path, PathBuf};

use serde_json::{json, Value};

use noble_spec_dossier::canon::{
    blake3_domain, blake3_hex, bytes_to_hex, canonical_blake3_domain_str, canonicalize_json_str,
    parse_canon_json,
};
use noble_spec_dossier::dossier::{
    verify_dossier_file, verify_dossier_str, VerifyDossierOptions,
};
use noble_spec_dossier::identity::{
    build_impl_cert, compute_abi_id, compute_contract_id, compute_repr_id, compute_spec_id_v1,
    compute_spec_id_v2_inline, parse_typed_envelope, AbiInput, ContractInput, ImplCertInput,
    ReprDescriptor, SpecBindingKind, SpecV1Input, SpecV2InlineInput, DOMAIN_ABI, DOMAIN_CONTRACT,
    DOMAIN_SPEC_V1, DOMAIN_SPEC_V2,
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

fn load_golden() -> Value {
    let path = repo_root().join("fixtures/identity-canonicalization-golden.json");
    let raw = fs::read_to_string(&path).expect("read identity-canonicalization-golden.json");
    serde_json::from_str(&raw).expect("parse golden json")
}

#[test]
fn golden_positive_vectors_10_of_10_bit_for_bit() {
    let golden = load_golden();
    let vectors = golden["positive_vectors"]
        .as_array()
        .expect("positive_vectors array");
    assert_eq!(vectors.len(), 10, "expected 10 positive vectors");

    for vec in vectors {
        let id = vec["id"].as_str().expect("id");
        let raw_input = vec["raw_input_json"].as_str().expect("raw_input_json");
        let domain = vec["domain"].as_str().expect("domain");
        let expected_canon = vec["canonical_json"].as_str().expect("canonical_json");
        let expected_hex = vec["canonical_utf8_hex"]
            .as_str()
            .expect("canonical_utf8_hex");
        let expected_raw_b3 = vec["raw_blake3"].as_str().expect("raw_blake3");
        let expected_dom_b3 = vec["domain_blake3"].as_str().expect("domain_blake3");

        let canon = canonicalize_json_str(raw_input)
            .unwrap_or_else(|e| panic!("positive vector `{id}` failed: {e}"));
        assert_eq!(
            canon.as_str(),
            expected_canon,
            "canonical_json mismatch on `{id}`"
        );
        assert_eq!(
            bytes_to_hex(canon.as_bytes()),
            expected_hex,
            "canonical_utf8_hex mismatch on `{id}`"
        );
        assert_eq!(
            blake3_hex(canon.as_bytes()).as_str(),
            expected_raw_b3,
            "raw_blake3 mismatch on `{id}`"
        );
        let dom_b3 = canonical_blake3_domain_str(domain, raw_input)
            .unwrap_or_else(|e| panic!("domain hash failed on `{id}`: {e}"));
        assert_eq!(
            dom_b3.as_str(),
            expected_dom_b3,
            "domain_blake3 mismatch on `{id}`"
        );
    }
}

#[test]
fn golden_four_layer_and_v2_inline_and_repr_bit_for_bit() {
    let golden = load_golden();
    let fl = &golden["four_layer_golden"];

    // 1. spec_v1
    let spec_v1_in: SpecV1Input =
        serde_json::from_value(fl["spec_v1"]["input"].clone()).expect("spec_v1 input");
    let spec_v1 = compute_spec_id_v1(&spec_v1_in).expect("compute_spec_id_v1");
    assert_eq!(
        spec_v1.canonical_json.as_str(),
        fl["spec_v1"]["canonical_json"].as_str().unwrap()
    );
    assert_eq!(
        spec_v1.spec_id.as_str(),
        fl["spec_v1"]["spec_id"].as_str().unwrap()
    );

    // 2. spec_v2_inline
    let v2 = &fl["spec_v2_inline"];
    let spec_v2 = compute_spec_id_v2_inline(&SpecV2InlineInput {
        pure_spec_ast: json!({
            "name": "golden_add",
            "params": ["a", "b"],
            "returns": "Nat"
        }),
        spec_sem_id: "noble-spec-sem/v2:lean-behavioral".to_string(),
        behavioral_spec_source: v2["raw_lean_source"].as_str().unwrap().to_string(),
        expected_behavioral_blake3: Some(
            v2["behavioral_spec_binding"]["canonical_behavioral_spec_blake3"]
                .as_str()
                .unwrap()
                .to_string(),
        ),
    })
    .expect("compute_spec_id_v2_inline");
    assert_eq!(
        spec_v2.canonical_behavioral_spec_source.as_deref(),
        v2["canonical_lean_source"].as_str()
    );
    assert_eq!(
        spec_v2.canonical_json.as_str(),
        v2["canonical_json"].as_str().unwrap()
    );
    assert_eq!(spec_v2.spec_id.as_str(), v2["spec_id"].as_str().unwrap());

    // 3. contract + sparse-grade invariance
    let contract_in: ContractInput =
        serde_json::from_value(fl["contract"]["input"].clone()).expect("contract input");
    let contract = compute_contract_id(&contract_in).expect("compute_contract_id");
    assert_eq!(
        contract.canonical_json.as_str(),
        fl["contract"]["canonical_json"].as_str().unwrap()
    );
    assert_eq!(
        contract.contract_id.as_str(),
        fl["contract"]["contract_id"].as_str().unwrap()
    );

    let sparse_in: ContractInput =
        serde_json::from_value(fl["contract"]["sparse_equivalent_input"].clone())
            .expect("sparse contract input");
    let sparse = compute_contract_id(&sparse_in).expect("compute sparse contract_id");
    assert_eq!(sparse.contract_id, contract.contract_id);
    assert_eq!(sparse.canonical_json, contract.canonical_json);

    // 4. abi
    let abi_in: AbiInput = serde_json::from_value(fl["abi"]["input"].clone()).expect("abi input");
    let abi = compute_abi_id(&abi_in).expect("compute_abi_id");
    assert_eq!(
        abi.canonical_json.as_str(),
        fl["abi"]["canonical_json"].as_str().unwrap()
    );
    assert_eq!(abi.abi_id.as_str(), fl["abi"]["abi_id"].as_str().unwrap());

    // 5. repr
    let repr_in: ReprDescriptor =
        serde_json::from_value(fl["repr"]["input"].clone()).expect("repr input");
    let repr = compute_repr_id(&repr_in).expect("compute_repr_id");
    assert_eq!(
        repr.canonical_json.as_str(),
        fl["repr"]["canonical_json"].as_str().unwrap()
    );
    assert_eq!(
        repr.repr_id.as_str(),
        fl["repr"]["repr_id"].as_str().unwrap()
    );

    // 6. impl_cert
    let cert_in: ImplCertInput =
        serde_json::from_value(fl["impl_cert"]["input"].clone()).expect("impl_cert input");
    let cert = build_impl_cert(&cert_in).expect("build_impl_cert");
    assert_eq!(
        cert.canonical_json.as_str(),
        fl["impl_cert"]["canonical_json"].as_str().unwrap()
    );
    assert_eq!(
        cert.impl_cert_blake3.as_str(),
        fl["impl_cert"]["impl_cert_blake3"].as_str().unwrap()
    );
}

#[test]
fn golden_committed_dossier_vectors_10_of_10() {
    let golden = load_golden();
    let root = repo_root();
    let vectors = golden["committed_dossier_vectors"]
        .as_array()
        .expect("committed_dossier_vectors array");
    assert_eq!(vectors.len(), 10, "expected 10 committed dossier vectors");

    for vec in vectors {
        let rel = vec["dossier_path"].as_str().expect("dossier_path");
        let expected_schema = vec["dossier_schema"].as_str().expect("dossier_schema");
        let expected_spec_domain = vec["spec_domain"].as_str().expect("spec_domain");
        let expected_spec_id = vec["spec_id"].as_str().expect("spec_id");
        let expected_contract_id = vec["contract_id"].as_str().expect("contract_id");
        let expected_abi_id = vec["first_abi_id"].as_str().expect("first_abi_id");
        let expected_dossier_b3 = vec["dossier_blake3"].as_str().expect("dossier_blake3");
        let expected_spec_bytes = vec["spec_canonical_json_bytes"].as_u64().unwrap() as usize;
        let expected_contract_bytes =
            vec["contract_canonical_json_bytes"].as_u64().unwrap() as usize;

        let full_path = root.join(rel);
        let raw = fs::read_to_string(&full_path).expect("read committed dossier");
        let parsed: Value = serde_json::from_str(&raw).expect("parse dossier");

        let spec_raw = parsed["spec_canonical_json"].as_str().expect("spec_canonical_json");
        let contract_raw = parsed["contract_canonical_json"]
            .as_str()
            .expect("contract_canonical_json");
        let abi_raw = parsed["abi_canonical_json"].as_str().expect("abi_canonical_json");

        assert_eq!(spec_raw.len(), expected_spec_bytes, "spec bytes on {rel}");
        assert_eq!(
            contract_raw.len(),
            expected_contract_bytes,
            "contract bytes on {rel}"
        );
        // Verify canonical round-trip on embedded canonical strings
        assert_eq!(
            canonicalize_json_str(spec_raw)
                .expect("strict canon spec")
                .as_str(),
            spec_raw,
            "spec_canonical_json not canonical on {rel}"
        );
        assert_eq!(
            canonicalize_json_str(contract_raw)
                .expect("strict canon contract")
                .as_str(),
            contract_raw,
            "contract_canonical_json not canonical on {rel}"
        );
        assert_eq!(
            canonicalize_json_str(abi_raw)
                .expect("strict canon abi")
                .as_str(),
            abi_raw,
            "abi_canonical_json not canonical on {rel}"
        );

        let allow_legacy = expected_spec_domain == DOMAIN_SPEC_V1;
        let verified = verify_dossier_file(
            &full_path,
            &VerifyDossierOptions {
                repo_root: &root,
                allow_legacy_v1: allow_legacy,
                approval_record: None,
            },
        )
        .unwrap_or_else(|e| panic!("verify_dossier_file failed on {rel}: {e:?}"));

        assert_eq!(verified.dossier_schema(), expected_schema, "schema on {rel}");
        assert_eq!(verified.spec_id().as_str(), expected_spec_id, "spec_id on {rel}");
        assert_eq!(
            verified.contract_id().as_str(),
            expected_contract_id,
            "contract_id on {rel}"
        );
        assert_eq!(
            verified.abi_id().map(|h| h.as_str()),
            Some(expected_abi_id),
            "first_abi_id on {rel}"
        );
        assert_eq!(
            verified.dossier_blake3().as_str(),
            expected_dossier_b3,
            "dossier_blake3 on {rel}"
        );
    }
}

#[test]
fn golden_negative_vectors_27_of_27_exact_error_codes() {
    let golden = load_golden();
    let vectors = golden["negative_vectors"]
        .as_array()
        .expect("negative_vectors array");
    assert_eq!(vectors.len(), 27, "expected 27 negative vectors");

    for vec in vectors {
        let id = vec["id"].as_str().expect("id");
        let raw_input = vec["raw_input_json"].as_str().expect("raw_input_json");
        let expected_code = vec["expected_error_code"]
            .as_str()
            .expect("expected_error_code");
        let category = vec["category"].as_str().expect("category");

        let actual_code: String = if category == "invalid_domain" {
            let domain = vec["domain"].as_str().expect("domain");
            let err = canonical_blake3_domain_str(domain, raw_input)
                .expect_err(&format!("expected invalid_domain error on `{id}`"));
            err.code.as_str().to_string()
        } else if let Some(env_type) = vec.get("envelope_type").and_then(Value::as_str) {
            match env_type {
                "AbiInput" => {
                    let res = parse_typed_envelope::<AbiInput>(raw_input)
                        .and_then(|inp| compute_abi_id(&inp));
                    let err = res.expect_err(&format!("expected AbiInput error on `{id}`"));
                    err.code
                }
                "ImplCertInput" => {
                    let res = parse_typed_envelope::<ImplCertInput>(raw_input)
                        .and_then(|inp| build_impl_cert(&inp));
                    let err = res.expect_err(&format!("expected ImplCertInput error on `{id}`"));
                    err.code
                }
                other => panic!("unexpected envelope_type `{other}` on `{id}`"),
            }
        } else {
            let err = parse_canon_json(raw_input)
                .expect_err(&format!("expected canonicalization error on `{id}`"));
            err.code.as_str().to_string()
        };

        assert_eq!(
            actual_code, expected_code,
            "negative vector `{id}` ({category}) produced wrong error code"
        );
    }
}

#[test]
fn all_23_committed_dossier_files_verify_with_unchanged_frozen_identities() {
    let root = repo_root();
    let dossiers_dir = root.join("tools/noble-spec-dossier/dossiers");

    let mut all_json_files = Vec::new();
    for entry in fs::read_dir(&dossiers_dir).expect("read dossiers dir") {
        let path = entry.expect("dir entry").path();
        if path.is_file() && path.extension().and_then(|e| e.to_str()) == Some("json") {
            all_json_files.push(path);
        } else if path.is_dir() {
            let sub = path.join("dossier.json");
            if sub.is_file() {
                all_json_files.push(sub);
            }
        }
    }
    all_json_files.sort();
    assert_eq!(
        all_json_files.len(),
        23,
        "expected exactly 23 JSON files under tools/noble-spec-dossier/dossiers/"
    );

    let mut v2_count = 0usize;
    let mut v1_count = 0usize;
    let mut standalone_count = 0usize;
    let mut approval_count = 0usize;
    let mut erratum_count = 0usize;

    for path in &all_json_files {
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if name.ends_with(".approval.json") || name.ends_with(".lms-approval.json") {
            // Verify detached approval binds cleanly to r5-composed-auth-nvme.v1.json
            let raw_ap = fs::read_to_string(path).expect("read approval");
            let ap_val = parse_canon_json(&raw_ap)
                .expect("strict canon approval")
                .to_serde_value();
            let target_path = dossiers_dir.join("r5-composed-auth-nvme.v1.json");
            let verified = verify_dossier_file(
                &target_path,
                &VerifyDossierOptions {
                    repo_root: &root,
                    allow_legacy_v1: true,
                    approval_record: Some(&ap_val),
                },
            )
            .expect("verify dossier with real detached approval");
            // Unsigned or pubkey-unverified detached approval MUST NOT mint human_approved=true
            // (P1-13: human_approved=true requires cryptographic_signature_verified=true).
            assert!(
                !verified.human_approved(),
                "unverified detached approval `{name}` MUST NOT mark human_approved=true without pubkey"
            );
            assert!(!verified.human_approval().cryptographic_signature_verified());
            assert_eq!(
                verified.human_approval().approved_by(),
                Some("Britton")
            );
            assert!(verified.human_approval().reason().is_some());
            approval_count += 1;
            continue;
        }

        if name.ends_with(".erratum.json") {
            let raw_err = fs::read_to_string(path).expect("read erratum");
            let err_val: Value = serde_json::from_str(&raw_err).expect("parse erratum");
            assert_eq!(
                err_val["schema"].as_str(),
                Some("noble-spec-dossier-erratum/v1")
            );
            let target_rel = err_val["target_dossier_path"]
                .as_str()
                .expect("target_dossier_path");
            let target_verified = verify_dossier_file(
                &root.join(target_rel),
                &VerifyDossierOptions {
                    repo_root: &root,
                    allow_legacy_v1: true,
                    approval_record: None,
                },
            )
            .expect("verify erratum target dossier");
            assert_eq!(
                err_val["target_dossier_blake3"].as_str(),
                Some(target_verified.dossier_blake3().as_str())
            );
            assert_eq!(
                err_val["target_spec_id"].as_str(),
                Some(target_verified.spec_id().as_str())
            );
            assert_eq!(
                err_val["target_contract_id"].as_str(),
                Some(target_verified.contract_id().as_str())
            );
            assert_eq!(
                err_val["target_abi_id"].as_str(),
                target_verified.abi_id().map(|h| h.as_str())
            );
            erratum_count += 1;
            continue;
        }

        // Standard v2, v1, or standalone parser dossier
        let strict_res = verify_dossier_file(
            path,
            &VerifyDossierOptions {
                repo_root: &root,
                allow_legacy_v1: false,
                approval_record: None,
            },
        );
        match strict_res {
            Ok(v) => {
                assert_eq!(v.spec_binding_kind(), SpecBindingKind::BehavioralLeanV2);
                assert!(v.behavioral_spec_verified());
                assert!(v.corpus_mutation_kill_rate_100());
                assert!(!v.human_approved());
                v2_count += 1;
            }
            Err(fail) => {
                assert_eq!(
                    fail.code, "E_SPEC_MISSING_BEHAVIORAL_BINDING",
                    "legacy dossier `{}` failed strict check with unexpected code: {:?}",
                    path.display(),
                    fail
                );
                let legacy_ok = verify_dossier_file(
                    path,
                    &VerifyDossierOptions {
                        repo_root: &root,
                        allow_legacy_v1: true,
                        approval_record: None,
                    },
                )
                .unwrap_or_else(|e| {
                    panic!(
                        "legacy dossier `{}` failed even with allow_legacy_v1=true: {e:?}",
                        path.display()
                    )
                });
                assert_eq!(
                    legacy_ok.spec_binding_kind(),
                    SpecBindingKind::LegacyV1ConfigOnly
                );
                assert!(!legacy_ok.behavioral_spec_verified());
                if legacy_ok.dossier_schema() == "standalone-parser-dossier/v2" {
                    standalone_count += 1;
                } else {
                    v1_count += 1;
                }
            }
        }
    }

    assert_eq!(v2_count, 7, "expected 7 v2 behavioral dossiers");
    assert_eq!(v1_count, 11, "expected 11 v1 wrapped dossiers");
    assert_eq!(standalone_count, 2, "expected 2 standalone parser dossiers");
    assert_eq!(approval_count, 2, "expected 2 detached approval files");
    assert_eq!(erratum_count, 1, "expected 1 erratum file");
    assert_eq!(
        v2_count + v1_count + standalone_count + approval_count + erratum_count,
        23
    );
}

#[test]
fn negative_controls_unsupported_version_and_tampered_layers() {
    let root = repo_root();

    // Unsupported outer artifact version -> fail closed
    let bad_outer = r#"{"schema":"noble-frozen-spec-dossier-artifact/v99","dossier":{"schema":"noble-spec-dossier/v2"}}"#;
    let err = verify_dossier_str(
        bad_outer,
        &VerifyDossierOptions {
            repo_root: &root,
            allow_legacy_v1: true,
            approval_record: None,
        },
    )
    .expect_err("unsupported artifact schema must fail closed");
    assert_eq!(err.code, "E_CERT_INVALID_STEP");

    // Unsupported inner dossier version -> fail closed
    let bad_inner = r#"{"schema":"noble-spec-dossier/v99","dossier_blake3":"0000000000000000000000000000000000000000000000000000000000000000"}"#;
    let err2 = verify_dossier_str(
        bad_inner,
        &VerifyDossierOptions {
            repo_root: &root,
            allow_legacy_v1: true,
            approval_record: None,
        },
    )
    .expect_err("unsupported dossier schema must fail closed");
    assert_eq!(err2.code, "E_CERT_INVALID_STEP");

    // Missing file -> fail closed
    let missing_err = verify_dossier_file(
        &root.join("tools/noble-spec-dossier/dossiers/does-not-exist.v9.json"),
        &VerifyDossierOptions {
            repo_root: &root,
            allow_legacy_v1: true,
            approval_record: None,
        },
    )
    .expect_err("missing dossier file must fail closed");
    assert_eq!(missing_err.code, "E_CERT_INVALID_STEP");

    // Domain separation sanity
    let h1 = blake3_domain(DOMAIN_SPEC_V1, b"{}").unwrap();
    let h2 = blake3_domain(DOMAIN_SPEC_V2, b"{}").unwrap();
    let h3 = blake3_domain(DOMAIN_CONTRACT, b"{}").unwrap();
    let h4 = blake3_domain(DOMAIN_ABI, b"{}").unwrap();
    assert_ne!(h1, h2);
    assert_ne!(h1, h3);
    assert_ne!(h1, h4);
}
