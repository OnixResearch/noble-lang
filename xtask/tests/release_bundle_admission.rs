#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;

use noble_verify_core::pqc_lms::{
    is_dev_ci_lms_pubkey_bytes, shake256_32, LmsPublicKey, LMOTS_P, LMOTS_SHAKE_N32_W8,
    LMS_MAX_LEAVES, LMS_SHAKE_M32_H5,
};
use xtask::release_bundle::{parse_consumer_bundle_args, stage_production_pins};
use xtask::util;

fn build_lms_h5_pubkey_hex(tree_i: [u8; 16], seed: [u8; 32]) -> String {
    let max_leaves = LMS_MAX_LEAVES as usize;
    let mut nodes = vec![[0u8; 32]; max_leaves * 2];
    for q in 0..max_leaves {
        let q_be = (q as u32).to_be_bytes();
        let mut kc_buf = vec![0u8; 22 + LMOTS_P * 32];
        kc_buf[0..16].copy_from_slice(&tree_i);
        kc_buf[16..20].copy_from_slice(&q_be);
        kc_buf[20..22].copy_from_slice(&[0x80, 0x80]);
        for i in 0..LMOTS_P {
            let mut sbuf = [0u8; 55];
            sbuf[0..16].copy_from_slice(&tree_i);
            sbuf[16..20].copy_from_slice(&q_be);
            sbuf[20..22].copy_from_slice(&(i as u16).to_be_bytes());
            sbuf[22] = 0xff;
            sbuf[23..55].copy_from_slice(&seed);
            let mut tmp = shake256_32(&sbuf);
            for j in 0u8..255u8 {
                let mut cbuf = [0u8; 55];
                cbuf[0..16].copy_from_slice(&tree_i);
                cbuf[16..20].copy_from_slice(&q_be);
                cbuf[20..22].copy_from_slice(&(i as u16).to_be_bytes());
                cbuf[22] = j;
                cbuf[23..55].copy_from_slice(&tmp);
                tmp = shake256_32(&cbuf);
            }
            kc_buf[22 + i * 32..22 + (i + 1) * 32].copy_from_slice(&tmp);
        }
        let kc = shake256_32(&kc_buf);
        let mut lbuf = [0u8; 54];
        lbuf[0..16].copy_from_slice(&tree_i);
        lbuf[16..20].copy_from_slice(&((max_leaves + q) as u32).to_be_bytes());
        lbuf[20..22].copy_from_slice(&[0x82, 0x82]);
        lbuf[22..54].copy_from_slice(&kc);
        nodes[max_leaves + q] = shake256_32(&lbuf);
    }
    for r in (1..max_leaves).rev() {
        let mut ibuf = [0u8; 86];
        ibuf[0..16].copy_from_slice(&tree_i);
        ibuf[16..20].copy_from_slice(&(r as u32).to_be_bytes());
        ibuf[20..22].copy_from_slice(&[0x83, 0x83]);
        ibuf[22..54].copy_from_slice(&nodes[2 * r]);
        ibuf[54..86].copy_from_slice(&nodes[2 * r + 1]);
        nodes[r] = shake256_32(&ibuf);
    }
    let mut raw = [0u8; 56];
    raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
    raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
    raw[8..24].copy_from_slice(&tree_i);
    raw[24..56].copy_from_slice(&nodes[1]);
    let pk = LmsPublicKey::from_bytes(&raw).expect("valid LMS public key");
    pk.to_hex()
}

fn make_dev_ci_lms_pubkey_hex() -> String {
    let tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
    let seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
    let pk_hex = build_lms_h5_pubkey_hex(tree_i, seed);
    let pk = LmsPublicKey::from_hex(&pk_hex).expect("parse dev pubkey");
    assert!(
        is_dev_ci_lms_pubkey_bytes(&pk.to_bytes()),
        "test dev key seed must match DEV_CI_LMS_PUBKEY_BLAKE3"
    );
    pk_hex
}

fn make_prod_ceremony_pubkey_hex() -> String {
    let mut raw = [0u8; 56];
    raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
    raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
    raw[8..24].copy_from_slice(b"prod-ceremony-01");
    raw[24..56].copy_from_slice(&[0x7au8; 32]);
    let pk = LmsPublicKey::from_bytes(&raw).expect("valid prod LMS public key");
    assert!(!is_dev_ci_lms_pubkey_bytes(&pk.to_bytes()));
    pk.to_hex()
}

fn minimal_valid_admission_policy_json() -> String {
    let hex32 = "aa".repeat(32);
    format!(
        r#"{{
            "schema": "noble-npkg-v3-admission-policy/v1",
            "symbols": [
                {{
                    "isa": "x86_64-avx2",
                    "symbol": "noble_blake3_compress",
                    "spec_id": "{hex32}",
                    "expected_statement": {{"const": "NobleSpec"}},
                    "code_def": "NobleCode",
                    "code_layout": "flat_u8",
                    "meaning_closure_blake3": "{hex32}"
                }}
            ]
        }}"#
    )
}

#[test]
fn parse_consumer_bundle_args_supports_production_pubkey_and_policy_dir() {
    let args: Vec<String> = [
        "--version",
        "v1.0.0",
        "--lms-pubkey",
        "/ceremony/root-pubkey.json",
        "--admission-policy-dir=/ceremony/policies",
        "--production-release",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    let parsed = parse_consumer_bundle_args(&args, true).expect("parse production args");
    assert_eq!(parsed.version, "v1.0.0");
    assert_eq!(
        parsed.lms_pubkey,
        Some(PathBuf::from("/ceremony/root-pubkey.json"))
    );
    assert_eq!(
        parsed.admission_policy_dir,
        Some(PathBuf::from("/ceremony/policies"))
    );
    assert!(parsed.production_release);

    let err_missing_pk = parse_consumer_bundle_args(&["--production-release".to_string()], true)
        .expect_err("--production-release without --lms-pubkey must fail closed");
    assert!(err_missing_pk.contains("E_PRODUCTION_PUBKEY_REQUIRED"));
}

#[test]
fn stage_production_pins_rejects_dev_key_under_production_release_and_stages_valid_pins() {
    let tmp = util::TempDirGuard::new("release-bundle-prod-pins").expect("temp dir");
    let stage_dir = tmp.path().join("stage");
    fs::create_dir_all(stage_dir.join("pins")).expect("create stage pins");

    let dev_pk_path = tmp.path().join("dev-pk.json");
    let dev_json = format!(
        "{{\"lms_pubkey_hex\":\"{}\"}}\n",
        make_dev_ci_lms_pubkey_hex()
    );
    fs::write(&dev_pk_path, &dev_json).expect("write dev pk json");

    let err_dev = stage_production_pins(&stage_dir, Some(&dev_pk_path), None, true)
        .expect_err("DEV_CI_LMS_PUBKEY_BLAKE3 must be refused under --production-release");
    assert!(
        err_dev.contains("E_RELEASE_DEV_KEY_FORBIDDEN"),
        "expected E_RELEASE_DEV_KEY_FORBIDDEN, got: {err_dev}"
    );

    let prod_pk_path = tmp.path().join("prod-pk.json");
    let prod_json = format!(
        "{{\"lms_pubkey_hex\":\"{}\"}}\n",
        make_prod_ceremony_pubkey_hex()
    );
    fs::write(&prod_pk_path, &prod_json).expect("write prod pk json");

    let pol_dir = tmp.path().join("policies");
    fs::create_dir_all(&pol_dir).expect("create pol dir");
    let pol_json = minimal_valid_admission_policy_json();
    fs::write(pol_dir.join("crypto-admission-policy.json"), &pol_json)
        .expect("write crypto policy");
    fs::write(pol_dir.join("parse-admission-policy.json"), &pol_json)
        .expect("write parse policy");

    stage_production_pins(&stage_dir, Some(&prod_pk_path), Some(&pol_dir), true)
        .expect("valid production pubkey + policy dir must stage cleanly");

    assert_eq!(
        fs::read_to_string(stage_dir.join("pins/root-h10x10-pubkey.json")).expect("read staged pk"),
        prod_json
    );
    assert!(stage_dir
        .join("pins/crypto-admission-policy.json")
        .is_file());
    assert!(stage_dir.join("pins/parse-admission-policy.json").is_file());

    let bad_pol_dir = tmp.path().join("bad-policies");
    fs::create_dir_all(&bad_pol_dir).expect("create bad pol dir");
    fs::write(
        bad_pol_dir.join("crypto-admission-policy.json"),
        "{\"schema\":\"wrong\"}",
    )
    .expect("write bad crypto policy");
    fs::write(bad_pol_dir.join("parse-admission-policy.json"), &pol_json)
        .expect("write parse policy");
    let err_bad_pol =
        stage_production_pins(&stage_dir, Some(&prod_pk_path), Some(&bad_pol_dir), true)
            .expect_err("malformed policy JSON must fail closed");
    assert!(err_bad_pol.contains("E_ADMISSION_POLICY_INVALID"));
}
