#![cfg(feature = "std")]
#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_pack::verify_bundle::{
    parse_and_validate_witness_verdict, parse_verify_bundle_args, resolve_admission_policies,
    run_verify_bundle, verify_bundle_usage, AuthCheckKind, ReplayCheckMode, VerifyBundleAction,
    VerifyBundleOptions,
};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Self {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = env::temp_dir().join(format!("noble-pack-vb-test-{label}-{pid}-{seq}"));
        fs::create_dir_all(&path).expect("create test temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn find_cc() -> PathBuf {
    if let Ok(cc) = env::var("CC") {
        let trimmed = cc.trim();
        if !trimmed.is_empty() {
            let p = PathBuf::from(trimmed);
            if p.is_file() {
                return p;
            }
            if let Some(path_var) = env::var_os("PATH") {
                for dir in env::split_paths(&path_var) {
                    let cand = dir.join(trimmed);
                    if cand.is_file() {
                        return cand;
                    }
                }
            }
        }
    }
    if let Some(path_var) = env::var_os("PATH") {
        for cand_name in ["cc", "gcc", "clang"] {
            for dir in env::split_paths(&path_var) {
                let cand = dir.join(cand_name);
                if cand.is_file() {
                    return cand;
                }
            }
        }
    }
    panic!("no C compiler found in $CC or PATH for verify_bundle regression test");
}

fn compile_c_tool(cc: &Path, work_dir: &Path, name: &str, src: &str, out: &Path) {
    let c_path = work_dir.join(format!("{name}.c"));
    fs::write(&c_path, src).expect("write mock C source");
    let status = Command::new(cc)
        .args(["-std=c99", "-O1", "-Wall", "-Wextra", "-Werror"])
        .arg(&c_path)
        .arg("-o")
        .arg(out)
        .status()
        .expect("spawn C compiler");
    assert!(status.success(), "failed compiling mock tool {name}");
}

/// Build a self-contained synthetic consumer bundle whose mock `bin/noble-witness-check`,
/// `bin/noble-pack`, and `examples/ff-consumer-demo/demo.c` faithfully check byte integrity,
/// tamper rejection, dev-key refusal, unreplayed refusal, and base-closure pinning.
fn build_synthetic_bundle(root: &Path, cc: &Path, tamper_bypass_mode: &str) {
    for sub in [
        "bin",
        "lib",
        "include",
        "pins",
        "proofs",
        "examples/ff-consumer-demo",
    ] {
        fs::create_dir_all(root.join(sub)).expect("create bundle subdir");
    }

    // Synthetic .npkg payloads (8 KiB so offset 4096 and exec_text_off=64 are valid).
    // Byte 64 = 0xAA (crypto), 0xBB (parse); byte 4096 = 0xCC (fat); last byte = 0x5A (proof tail).
    let mut crypto_bytes = vec![0x11u8; 8192];
    crypto_bytes[64] = 0xAA;
    crypto_bytes[8191] = 0x5A;
    fs::write(root.join("lib/libnoble_crypto.npkg"), &crypto_bytes).expect("write crypto npkg");

    let mut parse_bytes = vec![0x22u8; 8192];
    parse_bytes[64] = 0xBB;
    parse_bytes[8191] = 0x5A;
    fs::write(root.join("lib/libnoble_parse.npkg"), &parse_bytes).expect("write parse npkg");

    let mut fat_bytes = vec![0x33u8; 8192];
    fat_bytes[4096] = 0xCC;
    fs::write(root.join("lib/libnoble_crypto_fat.npkg"), &fat_bytes).expect("write fat npkg");

    fs::write(root.join("pins/spec-pins.json"), "{\"schema\":\"v2\"}\n").expect("write spec pins");
    fs::write(
        root.join("pins/parse-spec-pins.json"),
        "{\"schema\":\"v2\"}\n",
    )
    .expect("write parse spec pins");
    fs::write(
        root.join("pins/dev-ci-lms-pubkey.json"),
        "{\"pubkey\":\"dev\"}\n",
    )
    .expect("write dev pubkey");
    fs::write(
        root.join("proofs/base-checkpoint.ndjson"),
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
    )
    .expect("write base checkpoint");

    fs::write(
        root.join("include/noble_npkg.h"),
        "#ifndef NOBLE_NPKG_H\n#define NOBLE_NPKG_H\n#define NOBLE_SYNTH_OK 1\n#endif\n",
    )
    .expect("write noble_npkg.h");
    fs::write(
        root.join("include/noble_crypto.h"),
        "#ifndef NOBLE_CRYPTO_H\n#define NOBLE_CRYPTO_H\n#endif\n",
    )
    .expect("write noble_crypto.h");
    fs::write(
        root.join("include/noble_parse.h"),
        "#ifndef NOBLE_PARSE_H\n#define NOBLE_PARSE_H\n#endif\n",
    )
    .expect("write noble_parse.h");

    // Consumer demo.c compiled by Gate [4/6] and executed by Gate [5/6] & [6/6].
    let demo_c = r#"
#include <stdio.h>
#include <string.h>
#include "noble_npkg.h"
#include "noble_crypto.h"
#include "noble_parse.h"

static int check_file_byte(const char *path, long off, unsigned char expected) {
    FILE *f = fopen(path, "rb");
    if (!f) return 1;
    if (fseek(f, off, SEEK_SET) != 0) { fclose(f); return 1; }
    int ch = fgetc(f);
    fclose(f);
    return (ch == (int)expected) ? 0 : 1;
}

int main(int argc, char **argv) {
    int i = 1;
    int run_unadmitted = 0;
    int parse_only = 0;
    int fat_only = 0;
    while (i < argc && argv[i][0] == '-') {
        if (strcmp(argv[i], "--run-unadmitted") == 0) run_unadmitted = 1;
        else if (strcmp(argv[i], "--parse-only") == 0) parse_only = 1;
        else if (strcmp(argv[i], "--fat-only") == 0) fat_only = 1;
        else return 2;
        i++;
    }
    if (parse_only) {
        if (i >= argc) return 2;
        return check_file_byte(argv[i], 64, 0xBB);
    }
    if (fat_only) {
        if (i >= argc) return 2;
        return check_file_byte(argv[i], 4096, 0xCC);
    }
    if (argc - i == 1) {
        return check_file_byte(argv[i], 64, 0xAA);
    }
    if (argc - i != 3) return 2;
    if (check_file_byte(argv[i], 64, 0xAA) != 0) return 1;
    if (check_file_byte(argv[i + 1], 64, 0xBB) != 0) return 1;
    if (check_file_byte(argv[i + 2], 4096, 0xCC) != 0) return 1;
    if (run_unadmitted) {
        puts("[UNADMITTED] synthetic demo kernels ran");
    } else {
        puts("[INTEGRITY-ONLY] synthetic demo checked 3 bundles");
    }
    return 0;
}
"#;
    fs::write(root.join("examples/ff-consumer-demo/demo.c"), demo_c).expect("write demo.c");

    // Mock bin/noble-witness-check compiled with C99.
    let witness_src = format!(
        r#"
#include <stdio.h>
#include <string.h>

static int read_byte(const char *path, long off) {{
    FILE *f = fopen(path, "rb");
    if (!f) return -1;
    if (fseek(f, off, SEEK_SET) != 0) {{ fclose(f); return -1; }}
    int ch = fgetc(f);
    fclose(f);
    return ch;
}}

int main(int argc, char **argv) {{
    const char *bypass = "{tamper_bypass_mode}";
    int release_mode = 0;
    int auth_only = 0;
    const char *npkg = NULL;
    const char *pubkey = NULL;
    const char *manifest = NULL;
    const char *base_ndjson = NULL;
    const char *base_pin = NULL;

    for (int i = 1; i < argc; i++) {{
        if (strcmp(argv[i], "--release") == 0) release_mode = 1;
        else if (strcmp(argv[i], "--allow-unreplayed-auth-only") == 0) auth_only = 1;
        else if (strcmp(argv[i], "--npkg") == 0 && i + 1 < argc) npkg = argv[++i];
        else if (strcmp(argv[i], "--pubkey-json") == 0 && i + 1 < argc) pubkey = argv[++i];
        else if (strcmp(argv[i], "--pinned-spec-manifest") == 0 && i + 1 < argc) manifest = argv[++i];
        else if (strcmp(argv[i], "--base-ndjson") == 0 && i + 1 < argc) base_ndjson = argv[++i];
        else if (strcmp(argv[i], "--base-closure-blake3") == 0 && i + 1 < argc) base_pin = argv[++i];
    }}
    if (!npkg) {{
        fprintf(stderr, "{{\"error_code\":\"E_USAGE\"}}\n");
        return 2;
    }}
    if (release_mode && pubkey && strstr(pubkey, "dev-ci-lms-pubkey.json") != NULL) {{
        if (strcmp(bypass, "allow_dev_key") != 0) {{
            fprintf(stderr, "{{\"error_code\":\"E_RELEASE_DEV_KEY_FORBIDDEN\"}}\n");
            return 1;
        }}
    }}
    if (release_mode && !base_ndjson) {{
        fprintf(stderr, "{{\"error_code\":\"E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT\"}}\n");
        return 1;
    }}
    if (base_pin && strcmp(base_pin, "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa") != 0) {{
        if (strcmp(bypass, "allow_bad_pin") != 0) {{
            fprintf(stderr, "{{\"error_code\":\"E_NPKG_V3_BASE_CLOSURE_MISMATCH\"}}\n");
            return 1;
        }}
    }}

    int is_parse = (strstr(npkg, "parse") != NULL);
    int b64 = read_byte(npkg, 64);
    int b_tail = read_byte(npkg, 8191);
    int expected64 = is_parse ? 0xBB : 0xAA;
    if (b64 != expected64) {{
        if (strcmp(bypass, "allow_crypto_tamper") != 0) {{
            printf("{{\"error_code\":\"E_NPKG_SECTION_HASH_MISMATCH\"}}\n");
            return 1;
        }}
    }}
    if (b_tail != 0x5A) {{
        if (strcmp(bypass, "allow_proof_tamper") != 0) {{
            printf("{{\"error_code\":\"E_NPKG_V3_PROOF_TABLE_HASH_MISMATCH\"}}\n");
            return 1;
        }}
    }}

    int syms = is_parse ? 3 : 14;
    long exec_len = is_parse ? 5368 : 12967;
    long unverified = (strcmp(bypass, "zero_unverified") == 0) ? 0 : exec_len;
    const char *auth_mode = manifest ? "pinned_spec_id_zero_key" : "lms_pubkey";

    if (auth_only) {{
        printf("{{\"status\":\"authenticated_unreplayed\",\"auth_mode\":\"%s\",\"authenticated\":true,\"admitted\":false,\"verified\":false,\"live_replayed\":false,\"exported_symbol_count\":%d,\"verified_symbol_count\":0,\"exec_text_off\":64,\"exec_text_len\":%ld,\"unverified_text_bytes\":%ld,\"uncovered_text_bytes\":0,\"npkg_blake3\":\"1111111111111111111111111111111111111111111111111111111111111111\",\"abi_id\":\"2222222222222222222222222222222222222222222222222222222222222222\",\"pinned_spec_ids\":null}}\n",
            auth_mode, syms, exec_len, unverified);
    }} else {{
        printf("{{\"status\":\"replayed_unbound_unadmitted\",\"auth_mode\":\"%s\",\"authenticated\":true,\"admitted\":false,\"verified\":false,\"live_replayed\":true,\"exported_symbol_count\":%d,\"replayed_symbol_count\":%d,\"verified_symbol_count\":0,\"exec_text_off\":64,\"exec_text_len\":%ld,\"unverified_text_bytes\":%ld,\"uncovered_text_bytes\":0,\"npkg_blake3\":\"1111111111111111111111111111111111111111111111111111111111111111\",\"abi_id\":\"2222222222222222222222222222222222222222222222222222222222222222\"}}\n",
            auth_mode, syms, syms, exec_len, unverified);
    }}
    return 0;
}}
"#
    );

    // Mock bin/noble-pack supporting `inspect-isa`.
    let pack_src = r#"
#include <stdio.h>
#include <string.h>

static int read_byte(const char *path, long off) {
    FILE *f = fopen(path, "rb");
    if (!f) return -1;
    if (fseek(f, off, SEEK_SET) != 0) { fclose(f); return -1; }
    int ch = fgetc(f);
    fclose(f);
    return ch;
}

int main(int argc, char **argv) {
    if (argc < 3 || strcmp(argv[1], "inspect-isa") != 0) {
        return 2;
    }
    const char *pkg = argv[2];
    const char *isa = "x86_64-avx512vl";
    for (int i = 3; i < argc; i++) {
        if (strcmp(argv[i], "--host-isa") == 0 && i + 1 < argc) {
            isa = argv[++i];
        }
    }
    if (read_byte(pkg, 4096) != 0xCC) {
        fprintf(stderr, "E_NPKG_SECTION_HASH_MISMATCH\n");
        return 1;
    }
    if (strcmp(isa, "aarch64-neon") == 0) {
        printf("{\"is_fat_multi_isa\":true,\"selected_isa_profile\":\"aarch64-neon\",\"spec_id\":\"3333333333333333333333333333333333333333333333333333333333333333\",\"selected_slice\":{\"declared_verification_tier\":\"AUTHENTICATED_BYTES\",\"exec_blake3\":\"9f06a7b64cfe4824c1dd3a922216294a4a10c0ced9548c6daf69e78460a5ae9a\",\"size_bytes\":448}}\n");
    } else {
        printf("{\"is_fat_multi_isa\":true,\"selected_isa_profile\":\"%s\",\"spec_id\":\"3333333333333333333333333333333333333333333333333333333333333333\",\"selected_slice\":{\"declared_verification_tier\":\"AUTHENTICATED_BYTES\",\"exec_blake3\":\"4444444444444444444444444444444444444444444444444444444444444444\",\"size_bytes\":1024}}\n", isa);
    }
    return 0;
}
"#;

    let build_tmp = TempDir::new("mock-build");
    compile_c_tool(
        cc,
        build_tmp.path(),
        "mock_witness",
        &witness_src,
        &root.join("bin/noble-witness-check"),
    );
    compile_c_tool(
        cc,
        build_tmp.path(),
        "mock_pack",
        pack_src,
        &root.join("bin/noble-pack"),
    );
}

#[test]
fn parse_verify_bundle_cli_flags_and_errors() {
    let help = parse_verify_bundle_args(&["--help".to_string()]).expect("parse --help");
    assert_eq!(help, VerifyBundleAction::Help);
    assert!(verify_bundle_usage().contains("verify-bundle"));

    let parsed = parse_verify_bundle_args(&[
        "--bundle-dir".to_string(),
        "/opt/bundle".to_string(),
        "--run-unadmitted-demo".to_string(),
        "--allow-unreplayed-auth-only".to_string(),
        "--pubkey".to_string(),
        "/opt/key.json".to_string(),
        "--base-ndjson=/opt/base.ndjson".to_string(),
    ])
    .expect("parse full options");

    match parsed {
        VerifyBundleAction::Run(opts) => {
            assert_eq!(opts.bundle_dir, Some(PathBuf::from("/opt/bundle")));
            assert!(opts.run_unadmitted_demo);
            assert!(opts.allow_unreplayed_auth_only);
            assert_eq!(opts.pubkey_json, Some(PathBuf::from("/opt/key.json")));
            assert_eq!(opts.base_ndjson, Some(PathBuf::from("/opt/base.ndjson")));
        }
        VerifyBundleAction::Help => panic!("expected Run action"),
    }

    let alias = parse_verify_bundle_args(&[
        "--pubkey-json".to_string(),
        "/opt/legacy-key.json".to_string(),
    ])
    .expect("parse --pubkey-json alias");
    match alias {
        VerifyBundleAction::Run(opts) => {
            assert_eq!(
                opts.pubkey_json,
                Some(PathBuf::from("/opt/legacy-key.json"))
            );
        }
        VerifyBundleAction::Help => panic!("expected Run action"),
    }

    let unknown = parse_verify_bundle_args(&["--bogus".to_string()]);
    assert!(unknown.is_err());

    let missing = parse_verify_bundle_args(&["--bundle-dir".to_string()]);
    assert!(missing.is_err());
}

#[test]
fn verify_bundle_rejects_missing_base_checkpoint_by_default() {
    let cc = find_cc();
    let dir = TempDir::new("missing-base");
    build_synthetic_bundle(dir.path(), &cc, "none");
    fs::remove_file(dir.path().join("proofs/base-checkpoint.ndjson"))
        .expect("remove base checkpoint");

    let err = run_verify_bundle(&VerifyBundleOptions {
        bundle_dir: Some(dir.path().to_path_buf()),
        cc_bin: Some(cc),
        ..VerifyBundleOptions::default()
    })
    .expect_err("must fail without base checkpoint in default mode");

    assert!(
        err.contains("E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT"),
        "expected E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT, got: {err}"
    );
}

#[test]
fn verify_bundle_all_six_gates_pass_in_live_unadmitted_and_auth_only_modes() {
    let cc = find_cc();
    let dir = TempDir::new("all-six");
    build_synthetic_bundle(dir.path(), &cc, "none");

    let pin = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".to_string();

    // 1. Default live replay mode (integrity-only demo, pinned base closure)
    let summary = run_verify_bundle(&VerifyBundleOptions {
        bundle_dir: Some(dir.path().to_path_buf()),
        run_unadmitted_demo: false,
        allow_unreplayed_auth_only: false,
        base_closure_blake3: Some(pin.clone()),
        cc_bin: Some(cc.clone()),
        ..VerifyBundleOptions::default()
    })
    .expect("default live replay 6-gate verification must pass");
    assert_eq!(summary.gates_passed, 6);
    assert_eq!(summary.mode, "live_replay");
    assert!(!summary.run_unadmitted_demo);
    assert_eq!(summary.crypto_exec_text_len, 12967);
    assert_eq!(summary.parse_exec_text_len, 5368);

    // 2. Live replay + --run-unadmitted-demo
    let summary_run = run_verify_bundle(&VerifyBundleOptions {
        bundle_dir: Some(dir.path().to_path_buf()),
        run_unadmitted_demo: true,
        allow_unreplayed_auth_only: false,
        base_closure_blake3: Some(pin.clone()),
        cc_bin: Some(cc.clone()),
        ..VerifyBundleOptions::default()
    })
    .expect("--run-unadmitted-demo 6-gate verification must pass");
    assert_eq!(summary_run.gates_passed, 6);
    assert!(summary_run.run_unadmitted_demo);

    // 3. Explicit --allow-unreplayed-auth-only mode
    let summary_auth = run_verify_bundle(&VerifyBundleOptions {
        bundle_dir: Some(dir.path().to_path_buf()),
        run_unadmitted_demo: false,
        allow_unreplayed_auth_only: true,
        cc_bin: Some(cc.clone()),
        ..VerifyBundleOptions::default()
    })
    .expect("--allow-unreplayed-auth-only 6-gate verification must pass");
    assert_eq!(summary_auth.gates_passed, 6);
    assert_eq!(summary_auth.mode, "authenticated_unreplayed");

    // 4. End-to-end CLI invocation of `noble-pack verify-bundle --bundle-dir <DIR>`
    let pack_cli = PathBuf::from(env!("CARGO_BIN_EXE_noble-pack"));
    let out = Command::new(&pack_cli)
        .args(["verify-bundle", "--bundle-dir"])
        .arg(dir.path())
        .env("NOBLE_BASE_CLOSURE_BLAKE3", &pin)
        .env("CC", &cc)
        .output()
        .expect("spawn noble-pack verify-bundle");
    assert!(
        out.status.success(),
        "noble-pack verify-bundle CLI failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("ALL 6 CONSUMER VERIFICATION GATES PASSED"));
}

#[test]
fn verify_bundle_fails_closed_on_security_invariant_regressions() {
    let cc = find_cc();
    let pin = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".to_string();

    for (bypass, expected_needle) in [
        ("allow_crypto_tamper", "1-bit tampered libnoble_crypto.npkg"),
        ("allow_dev_key", "E_RELEASE_DEV_KEY_FORBIDDEN"),
        ("allow_proof_tamper", "proof_table/.nld1"),
        ("allow_bad_pin", "E_NPKG_V3_BASE_CLOSURE_MISMATCH"),
        ("zero_unverified", "unverified_text_bytes=0 must equal"),
    ] {
        let dir = TempDir::new(bypass);
        build_synthetic_bundle(dir.path(), &cc, bypass);
        let err = run_verify_bundle(&VerifyBundleOptions {
            bundle_dir: Some(dir.path().to_path_buf()),
            base_closure_blake3: Some(pin.clone()),
            cc_bin: Some(cc.clone()),
            ..VerifyBundleOptions::default()
        })
        .expect_err(&format!("bypass `{bypass}` must fail closed"));
        assert!(
            err.contains(expected_needle),
            "bypass `{bypass}` error `{err}` did not contain `{expected_needle}`"
        );
    }
}

#[cfg(unix)]
fn ok_mock_output(json: &str) -> std::process::Output {
    use std::os::unix::process::ExitStatusExt;
    std::process::Output {
        status: std::process::ExitStatus::from_raw(0),
        stdout: json.as_bytes().to_vec(),
        stderr: Vec::new(),
    }
}

#[test]
fn parse_verify_bundle_admission_policy_flags_and_conflicts() {
    let parsed = parse_verify_bundle_args(&[
        "--bundle-dir".to_string(),
        "/opt/bundle".to_string(),
        "--pubkey".to_string(),
        "/opt/root-h10x10-pubkey.json".to_string(),
        "--crypto-policy".to_string(),
        "/opt/crypto-policy.json".to_string(),
        "--parse-policy=/opt/parse-policy.json".to_string(),
        "--base-closure-blake3=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
            .to_string(),
        "--require-admitted".to_string(),
    ])
    .expect("parse admission policy flags");
    match parsed {
        VerifyBundleAction::Run(opts) => {
            assert!(opts.require_admitted);
            assert_eq!(
                opts.crypto_policy_json,
                Some(PathBuf::from("/opt/crypto-policy.json"))
            );
            assert_eq!(
                opts.parse_policy_json,
                Some(PathBuf::from("/opt/parse-policy.json"))
            );
            assert_eq!(
                opts.base_closure_blake3.as_deref(),
                Some("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa")
            );
        }
        VerifyBundleAction::Help => panic!("expected Run action"),
    }

    let conflict = parse_verify_bundle_args(&[
        "--require-admitted".to_string(),
        "--allow-unreplayed-auth-only".to_string(),
    ])
    .expect_err("require-admitted + allow-unreplayed-auth-only must fail closed");
    assert!(conflict.contains("E_VERIFY_BUNDLE_POLICY_CONFLICT"));

    let missing_req = parse_verify_bundle_args(&[
        "--crypto-policy".to_string(),
        "/opt/crypto-policy.json".to_string(),
    ])
    .expect_err("crypto-policy without --require-admitted must fail closed");
    assert!(missing_req.contains("E_VERIFY_BUNDLE_POLICY_REQUIRES_ADMITTED"));
}

#[cfg(unix)]
#[test]
fn require_admitted_verdict_accepts_spec_verified_and_refuses_unadmitted() {
    let valid_cli_json = r#"{
        "status":"verified_live_replayed",
        "verification_depth":"spec_verified",
        "code_bound":true,
        "authenticated":true,
        "admitted":true,
        "verified":true,
        "live_replayed":true,
        "independent_kernel_verified":true,
        "exported_symbol_count":14,
        "replayed_symbol_count":14,
        "verified_symbol_count":14,
        "exec_text_off":4096,
        "exec_text_len":12967,
        "unverified_text_bytes":0,
        "uncovered_text_bytes":0,
        "npkg_blake3":"1111111111111111111111111111111111111111111111111111111111111111",
        "abi_id":"2222222222222222222222222222222222222222222222222222222222222222"
    }"#;
    let parsed = parse_and_validate_witness_verdict(
        &ok_mock_output(valid_cli_json),
        "crypto",
        ReplayCheckMode::LiveAdmitted,
        AuthCheckKind::Primary,
        14,
    )
    .expect("admitted + spec_verified verdict must pass");
    assert_eq!(parsed.exec_text_len, 12967);
    assert_eq!(parsed.uncovered_text_bytes, 0);

    let valid_explicit_spec_json = r#"{
        "status":"verified_live_replayed",
        "verification_depth":"spec_verified",
        "spec_verified":true,
        "code_bound":true,
        "authenticated":true,
        "admitted":true,
        "verified":true,
        "live_replayed":true,
        "independent_kernel_verified":true,
        "exported_symbol_count":3,
        "replayed_symbol_count":3,
        "verified_symbol_count":3,
        "exec_text_off":4096,
        "exec_text_len":5368,
        "unverified_text_bytes":0,
        "uncovered_text_bytes":0,
        "npkg_blake3":"1111111111111111111111111111111111111111111111111111111111111111",
        "abi_id":"2222222222222222222222222222222222222222222222222222222222222222"
    }"#;
    parse_and_validate_witness_verdict(
        &ok_mock_output(valid_explicit_spec_json),
        "parse",
        ReplayCheckMode::LiveAdmitted,
        AuthCheckKind::Primary,
        3,
    )
    .expect("explicit spec_verified=true verdict must pass");

    let unadmitted_json = valid_cli_json
        .replace("\"admitted\":true", "\"admitted\":false")
        .replace("verified_live_replayed", "replayed_unbound_unadmitted");
    let err_unadmitted = parse_and_validate_witness_verdict(
        &ok_mock_output(&unadmitted_json),
        "crypto",
        ReplayCheckMode::LiveAdmitted,
        AuthCheckKind::Primary,
        14,
    )
    .expect_err("admitted=false must fail closed under --require-admitted");
    assert!(err_unadmitted.contains("E_BUNDLE_NOT_ADMITTED"));

    let bad_spec_json =
        valid_explicit_spec_json.replace("\"spec_verified\":true", "\"spec_verified\":false");
    let err_spec = parse_and_validate_witness_verdict(
        &ok_mock_output(&bad_spec_json),
        "parse",
        ReplayCheckMode::LiveAdmitted,
        AuthCheckKind::Primary,
        3,
    )
    .expect_err("spec_verified=false must fail closed under --require-admitted");
    assert!(err_spec.contains("E_BUNDLE_NOT_ADMITTED"));

    let null_depth_json = valid_cli_json.replace(
        "\"verification_depth\":\"spec_verified\"",
        "\"verification_depth\":null",
    );
    let err_depth = parse_and_validate_witness_verdict(
        &ok_mock_output(&null_depth_json),
        "crypto",
        ReplayCheckMode::LiveAdmitted,
        AuthCheckKind::Primary,
        14,
    )
    .expect_err("missing spec_verified depth must fail closed");
    assert!(err_depth.contains("E_BUNDLE_NOT_ADMITTED"));

    let unverified_bytes_json = valid_cli_json.replace(
        "\"unverified_text_bytes\":0",
        "\"unverified_text_bytes\":64",
    );
    let err_bytes = parse_and_validate_witness_verdict(
        &ok_mock_output(&unverified_bytes_json),
        "crypto",
        ReplayCheckMode::LiveAdmitted,
        AuthCheckKind::Primary,
        14,
    )
    .expect_err("non-zero unverified_text_bytes with 0 uncovered must fail closed");
    assert!(err_bytes.contains("E_BUNDLE_NOT_ADMITTED"));
}

#[test]
fn resolve_admission_policies_enforces_prod_pubkey_and_discovers_packaged_pins() {
    let dir = TempDir::new("admission-policies");
    let pins = dir.path().join("pins");
    fs::create_dir_all(&pins).expect("create pins");

    let opts_req = VerifyBundleOptions {
        bundle_dir: Some(dir.path().to_path_buf()),
        require_admitted: true,
        ..VerifyBundleOptions::default()
    };
    let err_pk = resolve_admission_policies(&opts_req, dir.path(), false)
        .expect_err("missing prod pubkey must fail closed");
    assert!(err_pk.contains("E_PRODUCTION_PUBKEY_REQUIRED"));

    let err_pol = resolve_admission_policies(&opts_req, dir.path(), true)
        .expect_err("missing policy files must fail closed");
    assert!(err_pol.contains("E_ADMISSION_POLICY_REQUIRED"));

    let c_pol = pins.join("crypto-admission-policy.json");
    let p_pol = pins.join("parse-admission-policy.json");
    fs::write(&c_pol, "{}").expect("write crypto policy");
    fs::write(&p_pol, "{}").expect("write parse policy");

    let (resolved_c, resolved_p) = resolve_admission_policies(&opts_req, dir.path(), true)
        .expect("auto-discover packaged policies")
        .expect("Some policies");
    assert_eq!(resolved_c, c_pol);
    assert_eq!(resolved_p, p_pol);

    // Keyless BLAKE3 exact-code pin admission works without an LMS pubkey!
    let opts_keyless = VerifyBundleOptions {
        bundle_dir: Some(dir.path().to_path_buf()),
        require_admitted: true,
        keyless_pins: true,
        ..VerifyBundleOptions::default()
    };
    let (kc, kp) = resolve_admission_policies(&opts_keyless, dir.path(), false)
        .expect("keyless --require-admitted --keyless-pins must succeed without LMS pubkey")
        .expect("Some policies");
    assert_eq!(kc, c_pol);
    assert_eq!(kp, p_pol);

    let conflict_keyless = parse_verify_bundle_args(&[
        "--require-admitted".to_string(),
        "--keyless-pins".to_string(),
        "--pubkey".to_string(),
        "/opt/root-h10x10-pubkey.json".to_string(),
    ])
    .expect_err("--keyless-pins + --pubkey must fail closed");
    assert!(conflict_keyless.contains("E_VERIFY_BUNDLE_POLICY_CONFLICT"));
}
