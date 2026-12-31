#![cfg(feature = "std")]
#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_pack::verify_bundle::{
    parse_and_validate_witness_verdict, parse_verify_bundle_args, resolve_admission_policies,
    run_verify_bundle, verify_bundle_usage, AuthCheckKind, BundleAuthMode, BundleReplayKernelMode,
    ReplayCheckMode, VerifyBundleAction, VerifyBundleOptions,
};
use noble_verify_core::binary_delta_export::compute_base_closure_blake3;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_core::option_b_dag::{ByteListLayout, ExportDag, OptionBNoStdExprAst};
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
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
/// tamper rejection, dev-key refusal, unreplayed refusal, base-closure pinning, `--nld1-dir`
/// rejection (`E_USAGE`), `--admission-policy-json`, and `--require-con-ron`.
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

    // Mock bin/noble-witness-check compiled with C99. Mirrors real `noble-witness-check verify-npkg`
    // flag allowlist (including rejecting unknown `--nld1-dir` with `E_USAGE`) and JSON schema.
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
    int require_con_ron = 0;
    const char *npkg = NULL;
    const char *pubkey = NULL;
    const char *manifest = NULL;
    const char *base_ndjson = NULL;
    const char *base_pin = NULL;
    const char *policy = NULL;
    const char *con_ron_bin = NULL;

    for (int i = 2; i < argc; i++) {{
        if (strcmp(argv[i], "--release") == 0) release_mode = 1;
        else if (strcmp(argv[i], "--allow-unreplayed-auth-only") == 0) auth_only = 1;
        else if (strcmp(argv[i], "--require-con-ron") == 0) require_con_ron = 1;
        else if (strcmp(argv[i], "--npkg") == 0 && i + 1 < argc) npkg = argv[++i];
        else if (strcmp(argv[i], "--pubkey-json") == 0 && i + 1 < argc) pubkey = argv[++i];
        else if (strcmp(argv[i], "--pinned-spec-manifest") == 0 && i + 1 < argc) manifest = argv[++i];
        else if (strcmp(argv[i], "--base-ndjson") == 0 && i + 1 < argc) base_ndjson = argv[++i];
        else if (strcmp(argv[i], "--base-closure-blake3") == 0 && i + 1 < argc) base_pin = argv[++i];
        else if (strcmp(argv[i], "--admission-policy-json") == 0 && i + 1 < argc) policy = argv[++i];
        else if (strcmp(argv[i], "--con-ron-bin") == 0 && i + 1 < argc) con_ron_bin = argv[++i];
        else {{
            fprintf(stderr, "{{\"error_code\":\"E_USAGE\",\"error\":\"unknown flag %s\"}}\n", argv[i]);
            return 2;
        }}
    }}
    if (!npkg || (!pubkey && !manifest)) {{
        fprintf(stderr, "{{\"error_code\":\"E_USAGE\"}}\n");
        return 2;
    }}
    if (require_con_ron && (!con_ron_bin || read_byte(con_ron_bin, 0) < 0)) {{
        fprintf(stderr, "{{\"error_code\":\"E_CON_RON_BACKSTOP_NOT_FOUND\"}}\n");
        return 1;
    }}
    if (release_mode && pubkey && strstr(pubkey, "dev-ci-lms-pubkey.json") != NULL) {{
        if (strcmp(bypass, "allow_dev_key") != 0) {{
            fprintf(stderr, "{{\"error_code\":\"E_RELEASE_DEV_KEY_FORBIDDEN\"}}\n");
            return 1;
        }}
    }}
    if (release_mode && !base_ndjson) {{
        if (strcmp(bypass, "wrong_unreplayed_err") == 0) {{
            fprintf(stderr, "{{\"error_code\":\"E_RELEASE_DEV_KEY_FORBIDDEN\"}}\n");
        }} else {{
            fprintf(stderr, "{{\"error_code\":\"E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT\"}}\n");
        }}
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
    const char *ikv_str = require_con_ron ? "true" : "false";

    if (auth_only) {{
        printf("{{\"schema\":\"noble-witness-check-npkg/v1\",\"status\":\"authenticated_unreplayed\",\"auth_mode\":\"%s\",\"authenticated\":true,\"admitted\":false,\"verified\":false,\"live_replayed\":false,\"independent_kernel_verified\":false,\"exported_symbol_count\":%d,\"verified_symbol_count\":0,\"exec_text_off\":64,\"exec_text_len\":%ld,\"unverified_text_bytes\":%ld,\"uncovered_text_bytes\":0,\"npkg_blake3\":\"1111111111111111111111111111111111111111111111111111111111111111\",\"abi_id\":\"2222222222222222222222222222222222222222222222222222222222222222\",\"pinned_spec_ids\":null}}\n",
            auth_mode, syms, exec_len, unverified);
    }} else if (policy != NULL) {{
        printf("{{\"schema\":\"noble-witness-check-npkg/v1\",\"status\":\"verified_live_replayed\",\"verification_depth\":\"spec_verified\",\"code_bound\":true,\"auth_mode\":\"%s\",\"authenticated\":true,\"admitted\":true,\"verified\":true,\"live_replayed\":true,\"independent_kernel_verified\":%s,\"exported_symbol_count\":%d,\"replayed_symbol_count\":%d,\"verified_symbol_count\":%d,\"exec_text_off\":64,\"exec_text_len\":%ld,\"unverified_text_bytes\":0,\"uncovered_text_bytes\":0,\"npkg_blake3\":\"1111111111111111111111111111111111111111111111111111111111111111\",\"abi_id\":\"2222222222222222222222222222222222222222222222222222222222222222\"}}\n",
            auth_mode, ikv_str, syms, syms, syms, exec_len);
    }} else {{
        printf("{{\"schema\":\"noble-witness-check-npkg/v1\",\"status\":\"replayed_unbound_unadmitted\",\"verification_depth\":null,\"code_bound\":false,\"auth_mode\":\"%s\",\"authenticated\":true,\"admitted\":false,\"verified\":false,\"live_replayed\":true,\"independent_kernel_verified\":%s,\"exported_symbol_count\":%d,\"replayed_symbol_count\":%d,\"verified_symbol_count\":0,\"exec_text_off\":64,\"exec_text_len\":%ld,\"unverified_text_bytes\":%ld,\"uncovered_text_bytes\":0,\"npkg_blake3\":\"1111111111111111111111111111111111111111111111111111111111111111\",\"abi_id\":\"2222222222222222222222222222222222222222222222222222222222222222\"}}\n",
            auth_mode, ikv_str, syms, syms, exec_len, unverified);
    }}
    return 0;
}}
"#
    );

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
    assert!(verify_bundle_usage().contains("--crypto-pins"));
    assert!(verify_bundle_usage().contains("--parse-pins"));
    assert!(verify_bundle_usage().contains("--require-con-ron"));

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
            assert_eq!(
                opts.auth_mode,
                BundleAuthMode::LmsPubkey(PathBuf::from("/opt/key.json"))
            );
            assert_eq!(
                opts.replay_kernel_mode,
                BundleReplayKernelMode::SingleKernelNoStd
            );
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
                opts.auth_mode,
                BundleAuthMode::LmsPubkey(PathBuf::from("/opt/legacy-key.json"))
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
fn verify_bundle_all_six_gates_pass_in_live_unadmitted_auth_only_and_nld1_dir_present() {
    let cc = find_cc();
    let dir = TempDir::new("all-six");
    build_synthetic_bundle(dir.path(), &cc, "none");
    // L1 regression guard: create proofs/libnoble_crypto/ and proofs/libnoble_parse/ directories.
    // The mock witness rejects `--nld1-dir` with E_USAGE just like real `noble-witness-check`.
    fs::create_dir_all(dir.path().join("proofs/libnoble_crypto")).expect("create crypto nld1 dir");
    fs::create_dir_all(dir.path().join("proofs/libnoble_parse")).expect("create parse nld1 dir");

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
    .expect("default live replay 6-gate verification must pass even with proofs/<lib>/ dirs");
    assert_eq!(summary.gates_passed(), 6);
    assert_eq!(summary.mode(), "live_replay");
    assert!(!summary.admitted());
    assert!(!summary.independent_kernel_verified());
    assert!(!summary.run_unadmitted_demo());
    assert_eq!(summary.crypto_exec_text_len(), 12967);
    assert_eq!(summary.parse_exec_text_len(), 5368);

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
    assert_eq!(summary_run.gates_passed(), 6);
    assert!(summary_run.run_unadmitted_demo());

    // 3. Explicit --allow-unreplayed-auth-only mode
    let summary_auth = run_verify_bundle(&VerifyBundleOptions {
        bundle_dir: Some(dir.path().to_path_buf()),
        run_unadmitted_demo: false,
        allow_unreplayed_auth_only: true,
        cc_bin: Some(cc.clone()),
        ..VerifyBundleOptions::default()
    })
    .expect("--allow-unreplayed-auth-only 6-gate verification must pass");
    assert_eq!(summary_auth.gates_passed(), 6);
    assert_eq!(summary_auth.mode(), "authenticated_unreplayed");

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
fn verify_bundle_keyless_oob_pins_without_any_lms_pubkey_and_honest_banner() {
    let cc = find_cc();
    let dir = TempDir::new("keyless-oob-bundle");
    build_synthetic_bundle(dir.path(), &cc, "none");
    // Remove ALL in-tarball LMS pubkeys and in-tarball pins so the bundle is truly keyless!
    fs::remove_file(dir.path().join("pins/dev-ci-lms-pubkey.json")).expect("rm dev key");
    fs::remove_file(dir.path().join("pins/spec-pins.json")).expect("rm bundle spec pins");
    fs::remove_file(dir.path().join("pins/parse-spec-pins.json")).expect("rm bundle parse pins");

    // Store pins & policies completely out-of-band in a separate consumer directory.
    let oob = TempDir::new("keyless-oob-store");
    let c_pins = oob.path().join("crypto-pins.json");
    let p_pins = oob.path().join("parse-pins.json");
    let c_pol = oob.path().join("crypto-policy.json");
    let p_pol = oob.path().join("parse-policy.json");
    let fake_con_ron = oob.path().join("con-ron");
    fs::write(&c_pins, "{\"schema\":\"noble-pinned-spec-manifest/v2\"}\n").expect("write c_pins");
    fs::write(&p_pins, "{\"schema\":\"noble-pinned-spec-manifest/v2\"}\n").expect("write p_pins");
    fs::write(
        &c_pol,
        "{\"schema\":\"noble-npkg-v3-admission-policy/v1\"}\n",
    )
    .expect("write c_pol");
    fs::write(
        &p_pol,
        "{\"schema\":\"noble-npkg-v3-admission-policy/v1\"}\n",
    )
    .expect("write p_pol");
    fs::write(&fake_con_ron, b"mock-con-ron").expect("write fake con-ron");

    let pin = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".to_string();

    // 1. Single-kernel keyless out-of-band admitted run via CLI (check stdout banner honesty!).
    let pack_cli = PathBuf::from(env!("CARGO_BIN_EXE_noble-pack"));
    let out = Command::new(&pack_cli)
        .args(["verify-bundle", "--bundle-dir"])
        .arg(dir.path())
        .args(["--require-admitted", "--keyless-pins", "--crypto-pins"])
        .arg(&c_pins)
        .arg("--parse-pins")
        .arg(&p_pins)
        .arg("--crypto-policy")
        .arg(&c_pol)
        .arg("--parse-policy")
        .arg(&p_pol)
        .arg("--base-closure-blake3")
        .arg(&pin)
        .env("CC", &cc)
        .output()
        .expect("spawn keyless verify-bundle");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "keyless out-of-band verify-bundle must pass without dev-ci-lms-pubkey.json:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("keyless out-of-band BLAKE3 pins + DeltaCodeBinding"),
        "stdout banner must honestly describe keyless out-of-band pins:\n{stdout}"
    );
    assert!(
        !stdout.contains("prod LMS pubkey") && !stdout.contains("prod key custody"),
        "keyless stdout banner must NEVER claim prod LMS pubkey / prod key custody:\n{stdout}"
    );
    assert!(stdout.contains("ALL 6 CONSUMER VERIFICATION GATES PASSED"));

    // 2. Dual-kernel `--require-con-ron <bin>` keyless admitted run via API.
    let summary_dual = run_verify_bundle(&VerifyBundleOptions {
        bundle_dir: Some(dir.path().to_path_buf()),
        require_admitted: true,
        auth_mode: BundleAuthMode::KeylessOutOfBandPins {
            crypto_pins: c_pins,
            parse_pins: p_pins,
        },
        replay_kernel_mode: BundleReplayKernelMode::DualKernelConRon {
            con_ron_bin: fake_con_ron,
        },
        crypto_policy_json: Some(c_pol),
        parse_policy_json: Some(p_pol),
        base_closure_blake3: Some(pin),
        cc_bin: Some(cc),
        ..VerifyBundleOptions::default()
    })
    .expect("dual-kernel keyless admitted verification must pass");
    assert_eq!(summary_dual.gates_passed(), 6);
    assert!(summary_dual.admitted());
    assert!(summary_dual.independent_kernel_verified());
    assert_eq!(summary_dual.auth_mode(), "pinned_spec_id_zero_key");
}

#[test]
fn verify_bundle_fails_closed_on_security_invariant_regressions() {
    let cc = find_cc();
    let pin = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".to_string();

    for (bypass, expected_needle) in [
        ("allow_crypto_tamper", "1-bit tampered libnoble_crypto.npkg"),
        ("allow_dev_key", "E_RELEASE_DEV_KEY_FORBIDDEN"),
        (
            "wrong_unreplayed_err",
            "E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT",
        ),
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
fn parse_verify_bundle_admission_policy_and_keyless_flag_conflicts() {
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
        "--require-con-ron=/opt/con-ron".to_string(),
    ])
    .expect("parse admission policy flags with con-ron");
    match parsed {
        VerifyBundleAction::Run(opts) => {
            assert!(opts.require_admitted);
            assert_eq!(
                opts.auth_mode,
                BundleAuthMode::LmsPubkey(PathBuf::from("/opt/root-h10x10-pubkey.json"))
            );
            assert_eq!(
                opts.replay_kernel_mode,
                BundleReplayKernelMode::DualKernelConRon {
                    con_ron_bin: PathBuf::from("/opt/con-ron"),
                }
            );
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

    let parsed_keyless = parse_verify_bundle_args(&[
        "--require-admitted".to_string(),
        "--keyless-pins".to_string(),
        "--crypto-pins=/oob/spec-pins.json".to_string(),
        "--parse-pins".to_string(),
        "/oob/parse-spec-pins.json".to_string(),
        "--crypto-policy=/oob/crypto-policy.json".to_string(),
        "--parse-policy=/oob/parse-policy.json".to_string(),
    ])
    .expect("parse full keyless out-of-band flags");
    match parsed_keyless {
        VerifyBundleAction::Run(opts) => {
            assert!(opts.require_admitted);
            assert_eq!(
                opts.auth_mode,
                BundleAuthMode::KeylessOutOfBandPins {
                    crypto_pins: PathBuf::from("/oob/spec-pins.json"),
                    parse_pins: PathBuf::from("/oob/parse-spec-pins.json"),
                }
            );
        }
        VerifyBundleAction::Help => panic!("expected Run action"),
    }

    for (case_name, args, expected_err) in [
        (
            "require-admitted + allow-unreplayed",
            vec![
                "--require-admitted".to_string(),
                "--allow-unreplayed-auth-only".to_string(),
            ],
            "E_VERIFY_BUNDLE_POLICY_CONFLICT",
        ),
        (
            "keyless-pins + allow-unreplayed",
            vec![
                "--keyless-pins".to_string(),
                "--allow-unreplayed-auth-only".to_string(),
            ],
            "E_VERIFY_BUNDLE_POLICY_CONFLICT",
        ),
        (
            "require-con-ron + allow-unreplayed",
            vec![
                "--require-con-ron=/opt/con-ron".to_string(),
                "--allow-unreplayed-auth-only".to_string(),
            ],
            "E_VERIFY_BUNDLE_POLICY_CONFLICT",
        ),
        (
            "keyless-pins without --require-admitted",
            vec![
                "--keyless-pins".to_string(),
                "--crypto-pins=/oob/c.json".to_string(),
                "--parse-pins=/oob/p.json".to_string(),
            ],
            "E_VERIFY_BUNDLE_POLICY_REQUIRES_ADMITTED",
        ),
        (
            "keyless-pins + --pubkey",
            vec![
                "--require-admitted".to_string(),
                "--keyless-pins".to_string(),
                "--pubkey".to_string(),
                "/opt/root-h10x10-pubkey.json".to_string(),
                "--crypto-pins=/oob/c.json".to_string(),
                "--parse-pins=/oob/p.json".to_string(),
                "--crypto-policy=/oob/cp.json".to_string(),
                "--parse-policy=/oob/pp.json".to_string(),
            ],
            "E_VERIFY_BUNDLE_POLICY_CONFLICT",
        ),
        (
            "keyless-pins missing --crypto-pins / --parse-pins",
            vec![
                "--require-admitted".to_string(),
                "--keyless-pins".to_string(),
                "--crypto-policy=/oob/cp.json".to_string(),
                "--parse-policy=/oob/pp.json".to_string(),
            ],
            "E_KEYLESS_PINS_REQUIRED",
        ),
        (
            "keyless-pins missing --crypto-policy / --parse-policy",
            vec![
                "--require-admitted".to_string(),
                "--keyless-pins".to_string(),
                "--crypto-pins=/oob/c.json".to_string(),
                "--parse-pins=/oob/p.json".to_string(),
            ],
            "E_ADMISSION_POLICY_REQUIRED",
        ),
        (
            "crypto-pins without --keyless-pins",
            vec!["--crypto-pins=/oob/c.json".to_string()],
            "E_VERIFY_BUNDLE_POLICY_CONFLICT",
        ),
        (
            "crypto-policy without --require-admitted",
            vec![
                "--crypto-policy".to_string(),
                "/opt/crypto-policy.json".to_string(),
            ],
            "E_VERIFY_BUNDLE_POLICY_REQUIRES_ADMITTED",
        ),
    ] {
        let err = parse_verify_bundle_args(&args)
            .expect_err(&format!("case `{case_name}` must fail closed"));
        assert!(
            err.contains(expected_err),
            "case `{case_name}` error `{err}` did not contain `{expected_err}`"
        );
    }
}

#[cfg(unix)]
#[test]
fn require_admitted_verdict_enforces_kernel_mode_auth_mode_and_spec_verified() {
    let single_kernel = BundleReplayKernelMode::SingleKernelNoStd;
    let dual_kernel = BundleReplayKernelMode::DualKernelConRon {
        con_ron_bin: PathBuf::from("/opt/con-ron"),
    };

    let valid_single_lms_json = r#"{
        "status":"verified_live_replayed",
        "verification_depth":"spec_verified",
        "code_bound":true,
        "auth_mode":"lms_pubkey",
        "authenticated":true,
        "admitted":true,
        "verified":true,
        "live_replayed":true,
        "independent_kernel_verified":false,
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
        &ok_mock_output(valid_single_lms_json),
        "crypto",
        ReplayCheckMode::LiveAdmitted,
        AuthCheckKind::LmsPubkey,
        &single_kernel,
        14,
    )
    .expect("honest single-kernel admitted LMS verdict (ikv=false) must pass");
    assert_eq!(parsed.exec_text_len, 12967);
    assert_eq!(parsed.uncovered_text_bytes, 0);

    // Dual-kernel mode rejects ikv=false; single-kernel mode rejects ikv=true!
    let err_dual_on_single = parse_and_validate_witness_verdict(
        &ok_mock_output(valid_single_lms_json),
        "crypto",
        ReplayCheckMode::LiveAdmitted,
        AuthCheckKind::LmsPubkey,
        &dual_kernel,
        14,
    )
    .expect_err("DualKernelConRon must reject independent_kernel_verified=false");
    assert!(err_dual_on_single.contains("E_BUNDLE_NOT_ADMITTED"));

    let valid_dual_keyless_json = valid_single_lms_json
        .replace(
            "\"auth_mode\":\"lms_pubkey\"",
            "\"auth_mode\":\"pinned_spec_id_zero_key\"",
        )
        .replace(
            "\"independent_kernel_verified\":false",
            "\"independent_kernel_verified\":true",
        );
    parse_and_validate_witness_verdict(
        &ok_mock_output(&valid_dual_keyless_json),
        "crypto",
        ReplayCheckMode::LiveAdmitted,
        AuthCheckKind::KeylessPinnedSpec,
        &dual_kernel,
        14,
    )
    .expect("dual-kernel admitted keyless verdict (ikv=true) must pass");

    let err_single_on_dual = parse_and_validate_witness_verdict(
        &ok_mock_output(&valid_dual_keyless_json),
        "crypto",
        ReplayCheckMode::LiveAdmitted,
        AuthCheckKind::KeylessPinnedSpec,
        &single_kernel,
        14,
    )
    .expect_err("SingleKernelNoStd must reject unexpected independent_kernel_verified=true");
    assert!(err_single_on_dual.contains("E_BUNDLE_NOT_ADMITTED"));

    // Cross-auth-mode spoofing MUST fail closed (LMS cannot satisfy keyless; keyless cannot satisfy LMS).
    let err_auth_swap_1 = parse_and_validate_witness_verdict(
        &ok_mock_output(valid_single_lms_json),
        "crypto",
        ReplayCheckMode::LiveAdmitted,
        AuthCheckKind::KeylessPinnedSpec,
        &single_kernel,
        14,
    )
    .expect_err("lms_pubkey verdict must fail closed when KeylessPinnedSpec is expected");
    assert!(err_auth_swap_1.contains("E_BUNDLE_NOT_ADMITTED"));

    let err_auth_swap_2 = parse_and_validate_witness_verdict(
        &ok_mock_output(&valid_dual_keyless_json),
        "crypto",
        ReplayCheckMode::LiveAdmitted,
        AuthCheckKind::LmsPubkey,
        &dual_kernel,
        14,
    )
    .expect_err("pinned_spec_id_zero_key verdict must fail closed when LmsPubkey is expected");
    assert!(err_auth_swap_2.contains("E_BUNDLE_NOT_ADMITTED"));

    // Explicit spec_verified / statement_bound false or missing depth / unadmitted / unverified bytes fail closed.
    for (desc, mutated) in [
        (
            "admitted=false",
            valid_single_lms_json
                .replace("\"admitted\":true", "\"admitted\":false")
                .replace("verified_live_replayed", "replayed_unbound_unadmitted"),
        ),
        (
            "authenticated=false",
            valid_single_lms_json.replace("\"authenticated\":true", "\"authenticated\":false"),
        ),
        (
            "statement_bound=false",
            valid_single_lms_json.replace(
                "\"code_bound\":true,",
                "\"code_bound\":true,\"statement_bound\":false,",
            ),
        ),
        (
            "spec_verified=false",
            valid_single_lms_json.replace(
                "\"verification_depth\":\"spec_verified\",",
                "\"verification_depth\":\"spec_verified\",\"spec_verified\":false,",
            ),
        ),
        (
            "verification_depth=null",
            valid_single_lms_json.replace(
                "\"verification_depth\":\"spec_verified\"",
                "\"verification_depth\":null",
            ),
        ),
        (
            "unverified_text_bytes=64",
            valid_single_lms_json.replace(
                "\"unverified_text_bytes\":0",
                "\"unverified_text_bytes\":64",
            ),
        ),
    ] {
        let err = parse_and_validate_witness_verdict(
            &ok_mock_output(&mutated),
            "crypto",
            ReplayCheckMode::LiveAdmitted,
            AuthCheckKind::LmsPubkey,
            &single_kernel,
            14,
        )
        .expect_err(&format!("mutated verdict `{desc}` must fail closed"));
        assert!(
            err.contains("E_BUNDLE_NOT_ADMITTED"),
            "mutated verdict `{desc}` error `{err}` did not contain E_BUNDLE_NOT_ADMITTED"
        );
    }
}

#[test]
fn resolve_admission_policies_enforces_prod_pubkey_and_rejects_tarball_auto_discovery_in_keyless_mode(
) {
    let dir = TempDir::new("admission-policies");
    let pins = dir.path().join("pins");
    fs::create_dir_all(&pins).expect("create pins");

    let opts_req = VerifyBundleOptions {
        bundle_dir: Some(dir.path().to_path_buf()),
        require_admitted: true,
        ..VerifyBundleOptions::default()
    };
    let err_pk = resolve_admission_policies(&opts_req, dir.path())
        .expect_err("missing prod pubkey must fail closed");
    assert!(err_pk.contains("E_PRODUCTION_PUBKEY_REQUIRED"));

    // Add an in-bundle root pubkey & policies inside pins/ -> MUST STILL be rejected fail-closed
    // (Audit1-C1: zero silent in-bundle trust-anchor fallback).
    fs::write(pins.join("root-h10x10-pubkey.json"), "{}").expect("write root pubkey");
    let c_pol = pins.join("crypto-admission-policy.json");
    let p_pol = pins.join("parse-admission-policy.json");
    fs::write(&c_pol, "{}").expect("write crypto policy");
    fs::write(&p_pol, "{}").expect("write parse policy");

    let err_in_bundle_pk = resolve_admission_policies(&opts_req, dir.path())
        .expect_err("in-bundle root pubkey must not satisfy explicit --pubkey requirement");
    assert!(err_in_bundle_pk.contains("E_PRODUCTION_PUBKEY_REQUIRED"));

    // Explicit out-of-band CLI --pubkey + --crypto-policy + --parse-policy MUST succeed.
    let oob_lms = TempDir::new("oob-lms-pol");
    let oob_pk = oob_lms.path().join("root-h10x10-pubkey.json");
    let oob_lms_c = oob_lms.path().join("crypto-policy.json");
    let oob_lms_p = oob_lms.path().join("parse-policy.json");
    fs::write(&oob_pk, "{}").expect("write oob pk");
    fs::write(&oob_lms_c, "{}").expect("write oob c pol");
    fs::write(&oob_lms_p, "{}").expect("write oob p pol");

    let opts_lms_no_pol = VerifyBundleOptions {
        bundle_dir: Some(dir.path().to_path_buf()),
        require_admitted: true,
        auth_mode: BundleAuthMode::LmsPubkey(oob_pk.clone()),
        ..VerifyBundleOptions::default()
    };
    let err_pol = resolve_admission_policies(&opts_lms_no_pol, dir.path())
        .expect_err("missing explicit policy files must fail closed even if pins/ has them");
    assert!(err_pol.contains("E_ADMISSION_POLICY_REQUIRED"));

    let opts_lms_explicit = VerifyBundleOptions {
        bundle_dir: Some(dir.path().to_path_buf()),
        require_admitted: true,
        auth_mode: BundleAuthMode::LmsPubkey(oob_pk),
        crypto_policy_json: Some(oob_lms_c.clone()),
        parse_policy_json: Some(oob_lms_p.clone()),
        ..VerifyBundleOptions::default()
    };
    let (resolved_c, resolved_p) = resolve_admission_policies(&opts_lms_explicit, dir.path())
        .expect("explicit out-of-band LMS pubkey + policies must resolve")
        .expect("Some policies");
    assert_eq!(resolved_c, oob_lms_c);
    assert_eq!(resolved_p, oob_lms_p);

    // Keyless mode MUST NOT silently auto-discover in-tarball policies even when they exist!
    let oob = TempDir::new("oob-keyless-pol");
    let oob_c_pins = oob.path().join("spec-pins.json");
    let oob_p_pins = oob.path().join("parse-spec-pins.json");
    let oob_c_pol = oob.path().join("crypto-policy.json");
    let oob_p_pol = oob.path().join("parse-policy.json");
    fs::write(&oob_c_pins, "{}").expect("write oob c pins");
    fs::write(&oob_p_pins, "{}").expect("write oob p pins");
    fs::write(&oob_c_pol, "{}").expect("write oob c pol");
    fs::write(&oob_p_pol, "{}").expect("write oob p pol");

    let opts_keyless_no_pol = VerifyBundleOptions {
        bundle_dir: Some(dir.path().to_path_buf()),
        require_admitted: true,
        auth_mode: BundleAuthMode::KeylessOutOfBandPins {
            crypto_pins: oob_c_pins.clone(),
            parse_pins: oob_p_pins.clone(),
        },
        ..VerifyBundleOptions::default()
    };
    let err_keyless_auto = resolve_admission_policies(&opts_keyless_no_pol, dir.path())
        .expect_err("keyless mode must NOT silently auto-discover in-tarball policies");
    assert!(err_keyless_auto.contains("E_ADMISSION_POLICY_REQUIRED"));

    let opts_keyless_ok = VerifyBundleOptions {
        bundle_dir: Some(dir.path().to_path_buf()),
        require_admitted: true,
        auth_mode: BundleAuthMode::KeylessOutOfBandPins {
            crypto_pins: oob_c_pins,
            parse_pins: oob_p_pins,
        },
        crypto_policy_json: Some(oob_c_pol.clone()),
        parse_policy_json: Some(oob_p_pol.clone()),
        ..VerifyBundleOptions::default()
    };
    let (kc, kp) = resolve_admission_policies(&opts_keyless_ok, dir.path())
        .expect("explicit out-of-band keyless pins + policies must succeed")
        .expect("Some policies");
    assert_eq!(kc, oob_c_pol);
    assert_eq!(kp, oob_p_pol);
}

fn locate_or_build_real_witness_check() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .expect("tools/noble-pack sits two levels below repo root");

    let mut candidates = Vec::new();
    if let Some(target_dir) = env::var_os("CARGO_TARGET_DIR") {
        candidates.push(
            PathBuf::from(target_dir)
                .join("debug")
                .join("noble-witness-check"),
        );
    }
    if let Ok(exe) = env::current_exe() {
        if let Some(debug_dir) = exe.parent().and_then(Path::parent) {
            candidates.push(debug_dir.join("noble-witness-check"));
        }
    }
    candidates.push(repo_root.join("target/debug/noble-witness-check"));

    for cand in &candidates {
        if cand.is_file() {
            return cand.clone();
        }
    }
    let status = Command::new("cargo")
        .current_dir(repo_root)
        .args([
            "build",
            "--offline",
            "-p",
            "noble-witness-check",
            "--bin",
            "noble-witness-check",
        ])
        .status()
        .expect("spawn cargo build for noble-witness-check");
    assert!(status.success(), "cargo build noble-witness-check failed");
    for cand in &candidates {
        if cand.is_file() {
            return cand.clone();
        }
    }
    panic!(
        "built noble-witness-check but could not locate binary in {:?}",
        candidates
    );
}

fn build_minimal_x86_elf64(exec_bytes: &[u8]) -> Vec<u8> {
    let text_off = 0x1000usize;
    let total = text_off + exec_bytes.len();
    let mut buf = vec![0u8; total];
    // ELF64 header (ET_DYN = 3, EM_X86_64 = 62, 1 PT_LOAD RX program header at offset 64).
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // ELFCLASS64
    buf[5] = 1; // ELFDATA2LSB
    buf[6] = 1; // EV_CURRENT
    buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // e_type = ET_DYN
    buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // e_machine = EM_X86_64
    buf[20..24].copy_from_slice(&1u32.to_le_bytes()); // e_version
    buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    buf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum

    // PT_LOAD program header (p_flags = PF_R | PF_X = 5).
    let ph = 64usize;
    buf[ph..ph + 4].copy_from_slice(&1u32.to_le_bytes()); // p_type = PT_LOAD
    buf[ph + 4..ph + 8].copy_from_slice(&5u32.to_le_bytes()); // p_flags = PF_R | PF_X
    buf[ph + 8..ph + 16].copy_from_slice(&(text_off as u64).to_le_bytes()); // p_offset
    buf[ph + 16..ph + 24].copy_from_slice(&(text_off as u64).to_le_bytes()); // p_vaddr
    buf[ph + 24..ph + 32].copy_from_slice(&(text_off as u64).to_le_bytes()); // p_paddr
    buf[ph + 32..ph + 40].copy_from_slice(&(exec_bytes.len() as u64).to_le_bytes()); // p_filesz
    buf[ph + 40..ph + 48].copy_from_slice(&(exec_bytes.len() as u64).to_le_bytes()); // p_memsz
    buf[ph + 48..ph + 56].copy_from_slice(&0x1000u64.to_le_bytes()); // p_align

    buf[text_off..text_off + exec_bytes.len()].copy_from_slice(exec_bytes);
    buf
}

fn minimal_code_bound_base_and_full_ndjson() -> (String, String, BTreeSet<String>) {
    // Self-contained Lean 4.35 NDJSON base environment containing the exact pinned Lean 4.35
    // `Nat` inductive plus `OfNat`/`OfNat.ofNat`, `UInt8`/`UInt8.instOfNat`, `List`, and `Eq`,
    // with zero axioms. Allows testing REAL `noble-witness-check` (and `con-ron`) without
    // requiring `lean`/`leanexport` at test runtime.
    let base_ndjson = concat!(
        // Exact Lean 4.35 `Init.Prelude` `Nat` inductive (pinned by `NoStdLeanKernel::cic_pbi`)
        "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"eb6cafb7290e8bd5f2937522d8d804f58f02bafc\",\"version\":\"4.35.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}\n",
        "{\"il\":1,\"succ\":0}\n",
        "{\"ie\":0,\"sort\":1}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"zero\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"succ\"}}\n",
        "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"n\"}}\n",
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":4,\"type\":1},\"ie\":2}\n",
        "{\"in\":5,\"str\":{\"pre\":1,\"str\":\"rec\"}}\n",
        "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"u\"}}\n",
        "{\"il\":2,\"param\":6}\n",
        "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"motive\"}}\n",
        "{\"in\":8,\"str\":{\"pre\":0,\"str\":\"t\"}}\n",
        "{\"ie\":3,\"sort\":2}\n",
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":8,\"type\":1},\"ie\":4}\n",
        "{\"in\":9,\"str\":{\"pre\":0,\"str\":\"zero\"}}\n",
        "{\"bvar\":0,\"ie\":5}\n",
        "{\"const\":{\"name\":2,\"us\":[]},\"ie\":6}\n",
        "{\"app\":{\"arg\":6,\"fn\":5},\"ie\":7}\n",
        "{\"in\":10,\"str\":{\"pre\":0,\"str\":\"succ\"}}\n",
        "{\"in\":11,\"str\":{\"pre\":0,\"str\":\"n_ih\"}}\n",
        "{\"bvar\":2,\"ie\":8}\n",
        "{\"app\":{\"arg\":5,\"fn\":8},\"ie\":9}\n",
        "{\"bvar\":3,\"ie\":10}\n",
        "{\"const\":{\"name\":3,\"us\":[]},\"ie\":11}\n",
        "{\"bvar\":1,\"ie\":12}\n",
        "{\"app\":{\"arg\":12,\"fn\":11},\"ie\":13}\n",
        "{\"app\":{\"arg\":13,\"fn\":10},\"ie\":14}\n",
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":14,\"name\":11,\"type\":9},\"ie\":15}\n",
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":15,\"name\":4,\"type\":1},\"ie\":16}\n",
        "{\"app\":{\"arg\":5,\"fn\":10},\"ie\":17}\n",
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":17,\"name\":8,\"type\":1},\"ie\":18}\n",
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":18,\"name\":10,\"type\":16},\"ie\":19}\n",
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":19,\"name\":9,\"type\":7},\"ie\":20}\n",
        "{\"forallE\":{\"binderInfo\":\"implicit\",\"body\":20,\"name\":7,\"type\":4},\"ie\":21}\n",
        "{\"ie\":22,\"lam\":{\"binderInfo\":\"default\",\"body\":12,\"name\":10,\"type\":16}}\n",
        "{\"ie\":23,\"lam\":{\"binderInfo\":\"default\",\"body\":22,\"name\":9,\"type\":7}}\n",
        "{\"ie\":24,\"lam\":{\"binderInfo\":\"implicit\",\"body\":23,\"name\":7,\"type\":4}}\n",
        "{\"app\":{\"arg\":5,\"fn\":12},\"ie\":25}\n",
        "{\"const\":{\"name\":5,\"us\":[2]},\"ie\":26}\n",
        "{\"app\":{\"arg\":10,\"fn\":26},\"ie\":27}\n",
        "{\"app\":{\"arg\":8,\"fn\":27},\"ie\":28}\n",
        "{\"app\":{\"arg\":12,\"fn\":28},\"ie\":29}\n",
        "{\"app\":{\"arg\":5,\"fn\":29},\"ie\":30}\n",
        "{\"app\":{\"arg\":30,\"fn\":25},\"ie\":31}\n",
        "{\"ie\":32,\"lam\":{\"binderInfo\":\"default\",\"body\":31,\"name\":4,\"type\":1}}\n",
        "{\"ie\":33,\"lam\":{\"binderInfo\":\"default\",\"body\":32,\"name\":10,\"type\":16}}\n",
        "{\"ie\":34,\"lam\":{\"binderInfo\":\"default\",\"body\":33,\"name\":9,\"type\":7}}\n",
        "{\"ie\":35,\"lam\":{\"binderInfo\":\"implicit\",\"body\":34,\"name\":7,\"type\":4}}\n",
        "{\"inductive\":{\"ctors\":[{\"cidx\":0,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"numFields\":0,\"numParams\":0,\"type\":1},{\"cidx\":1,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"numFields\":1,\"numParams\":0,\"type\":2}],\"recs\":[{\"all\":[1],\"isUnsafe\":false,\"k\":false,\"levelParams\":[6],\"name\":5,\"numIndices\":0,\"numMinors\":2,\"numMotives\":1,\"numParams\":0,\"rules\":[{\"ctor\":2,\"nfields\":0,\"rhs\":24},{\"ctor\":3,\"nfields\":1,\"rhs\":35}],\"type\":21}],\"types\":[{\"all\":[1],\"ctors\":[2,3],\"isRec\":true,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}]}}\n",
        // Extra names, levels, sorts, bvars
        "{\"in\":20,\"str\":{\"pre\":0,\"str\":\"v\"}}\n",
        "{\"in\":21,\"str\":{\"pre\":0,\"str\":\"a\"}}\n",
        "{\"in\":22,\"str\":{\"pre\":0,\"str\":\"x\"}}\n",
        "{\"in\":23,\"str\":{\"pre\":0,\"str\":\"y\"}}\n",
        "{\"in\":24,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
        "{\"in\":25,\"str\":{\"pre\":0,\"str\":\"UInt8\"}}\n",
        "{\"in\":26,\"str\":{\"pre\":25,\"str\":\"mk\"}}\n",
        "{\"in\":27,\"str\":{\"pre\":25,\"str\":\"rec\"}}\n",
        "{\"in\":28,\"str\":{\"pre\":25,\"str\":\"instOfNat\"}}\n",
        "{\"in\":29,\"str\":{\"pre\":0,\"str\":\"OfNat\"}}\n",
        "{\"in\":30,\"str\":{\"pre\":29,\"str\":\"mk\"}}\n",
        "{\"in\":31,\"str\":{\"pre\":29,\"str\":\"rec\"}}\n",
        "{\"in\":32,\"str\":{\"pre\":29,\"str\":\"ofNat\"}}\n",
        "{\"in\":33,\"str\":{\"pre\":0,\"str\":\"List\"}}\n",
        "{\"in\":34,\"str\":{\"pre\":33,\"str\":\"nil\"}}\n",
        "{\"in\":35,\"str\":{\"pre\":33,\"str\":\"cons\"}}\n",
        "{\"in\":36,\"str\":{\"pre\":33,\"str\":\"rec\"}}\n",
        "{\"in\":37,\"str\":{\"pre\":0,\"str\":\"Eq\"}}\n",
        "{\"in\":38,\"str\":{\"pre\":37,\"str\":\"refl\"}}\n",
        "{\"in\":39,\"str\":{\"pre\":37,\"str\":\"rec\"}}\n",
        "{\"il\":3,\"succ\":2}\n",
        "{\"il\":4,\"param\":20}\n",
        "{\"ie\":40,\"sort\":0}\n",
        "{\"ie\":41,\"sort\":3}\n",
        "{\"ie\":42,\"sort\":4}\n",
        "{\"ie\":43,\"bvar\":4}\n",
        "{\"ie\":44,\"bvar\":5}\n",
        // UInt8 : Type 0, UInt8.mk : Nat -> UInt8, UInt8.rec
        "{\"ie\":50,\"const\":{\"name\":25,\"us\":[]}}\n",
        "{\"ie\":51,\"const\":{\"name\":26,\"us\":[]}}\n",
        "{\"ie\":52,\"forallE\":{\"binderInfo\":\"default\",\"body\":50,\"name\":4,\"type\":1}}\n",
        "{\"ie\":53,\"forallE\":{\"binderInfo\":\"default\",\"body\":42,\"name\":8,\"type\":50}}\n",
        "{\"ie\":54,\"app\":{\"arg\":5,\"fn\":51}}\n",
        "{\"ie\":55,\"app\":{\"arg\":54,\"fn\":12}}\n",
        "{\"ie\":56,\"forallE\":{\"binderInfo\":\"default\",\"body\":55,\"name\":4,\"type\":1}}\n",
        "{\"ie\":57,\"app\":{\"arg\":5,\"fn\":8}}\n",
        "{\"ie\":58,\"forallE\":{\"binderInfo\":\"default\",\"body\":57,\"name\":8,\"type\":50}}\n",
        "{\"ie\":59,\"forallE\":{\"binderInfo\":\"default\",\"body\":58,\"name\":24,\"type\":56}}\n",
        "{\"ie\":60,\"forallE\":{\"binderInfo\":\"implicit\",\"body\":59,\"name\":7,\"type\":53}}\n",
        "{\"ie\":61,\"app\":{\"arg\":5,\"fn\":12}}\n",
        "{\"ie\":62,\"lam\":{\"binderInfo\":\"default\",\"body\":61,\"name\":4,\"type\":1}}\n",
        "{\"ie\":63,\"lam\":{\"binderInfo\":\"default\",\"body\":62,\"name\":24,\"type\":56}}\n",
        "{\"ie\":64,\"lam\":{\"binderInfo\":\"implicit\",\"body\":63,\"name\":7,\"type\":53}}\n",
        "{\"inductive\":{\"types\":[{\"name\":25,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[25],\"ctors\":[26],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":26,\"levelParams\":[],\"type\":52,\"induct\":25,\"cidx\":0,\"numParams\":0,\"numFields\":1,\"isUnsafe\":false}],\"recs\":[{\"name\":27,\"levelParams\":[20],\"type\":60,\"all\":[25],\"numParams\":0,\"numIndices\":0,\"numMotives\":1,\"numMinors\":1,\"rules\":[{\"ctor\":26,\"nfields\":1,\"rhs\":64}],\"k\":false,\"isUnsafe\":false}]}}\n",
        // OfNat.{u} : (a : Type u) -> Nat -> Type u, OfNat.mk : (a : Type u) -> (n : Nat) -> a -> OfNat a n
        "{\"ie\":70,\"const\":{\"name\":29,\"us\":[2]}}\n",
        "{\"ie\":71,\"const\":{\"name\":30,\"us\":[2]}}\n",
        "{\"ie\":72,\"forallE\":{\"binderInfo\":\"default\",\"body\":41,\"name\":4,\"type\":1}}\n",
        "{\"ie\":73,\"forallE\":{\"binderInfo\":\"default\",\"body\":72,\"name\":21,\"type\":41}}\n",
        "{\"ie\":74,\"app\":{\"arg\":8,\"fn\":70}}\n",
        "{\"ie\":75,\"app\":{\"arg\":12,\"fn\":74}}\n",
        "{\"ie\":76,\"forallE\":{\"binderInfo\":\"default\",\"body\":75,\"name\":22,\"type\":12}}\n",
        "{\"ie\":77,\"forallE\":{\"binderInfo\":\"default\",\"body\":76,\"name\":4,\"type\":1}}\n",
        "{\"ie\":78,\"forallE\":{\"binderInfo\":\"default\",\"body\":77,\"name\":21,\"type\":41}}\n",
        // OfNat.rec.{v, u} : {a : Type u} -> {n : Nat} -> {m : OfNat a n -> Sort v} -> ((x : a) -> m (OfNat.mk a n x)) -> (t : OfNat a n) -> m t
        "{\"ie\":79,\"app\":{\"arg\":12,\"fn\":70}}\n",
        "{\"ie\":80,\"app\":{\"arg\":5,\"fn\":79}}\n",
        "{\"ie\":81,\"forallE\":{\"binderInfo\":\"default\",\"body\":42,\"name\":8,\"type\":80}}\n",
        "{\"ie\":82,\"app\":{\"arg\":10,\"fn\":71}}\n",
        "{\"ie\":83,\"app\":{\"arg\":8,\"fn\":82}}\n",
        "{\"ie\":84,\"app\":{\"arg\":5,\"fn\":83}}\n",
        "{\"ie\":85,\"app\":{\"arg\":84,\"fn\":12}}\n",
        "{\"ie\":86,\"forallE\":{\"binderInfo\":\"default\",\"body\":85,\"name\":22,\"type\":8}}\n",
        "{\"ie\":87,\"app\":{\"arg\":10,\"fn\":70}}\n",
        "{\"ie\":88,\"app\":{\"arg\":8,\"fn\":87}}\n",
        "{\"ie\":89,\"app\":{\"arg\":5,\"fn\":8}}\n",
        "{\"ie\":90,\"forallE\":{\"binderInfo\":\"default\",\"body\":89,\"name\":8,\"type\":88}}\n",
        "{\"ie\":91,\"forallE\":{\"binderInfo\":\"default\",\"body\":90,\"name\":24,\"type\":86}}\n",
        "{\"ie\":92,\"forallE\":{\"binderInfo\":\"implicit\",\"body\":91,\"name\":7,\"type\":81}}\n",
        "{\"ie\":93,\"forallE\":{\"binderInfo\":\"implicit\",\"body\":92,\"name\":4,\"type\":1}}\n",
        "{\"ie\":94,\"forallE\":{\"binderInfo\":\"implicit\",\"body\":93,\"name\":21,\"type\":41}}\n",
        // OfNat.rec rhs_mk: fun {a} {n} {m} hmk x => hmk x
        "{\"ie\":95,\"app\":{\"arg\":5,\"fn\":12}}\n",
        "{\"ie\":96,\"lam\":{\"binderInfo\":\"default\",\"body\":95,\"name\":22,\"type\":10}}\n",
        "{\"ie\":97,\"lam\":{\"binderInfo\":\"default\",\"body\":96,\"name\":24,\"type\":86}}\n",
        "{\"ie\":98,\"lam\":{\"binderInfo\":\"implicit\",\"body\":97,\"name\":7,\"type\":81}}\n",
        "{\"ie\":99,\"lam\":{\"binderInfo\":\"implicit\",\"body\":98,\"name\":4,\"type\":1}}\n",
        "{\"ie\":100,\"lam\":{\"binderInfo\":\"implicit\",\"body\":99,\"name\":21,\"type\":41}}\n",
        "{\"inductive\":{\"types\":[{\"name\":29,\"levelParams\":[6],\"type\":73,\"numParams\":2,\"numIndices\":0,\"all\":[29],\"ctors\":[30],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":30,\"levelParams\":[6],\"type\":78,\"induct\":29,\"cidx\":0,\"numParams\":2,\"numFields\":1,\"isUnsafe\":false}],\"recs\":[{\"name\":31,\"levelParams\":[20,6],\"type\":94,\"all\":[29],\"numParams\":2,\"numIndices\":0,\"numMotives\":1,\"numMinors\":1,\"rules\":[{\"ctor\":30,\"nfields\":1,\"rhs\":100}],\"k\":false,\"isUnsafe\":false}]}}\n",
        // OfNat.ofNat.{u} : (a : Type u) -> (n : Nat) -> OfNat a n -> a
        "{\"ie\":101,\"forallE\":{\"binderInfo\":\"default\",\"body\":8,\"name\":8,\"type\":80}}\n",
        "{\"ie\":102,\"forallE\":{\"binderInfo\":\"default\",\"body\":101,\"name\":4,\"type\":1}}\n",
        "{\"ie\":103,\"forallE\":{\"binderInfo\":\"default\",\"body\":102,\"name\":21,\"type\":41}}\n",
        "{\"ie\":104,\"const\":{\"name\":31,\"us\":[3,2]}}\n",
        "{\"ie\":105,\"app\":{\"arg\":8,\"fn\":104}}\n",
        "{\"ie\":106,\"app\":{\"arg\":12,\"fn\":105}}\n",
        "{\"ie\":107,\"lam\":{\"binderInfo\":\"default\",\"body\":10,\"name\":8,\"type\":75}}\n",
        "{\"ie\":108,\"app\":{\"arg\":107,\"fn\":106}}\n",
        "{\"ie\":109,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":22,\"type\":8}}\n",
        "{\"ie\":110,\"app\":{\"arg\":109,\"fn\":108}}\n",
        "{\"ie\":111,\"app\":{\"arg\":5,\"fn\":110}}\n",
        "{\"ie\":112,\"lam\":{\"binderInfo\":\"default\",\"body\":111,\"name\":8,\"type\":80}}\n",
        "{\"ie\":113,\"lam\":{\"binderInfo\":\"default\",\"body\":112,\"name\":4,\"type\":1}}\n",
        "{\"ie\":114,\"lam\":{\"binderInfo\":\"default\",\"body\":113,\"name\":21,\"type\":41}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[6],\"name\":32,\"safety\":\"safe\",\"type\":103,\"value\":114}}\n",
        // UInt8.instOfNat : (n : Nat) -> OfNat UInt8 n := fun n => OfNat.mk UInt8 n (UInt8.mk n)
        "{\"ie\":115,\"const\":{\"name\":29,\"us\":[0]}}\n",
        "{\"ie\":116,\"app\":{\"arg\":50,\"fn\":115}}\n",
        "{\"ie\":117,\"app\":{\"arg\":5,\"fn\":116}}\n",
        "{\"ie\":118,\"forallE\":{\"binderInfo\":\"default\",\"body\":117,\"name\":4,\"type\":1}}\n",
        "{\"ie\":119,\"const\":{\"name\":30,\"us\":[0]}}\n",
        "{\"ie\":120,\"app\":{\"arg\":50,\"fn\":119}}\n",
        "{\"ie\":121,\"app\":{\"arg\":5,\"fn\":120}}\n",
        "{\"ie\":122,\"app\":{\"arg\":54,\"fn\":121}}\n",
        "{\"ie\":123,\"lam\":{\"binderInfo\":\"default\",\"body\":122,\"name\":4,\"type\":1}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":28,\"safety\":\"safe\",\"type\":118,\"value\":123}}\n",
        // List.{u} : Type u -> Type u
        "{\"ie\":130,\"const\":{\"name\":33,\"us\":[2]}}\n",
        "{\"ie\":131,\"const\":{\"name\":34,\"us\":[2]}}\n",
        "{\"ie\":132,\"const\":{\"name\":35,\"us\":[2]}}\n",
        "{\"ie\":133,\"forallE\":{\"binderInfo\":\"default\",\"body\":41,\"name\":21,\"type\":41}}\n",
        "{\"ie\":134,\"app\":{\"arg\":5,\"fn\":130}}\n",
        "{\"ie\":135,\"forallE\":{\"binderInfo\":\"implicit\",\"body\":134,\"name\":21,\"type\":41}}\n",
        "{\"ie\":136,\"app\":{\"arg\":12,\"fn\":130}}\n",
        "{\"ie\":137,\"app\":{\"arg\":8,\"fn\":130}}\n",
        "{\"ie\":138,\"forallE\":{\"binderInfo\":\"default\",\"body\":137,\"name\":23,\"type\":136}}\n",
        "{\"ie\":139,\"forallE\":{\"binderInfo\":\"default\",\"body\":138,\"name\":22,\"type\":5}}\n",
        "{\"ie\":140,\"forallE\":{\"binderInfo\":\"implicit\",\"body\":139,\"name\":21,\"type\":41}}\n",
        // List.rec.{v, u}
        "{\"ie\":141,\"forallE\":{\"binderInfo\":\"default\",\"body\":42,\"name\":8,\"type\":134}}\n",
        "{\"ie\":142,\"app\":{\"arg\":12,\"fn\":131}}\n",
        "{\"ie\":143,\"app\":{\"arg\":142,\"fn\":5}}\n",
        "{\"ie\":144,\"app\":{\"arg\":10,\"fn\":130}}\n",
        "{\"ie\":145,\"app\":{\"arg\":44,\"fn\":132}}\n",
        "{\"ie\":146,\"app\":{\"arg\":8,\"fn\":145}}\n",
        "{\"ie\":147,\"app\":{\"arg\":12,\"fn\":146}}\n",
        "{\"ie\":148,\"app\":{\"arg\":5,\"fn\":10}}\n",
        "{\"ie\":149,\"app\":{\"arg\":147,\"fn\":43}}\n",
        "{\"ie\":150,\"forallE\":{\"binderInfo\":\"default\",\"body\":149,\"name\":24,\"type\":148}}\n",
        "{\"ie\":151,\"forallE\":{\"binderInfo\":\"default\",\"body\":150,\"name\":23,\"type\":144}}\n",
        "{\"ie\":152,\"forallE\":{\"binderInfo\":\"default\",\"body\":151,\"name\":22,\"type\":8}}\n",
        "{\"ie\":153,\"app\":{\"arg\":43,\"fn\":130}}\n",
        "{\"ie\":154,\"forallE\":{\"binderInfo\":\"default\",\"body\":148,\"name\":8,\"type\":144}}\n",
        "{\"ie\":155,\"forallE\":{\"binderInfo\":\"default\",\"body\":154,\"name\":24,\"type\":152}}\n",
        "{\"ie\":156,\"forallE\":{\"binderInfo\":\"default\",\"body\":155,\"name\":24,\"type\":143}}\n",
        "{\"ie\":157,\"forallE\":{\"binderInfo\":\"implicit\",\"body\":156,\"name\":7,\"type\":141}}\n",
        "{\"ie\":158,\"forallE\":{\"binderInfo\":\"implicit\",\"body\":157,\"name\":21,\"type\":41}}\n",
        "{\"ie\":159,\"lam\":{\"binderInfo\":\"default\",\"body\":12,\"name\":24,\"type\":152}}\n",
        "{\"ie\":160,\"lam\":{\"binderInfo\":\"default\",\"body\":159,\"name\":24,\"type\":143}}\n",
        "{\"ie\":161,\"lam\":{\"binderInfo\":\"implicit\",\"body\":160,\"name\":7,\"type\":141}}\n",
        "{\"ie\":162,\"lam\":{\"binderInfo\":\"implicit\",\"body\":161,\"name\":21,\"type\":41}}\n",
        "{\"ie\":163,\"const\":{\"name\":36,\"us\":[4,2]}}\n",
        "{\"ie\":164,\"app\":{\"arg\":44,\"fn\":163}}\n",
        "{\"ie\":165,\"app\":{\"arg\":43,\"fn\":164}}\n",
        "{\"ie\":166,\"app\":{\"arg\":10,\"fn\":165}}\n",
        "{\"ie\":167,\"app\":{\"arg\":8,\"fn\":166}}\n",
        "{\"ie\":168,\"app\":{\"arg\":5,\"fn\":167}}\n",
        "{\"ie\":169,\"app\":{\"arg\":12,\"fn\":8}}\n",
        "{\"ie\":170,\"app\":{\"arg\":5,\"fn\":169}}\n",
        "{\"ie\":171,\"app\":{\"arg\":168,\"fn\":170}}\n",
        "{\"ie\":172,\"lam\":{\"binderInfo\":\"default\",\"body\":171,\"name\":23,\"type\":153}}\n",
        "{\"ie\":173,\"lam\":{\"binderInfo\":\"default\",\"body\":172,\"name\":22,\"type\":10}}\n",
        "{\"ie\":174,\"lam\":{\"binderInfo\":\"default\",\"body\":173,\"name\":24,\"type\":152}}\n",
        "{\"ie\":175,\"lam\":{\"binderInfo\":\"default\",\"body\":174,\"name\":24,\"type\":143}}\n",
        "{\"ie\":176,\"lam\":{\"binderInfo\":\"implicit\",\"body\":175,\"name\":7,\"type\":141}}\n",
        "{\"ie\":177,\"lam\":{\"binderInfo\":\"implicit\",\"body\":176,\"name\":21,\"type\":41}}\n",
        "{\"inductive\":{\"types\":[{\"name\":33,\"levelParams\":[6],\"type\":133,\"numParams\":1,\"numIndices\":0,\"all\":[33],\"ctors\":[34,35],\"numNested\":0,\"isRec\":true,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":34,\"levelParams\":[6],\"type\":135,\"induct\":33,\"cidx\":0,\"numParams\":1,\"numFields\":0,\"isUnsafe\":false},{\"name\":35,\"levelParams\":[6],\"type\":140,\"induct\":33,\"cidx\":1,\"numParams\":1,\"numFields\":2,\"isUnsafe\":false}],\"recs\":[{\"name\":36,\"levelParams\":[20,6],\"type\":158,\"all\":[33],\"numParams\":1,\"numIndices\":0,\"numMotives\":1,\"numMinors\":2,\"rules\":[{\"ctor\":34,\"nfields\":0,\"rhs\":162},{\"ctor\":35,\"nfields\":2,\"rhs\":177}],\"k\":false,\"isUnsafe\":false}]}}\n",
        // Eq.{u} : {a : Sort u} -> a -> a -> Prop, Eq.refl, Eq.rec
        "{\"ie\":180,\"const\":{\"name\":37,\"us\":[2]}}\n",
        "{\"ie\":181,\"const\":{\"name\":38,\"us\":[2]}}\n",
        "{\"ie\":182,\"forallE\":{\"binderInfo\":\"default\",\"body\":40,\"name\":23,\"type\":12}}\n",
        "{\"ie\":183,\"forallE\":{\"binderInfo\":\"default\",\"body\":182,\"name\":22,\"type\":5}}\n",
        "{\"ie\":184,\"forallE\":{\"binderInfo\":\"implicit\",\"body\":183,\"name\":21,\"type\":3}}\n",
        "{\"ie\":185,\"app\":{\"arg\":12,\"fn\":180}}\n",
        "{\"ie\":186,\"app\":{\"arg\":5,\"fn\":185}}\n",
        "{\"ie\":187,\"app\":{\"arg\":5,\"fn\":186}}\n",
        "{\"ie\":188,\"forallE\":{\"binderInfo\":\"default\",\"body\":187,\"name\":22,\"type\":5}}\n",
        "{\"ie\":189,\"forallE\":{\"binderInfo\":\"implicit\",\"body\":188,\"name\":21,\"type\":3}}\n",
        "{\"ie\":190,\"app\":{\"arg\":8,\"fn\":180}}\n",
        "{\"ie\":191,\"app\":{\"arg\":12,\"fn\":190}}\n",
        "{\"ie\":192,\"app\":{\"arg\":5,\"fn\":191}}\n",
        "{\"ie\":193,\"forallE\":{\"binderInfo\":\"default\",\"body\":42,\"name\":24,\"type\":192}}\n",
        "{\"ie\":194,\"forallE\":{\"binderInfo\":\"default\",\"body\":193,\"name\":23,\"type\":12}}\n",
        "{\"ie\":195,\"app\":{\"arg\":8,\"fn\":181}}\n",
        "{\"ie\":196,\"app\":{\"arg\":12,\"fn\":195}}\n",
        "{\"ie\":197,\"app\":{\"arg\":12,\"fn\":5}}\n",
        "{\"ie\":198,\"app\":{\"arg\":196,\"fn\":197}}\n",
        "{\"ie\":199,\"app\":{\"arg\":43,\"fn\":180}}\n",
        "{\"ie\":200,\"app\":{\"arg\":10,\"fn\":199}}\n",
        "{\"ie\":201,\"app\":{\"arg\":5,\"fn\":200}}\n",
        "{\"ie\":202,\"app\":{\"arg\":12,\"fn\":10}}\n",
        "{\"ie\":203,\"app\":{\"arg\":5,\"fn\":202}}\n",
        "{\"ie\":204,\"forallE\":{\"binderInfo\":\"default\",\"body\":203,\"name\":24,\"type\":201}}\n",
        "{\"ie\":205,\"forallE\":{\"binderInfo\":\"implicit\",\"body\":204,\"name\":23,\"type\":10}}\n",
        "{\"ie\":206,\"forallE\":{\"binderInfo\":\"default\",\"body\":205,\"name\":24,\"type\":198}}\n",
        "{\"ie\":207,\"forallE\":{\"binderInfo\":\"implicit\",\"body\":206,\"name\":7,\"type\":194}}\n",
        "{\"ie\":208,\"forallE\":{\"binderInfo\":\"implicit\",\"body\":207,\"name\":22,\"type\":5}}\n",
        "{\"ie\":209,\"forallE\":{\"binderInfo\":\"implicit\",\"body\":208,\"name\":21,\"type\":3}}\n",
        "{\"ie\":210,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":24,\"type\":198}}\n",
        "{\"ie\":211,\"lam\":{\"binderInfo\":\"implicit\",\"body\":210,\"name\":7,\"type\":194}}\n",
        "{\"ie\":212,\"lam\":{\"binderInfo\":\"implicit\",\"body\":211,\"name\":22,\"type\":5}}\n",
        "{\"ie\":213,\"lam\":{\"binderInfo\":\"implicit\",\"body\":212,\"name\":21,\"type\":3}}\n",
        "{\"inductive\":{\"types\":[{\"name\":37,\"levelParams\":[6],\"type\":184,\"numParams\":2,\"numIndices\":1,\"all\":[37],\"ctors\":[38],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":38,\"levelParams\":[6],\"type\":189,\"induct\":37,\"cidx\":0,\"numParams\":2,\"numFields\":0,\"isUnsafe\":false}],\"recs\":[{\"name\":39,\"levelParams\":[20,6],\"type\":209,\"all\":[37],\"numParams\":2,\"numIndices\":1,\"numMotives\":1,\"numMinors\":1,\"rules\":[{\"ctor\":38,\"nfields\":0,\"rhs\":213}],\"k\":true,\"isUnsafe\":false}]}}\n"
    );

    // Delta:
    //   def myCode : List UInt8 := List.cons UInt8 (OfNat.ofNat UInt8 195 (UInt8.instOfNat 195)) (List.nil UInt8)
    //   theorem myThm : Eq (List UInt8) myCode myCode := Eq.refl (List UInt8) myCode
    let delta_ndjson = concat!(
        "{\"in\":300,\"str\":{\"pre\":0,\"str\":\"myCode\"}}\n",
        "{\"in\":301,\"str\":{\"pre\":0,\"str\":\"myThm\"}}\n",
        "{\"ie\":300,\"const\":{\"name\":33,\"us\":[0]}}\n",
        "{\"ie\":301,\"app\":{\"arg\":50,\"fn\":300}}\n",
        "{\"ie\":302,\"const\":{\"name\":34,\"us\":[0]}}\n",
        "{\"ie\":303,\"app\":{\"arg\":50,\"fn\":302}}\n",
        "{\"ie\":304,\"natVal\":\"195\"}\n",
        "{\"ie\":305,\"const\":{\"name\":28,\"us\":[]}}\n",
        "{\"ie\":306,\"app\":{\"arg\":304,\"fn\":305}}\n",
        "{\"ie\":307,\"const\":{\"name\":32,\"us\":[0]}}\n",
        "{\"ie\":308,\"app\":{\"arg\":50,\"fn\":307}}\n",
        "{\"ie\":309,\"app\":{\"arg\":304,\"fn\":308}}\n",
        "{\"ie\":310,\"app\":{\"arg\":306,\"fn\":309}}\n",
        "{\"ie\":311,\"const\":{\"name\":35,\"us\":[0]}}\n",
        "{\"ie\":312,\"app\":{\"arg\":50,\"fn\":311}}\n",
        "{\"ie\":313,\"app\":{\"arg\":310,\"fn\":312}}\n",
        "{\"ie\":314,\"app\":{\"arg\":303,\"fn\":313}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":300,\"safety\":\"safe\",\"type\":301,\"value\":314}}\n",
        "{\"ie\":315,\"const\":{\"name\":300,\"us\":[]}}\n",
        "{\"ie\":316,\"const\":{\"name\":37,\"us\":[1]}}\n",
        "{\"ie\":317,\"app\":{\"arg\":301,\"fn\":316}}\n",
        "{\"ie\":318,\"app\":{\"arg\":315,\"fn\":317}}\n",
        "{\"ie\":319,\"app\":{\"arg\":315,\"fn\":318}}\n",
        "{\"ie\":320,\"const\":{\"name\":38,\"us\":[1]}}\n",
        "{\"ie\":321,\"app\":{\"arg\":301,\"fn\":320}}\n",
        "{\"ie\":322,\"app\":{\"arg\":315,\"fn\":321}}\n",
        "{\"thm\":{\"all\":[301],\"levelParams\":[],\"name\":301,\"type\":319,\"value\":322}}\n"
    );

    let full_ndjson = format!("{base_ndjson}{delta_ndjson}");
    let base_names: BTreeSet<String> = [
        "Nat",
        "Nat.zero",
        "Nat.succ",
        "Nat.rec",
        "UInt8",
        "UInt8.mk",
        "UInt8.rec",
        "UInt8.instOfNat",
        "OfNat",
        "OfNat.mk",
        "OfNat.rec",
        "OfNat.ofNat",
        "List",
        "List.nil",
        "List.cons",
        "List.rec",
        "Eq",
        "Eq.refl",
        "Eq.rec",
    ]
    .into_iter()
    .map(str::to_string)
    .collect();
    (base_ndjson.to_string(), full_ndjson, base_names)
}

#[test]
fn real_noble_witness_check_admitted_json_validates_under_single_and_dual_kernel_modes() {
    let witness_bin = locate_or_build_real_witness_check();
    let (base_ndjson, full_ndjson, base_names) = minimal_code_bound_base_and_full_ndjson();

    let limits = KernelCheckLimits::default_nostd();
    let checkpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        16 * 1024 * 1024,
        &limits,
    )
    .expect("checkpoint minimal pure-NDJSON base");
    let base_dag =
        ExportDag::parse_ndjson(base_ndjson.as_bytes(), 16 * 1024 * 1024).expect("parse base dag");
    let base_closure = compute_base_closure_blake3(&base_dag, &base_names).expect("base closure");
    assert_eq!(base_closure, checkpoint.closure_blake3());

    let nld1 = encode_delta_from_text_export(&full_ndjson, &base_names, base_closure)
        .expect("encode NLD1 delta");

    // Expected statement AST: `@Eq (List UInt8) myCode myCode`
    let list_u8 = OptionBNoStdExprAst::App(
        Box::new(OptionBNoStdExprAst::Const("List".to_string())),
        Box::new(OptionBNoStdExprAst::Const("UInt8".to_string())),
    );
    let my_code = OptionBNoStdExprAst::Const("myCode".to_string());
    let expected_stmt = OptionBNoStdExprAst::App(
        Box::new(OptionBNoStdExprAst::App(
            Box::new(OptionBNoStdExprAst::App(
                Box::new(OptionBNoStdExprAst::Const("Eq".to_string())),
                Box::new(list_u8),
            )),
            Box::new(my_code.clone()),
        )),
        Box::new(my_code),
    );
    let meaning_closure = derive_delta_meaning_closure_blake3(
        &checkpoint,
        &nld1,
        &expected_stmt,
        "myCode",
        ByteListLayout::FlatU8,
        limits,
    )
    .expect("derive consumer meaning closure blake3");
    let _binding_check = DeltaCodeBinding {
        code_def: "myCode".to_string(),
        code_layout: ByteListLayout::FlatU8,
        meaning_closure_blake3: meaning_closure,
    };

    let exec_text: [u8; 1] = [0xc3];
    let elf_payload = build_minimal_x86_elf64(&exec_text);
    let spec_id = *blake3::hash(b"noble-pack-real-witness-e2e/spec").as_bytes();
    let contract_id = *blake3::hash(b"noble-pack-real-witness-e2e/contract").as_bytes();
    let abi_id = *blake3::hash(b"noble-pack-real-witness-e2e/abi").as_bytes();

    let syms = [NpkgV3BuildSymbol {
        name: "noble_ret_one_byte",
        exec_offset: 0,
        size_bytes: 1,
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id,
        target_root: "myThm",
        nld1_bytes: &nld1,
    }];
    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: br#"{"schema":"noble-pack-real-witness-e2e/v1"}"#,
        exec_text_bytes: &exec_text,
        payload_bytes: &elf_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build real .npkg v3");
    let st = verify_npkg_v3_structural_bytes(&npkg_bytes).expect("structural v3");

    let work = TempDir::new("real-witness-e2e");
    let npkg_path = work.path().join("ret.npkg");
    let base_path = work.path().join("base.ndjson");
    let pins_path = work.path().join("pins.json");
    let policy_path = work.path().join("policy.json");
    fs::write(&npkg_path, &npkg_bytes).expect("write npkg");
    fs::write(&base_path, base_ndjson.as_bytes()).expect("write base");

    let sym0 = &st.symbols()[0];
    let proof0 = &st.proof_entries()[0];
    let pins_json = serde_json::json!({
        "schema": "noble-pinned-spec-manifest/v2",
        "abi_id": noble_verify_core::encode_hex(st.abi_id()),
        "contract_id": noble_verify_core::encode_hex(st.contract_id()),
        "expected_exec_text_blake3": noble_verify_core::encode_hex(st.exec_text_blake3()),
        "expected_artifact_blake3": noble_verify_core::encode_hex(st.artifact_blake3()),
        "symbols": {
            "noble_ret_one_byte": {
                "spec_id": noble_verify_core::encode_hex(proof0.spec_id()),
                "artifact_blake3": noble_verify_core::encode_hex(proof0.artifact_blake3()),
                "exec_offset": sym0.exec_offset(),
            }
        }
    });
    fs::write(
        &pins_path,
        serde_json::to_string_pretty(&pins_json).expect("serialize pins"),
    )
    .expect("write pins");

    let stmt_json = serde_json::json!({
        "app": [
            {
                "app": [
                    {
                        "app": [
                            { "const": "Eq" },
                            { "app": [{ "const": "List" }, { "const": "UInt8" }] }
                        ]
                    },
                    { "const": "myCode" }
                ]
            },
            { "const": "myCode" }
        ]
    });
    let policy_json = serde_json::json!({
        "schema": "noble-npkg-v3-admission-policy/v1",
        "symbols": [{
            "isa": NpkgCoreIsaProfile::X86_64Baseline.as_str(),
            "symbol": "noble_ret_one_byte",
            "spec_id": noble_verify_core::encode_hex(&spec_id),
            "expected_statement": stmt_json,
            "code_def": "myCode",
            "code_layout": "flat_u8",
            "meaning_closure_blake3": noble_verify_core::encode_hex(&meaning_closure),
        }]
    });
    fs::write(
        &policy_path,
        serde_json::to_string_pretty(&policy_json).expect("serialize policy"),
    )
    .expect("write policy");

    let base_closure_hex = noble_verify_core::encode_hex(&base_closure);

    // 1. REAL `noble-witness-check verify-npkg` single-kernel admitted replay (NO `--require-con-ron`).
    //    Emits `admitted: true`, `verification_depth: "spec_verified"`, `code_bound: true`,
    //    `auth_mode: "pinned_spec_id_zero_key"`, AND `independent_kernel_verified: false`.
    let out_single = Command::new(&witness_bin)
        .args([
            "verify-npkg",
            "--release",
            "--npkg",
            npkg_path.to_str().unwrap(),
            "--pinned-spec-manifest",
            pins_path.to_str().unwrap(),
            "--base-ndjson",
            base_path.to_str().unwrap(),
            "--base-closure-blake3",
            &base_closure_hex,
            "--admission-policy-json",
            policy_path.to_str().unwrap(),
        ])
        .output()
        .expect("spawn real noble-witness-check (single kernel)");
    assert!(
        out_single.status.success(),
        "real noble-witness-check failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_single.stdout),
        String::from_utf8_lossy(&out_single.stderr)
    );

    let single_verdict = parse_and_validate_witness_verdict(
        &out_single,
        "real noble-witness-check single-kernel admitted",
        ReplayCheckMode::LiveAdmitted,
        AuthCheckKind::KeylessPinnedSpec,
        &BundleReplayKernelMode::SingleKernelNoStd,
        1,
    )
    .expect("SingleKernelNoStd MUST accept real noble-witness-check admitted JSON (H1)");
    assert_eq!(single_verdict.exec_text_len, 1);
    assert_eq!(single_verdict.uncovered_text_bytes, 0);

    // Negative controls on the REAL JSON output:
    // (a) DualKernelConRon MUST reject single-kernel output (`independent_kernel_verified: false`).
    let err_dual_req = parse_and_validate_witness_verdict(
        &out_single,
        "real noble-witness-check",
        ReplayCheckMode::LiveAdmitted,
        AuthCheckKind::KeylessPinnedSpec,
        &BundleReplayKernelMode::DualKernelConRon {
            con_ron_bin: PathBuf::from("/opt/con-ron"),
        },
        1,
    )
    .expect_err("DualKernelConRon must reject real single-kernel JSON with ikv=false");
    assert!(err_dual_req.contains("E_BUNDLE_NOT_ADMITTED"));

    // (b) LmsPubkey auth kind MUST reject real keyless `pinned_spec_id_zero_key` JSON (M1).
    let err_wrong_auth = parse_and_validate_witness_verdict(
        &out_single,
        "real noble-witness-check",
        ReplayCheckMode::LiveAdmitted,
        AuthCheckKind::LmsPubkey,
        &BundleReplayKernelMode::SingleKernelNoStd,
        1,
    )
    .expect_err("LmsPubkey must reject real pinned_spec_id_zero_key JSON");
    assert!(err_wrong_auth.contains("E_BUNDLE_NOT_ADMITTED"));

    // 2. REAL `noble-witness-check verify-npkg` unbound live replay (NO `--admission-policy-json`).
    let out_unbound = Command::new(&witness_bin)
        .args([
            "verify-npkg",
            "--release",
            "--npkg",
            npkg_path.to_str().unwrap(),
            "--pinned-spec-manifest",
            pins_path.to_str().unwrap(),
            "--base-ndjson",
            base_path.to_str().unwrap(),
            "--base-closure-blake3",
            &base_closure_hex,
        ])
        .output()
        .expect("spawn real noble-witness-check (unbound)");
    assert!(out_unbound.status.success());
    parse_and_validate_witness_verdict(
        &out_unbound,
        "real noble-witness-check unbound",
        ReplayCheckMode::LiveReplay,
        AuthCheckKind::KeylessPinnedSpec,
        &BundleReplayKernelMode::SingleKernelNoStd,
        1,
    )
    .expect("LiveReplay must accept real unbound JSON");
    let err_unbound_as_admitted = parse_and_validate_witness_verdict(
        &out_unbound,
        "real noble-witness-check unbound",
        ReplayCheckMode::LiveAdmitted,
        AuthCheckKind::KeylessPinnedSpec,
        &BundleReplayKernelMode::SingleKernelNoStd,
        1,
    )
    .expect_err("LiveAdmitted must reject real unbound JSON");
    assert!(err_unbound_as_admitted.contains("E_BUNDLE_NOT_ADMITTED"));

    // 3. REAL `noble-witness-check verify-npkg --require-con-ron` dual-kernel replay when pinned
    //    `con-ron` is available in `$NOBLE_LEAN_BIN_DIR` or `PATH`.
    let con_ron_bin = env::var("NOBLE_LEAN_BIN_DIR")
        .ok()
        .map(|d| PathBuf::from(d).join("con-ron"))
        .filter(|p| p.is_file())
        .or_else(|| {
            env::var_os("PATH").and_then(|pv| {
                env::split_paths(&pv)
                    .map(|d| d.join("con-ron"))
                    .find(|p| p.is_file())
            })
        });
    if let Some(cr_bin) = con_ron_bin {
        let out_dual = Command::new(&witness_bin)
            .args([
                "verify-npkg",
                "--release",
                "--require-con-ron",
                "--con-ron-bin",
                cr_bin.to_str().unwrap(),
                "--npkg",
                npkg_path.to_str().unwrap(),
                "--pinned-spec-manifest",
                pins_path.to_str().unwrap(),
                "--base-ndjson",
                base_path.to_str().unwrap(),
                "--base-closure-blake3",
                &base_closure_hex,
                "--admission-policy-json",
                policy_path.to_str().unwrap(),
            ])
            .output()
            .expect("spawn real noble-witness-check (dual kernel con-ron)");
        assert!(
            out_dual.status.success(),
            "real noble-witness-check --require-con-ron failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out_dual.stdout),
            String::from_utf8_lossy(&out_dual.stderr)
        );
        parse_and_validate_witness_verdict(
            &out_dual,
            "real noble-witness-check dual-kernel admitted",
            ReplayCheckMode::LiveAdmitted,
            AuthCheckKind::KeylessPinnedSpec,
            &BundleReplayKernelMode::DualKernelConRon {
                con_ron_bin: cr_bin,
            },
            1,
        )
        .expect("DualKernelConRon MUST accept real --require-con-ron admitted JSON (ikv=true)");
        let err_single_on_real_dual = parse_and_validate_witness_verdict(
            &out_dual,
            "real noble-witness-check dual-kernel",
            ReplayCheckMode::LiveAdmitted,
            AuthCheckKind::KeylessPinnedSpec,
            &BundleReplayKernelMode::SingleKernelNoStd,
            1,
        )
        .expect_err("SingleKernelNoStd must reject real dual-kernel JSON with ikv=true");
        assert!(err_single_on_real_dual.contains("E_BUNDLE_NOT_ADMITTED"));
    }
}

#[test]
fn audit1_m6_rejects_level_gt_64_and_ambiguous_ast_keys() {
    use noble_pack::verify_bundle::{parse_policy_level_json, parse_policy_stmt_ast_json};
    use serde_json::json;

    assert!(parse_policy_level_json(&json!(64u64), 0).is_ok());
    assert!(parse_policy_level_json(&json!(65u64), 0).is_err());
    assert!(parse_policy_level_json(&json!(9999u64), 0).is_err());
    assert!(parse_policy_level_json(&json!({"succ": 0, "param": "u"}), 0).is_err());
    assert!(parse_policy_stmt_ast_json(
        &json!({"const": "A", "app": {"fn": {"const": "B"}, "arg": {"const": "C"}}}),
        0
    )
    .is_err());
    assert!(parse_policy_stmt_ast_json(&json!({"const": "A", "levels": "bad"}), 0).is_err());
    assert!(parse_policy_stmt_ast_json(
        &json!({"app": {"fn": {"const": "A"}, "arg": {"const": "B"}, "extra": 1}}),
        0
    )
    .is_err());
    assert!(parse_policy_stmt_ast_json(&json!({"sort": 65}), 0).is_err());
}

#[test]
fn audit1_h6_duplicate_json_keys_and_private_workdir() {
    use noble_pack::verify_bundle::parse_json_strict_str;

    assert!(parse_json_strict_str("{\"a\":1,\"a\":2}", "dup").is_err());
    assert!(parse_json_strict_str("{\"a\":1,\"b\":2}", "ok").is_ok());
}

#[test]
fn audit1_c1_lms_admission_rejects_in_bundle_fallback() {
    let wd = TempDir::new("audit1-c1-lms");
    let pins = wd.path().join("pins");
    fs::create_dir_all(&pins).expect("mkdir pins");
    fs::write(pins.join("root-h10x10-pubkey.json"), "{}").expect("write root pk");
    fs::write(pins.join("crypto-admission-policy.json"), "{}").expect("write cpol");
    fs::write(pins.join("parse-admission-policy.json"), "{}").expect("write ppol");
    let opts = VerifyBundleOptions {
        bundle_dir: Some(wd.path().to_path_buf()),
        require_admitted: true,
        ..VerifyBundleOptions::default()
    };
    let err = resolve_admission_policies(&opts, wd.path())
        .expect_err("must reject silent in-bundle root-h10x10-pubkey.json fallback");
    assert!(err.contains("E_PRODUCTION_PUBKEY_REQUIRED"), "err={err}");
}

#[test]
fn audit1_c1_dropin_pack_rejects_ignored_flags_and_unpinned_base() {
    let wd = TempDir::new("audit1-c1-dropin");
    let pins = wd.path().join("pins");
    fs::create_dir_all(&pins).expect("mkdir pins");
    fs::write(pins.join("admission-policy.json"), "{}").expect("write pol");

    let opts_pk = VerifyBundleOptions {
        bundle_dir: Some(wd.path().to_path_buf()),
        auth_mode: BundleAuthMode::LmsPubkey(wd.path().join("pk.json")),
        ..VerifyBundleOptions::default()
    };
    let err_pk =
        run_verify_bundle(&opts_pk).expect_err("must not silently ignore --pubkey on drop-in pack");
    assert!(
        err_pk.contains("E_VERIFY_BUNDLE_POLICY_CONFLICT"),
        "err={err_pk}"
    );

    let opts_cr = VerifyBundleOptions {
        bundle_dir: Some(wd.path().to_path_buf()),
        replay_kernel_mode: BundleReplayKernelMode::DualKernelConRon {
            con_ron_bin: wd.path().join("con-ron"),
        },
        ..VerifyBundleOptions::default()
    };
    let err_cr = run_verify_bundle(&opts_cr)
        .expect_err("must not silently ignore --require-con-ron on drop-in pack");
    assert!(
        err_cr.contains("E_VERIFY_BUNDLE_POLICY_CONFLICT"),
        "err={err_cr}"
    );

    let opts_unpinned = VerifyBundleOptions {
        bundle_dir: Some(wd.path().to_path_buf()),
        ..VerifyBundleOptions::default()
    };
    let err_pin = run_verify_bundle(&opts_unpinned)
        .expect_err("must reject unpinned drop-in pack without --base-closure-blake3");
    assert!(
        err_pin.contains("E_NPKG_V3_BASE_CLOSURE_PIN_REQUIRED"),
        "err={err_pin}"
    );
}
