#![forbid(unsafe_code)]
//! Bit-for-bit parity & drift guard between `noble-lower`'s AArch64 backend
//! (`lower_nssa_to_aarch64`) and the exact 32-bit ARM64 instruction words proved in
//! `verification/gpu-lower/proofs/NobleAarch64FleetByteProof.lean`.

use std::fs;
use std::path::PathBuf;

use noble_lower::aarch64_lower::lower_nssa_to_aarch64;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn extract_lean_u32_list(lean_src: &str, def_name: &str) -> Vec<u32> {
    let header = format!("def {def_name} : List UInt32 := [");
    let start = lean_src
        .find(&header)
        .unwrap_or_else(|| panic!("missing `{header}` in NobleAarch64FleetByteProof.lean"));
    let body = &lean_src[start + header.len()..];
    let end = body
        .find(']')
        .unwrap_or_else(|| panic!("unterminated `{def_name}` list in Lean file"));
    let slice = &body[..end];
    slice
        .split(',')
        .map(str::trim)
        .filter(|tok| !tok.is_empty())
        .map(|tok| {
            let hex = tok
                .strip_prefix("0x")
                .unwrap_or_else(|| panic!("expected 0x-prefixed u32 in `{def_name}`, got `{tok}`"));
            u32::from_str_radix(hex, 16)
                .unwrap_or_else(|e| panic!("invalid hex word `{tok}` in `{def_name}`: {e}"))
        })
        .collect()
}

#[test]
fn aarch64_fleet_lean_proof_words_match_lowerer_bit_for_bit() {
    let root = repo_root();
    let lean_path = root.join("verification/gpu-lower/proofs/NobleAarch64FleetByteProof.lean");
    let lean_src = fs::read_to_string(&lean_path)
        .unwrap_or_else(|e| panic!("failed reading {}: {e}", lean_path.display()));

    let cases: &[(&str, &str, &str)] = &[
        (
            "rfc8439_ct_verify_exec",
            "kernels/crypto/rfc8439_ct_verify.nssa",
            "rfc8439CtVerifyWords",
        ),
        (
            "lms_ct_root_eq_exec",
            "kernels/crypto/lms_ct_root_eq.nssa",
            "lmsCtRootEqWords",
        ),
        (
            "mlkem1024_ct_select_exec",
            "kernels/crypto/mlkem1024_ct_select.nssa",
            "mlkemCtSelectWords",
        ),
        (
            "rising_tide_promotion_gate",
            "kernels/fleet/rising_tide_promotion_gate.nssa",
            "risingTideGateWords",
        ),
    ];

    for &(expected_sym, nssa_rel, lean_def) in cases {
        let nssa_src = fs::read_to_string(root.join(nssa_rel))
            .unwrap_or_else(|e| panic!("failed reading {nssa_rel}: {e}"));
        let prog = parse_store_world_ssa(&nssa_src, &CalleeRegistry::with_builtin_proved_kernels())
            .unwrap_or_else(|e| panic!("failed parsing {nssa_rel}: {e}"));
        assert_eq!(prog.fn_name(), expected_sym);

        let lowered = lower_nssa_to_aarch64(&prog)
            .unwrap_or_else(|e| panic!("failed lowering {nssa_rel} to AArch64: {e}"));
        let proved_words = extract_lean_u32_list(&lean_src, lean_def);

        assert_eq!(
            lowered.words, proved_words,
            "AArch64 words for `{expected_sym}` drifted from `{lean_def}` in NobleAarch64FleetByteProof.lean"
        );
        assert_eq!(lowered.bytes.len(), proved_words.len() * 4);
        assert!(
            lowered.lap_roundtrip_verified,
            "`{expected_sym}` must pass LAP roundtrip verification"
        );
        assert!(
            lowered.aapcs64_callee_saved_audit_passed,
            "`{expected_sym}` must pass AAPCS64 callee-saved audit"
        );
    }
}
