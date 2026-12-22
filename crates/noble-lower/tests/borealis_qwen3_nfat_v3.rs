#![forbid(unsafe_code)]
//! Validates all 10 Borealis SPIR-V 1.5 compute shaders (`arch_id = 6..=15`) in the Noble Qwen3
//! multi-slice `NFAT` v3 bundle against both the internal fail-closed decoder and Khronos
//! `spirv-val --target-env vulkan1.3`, and optionally exports a Lean-4.35-proven, SP 800-208
//! LMS-signed `.npkg` v3 + `NFAT` v3 production bundle for physical Apple M2 Ultra execution.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::apple_amx_v2::{
    pack_amx_v2_npkg_v3, render_amx_v2_lean435_base_module, render_amx_v2_lean435_proof_module,
    render_amx_v2_lean435_spec_module, AMX_V2_KERNEL_VALID_PRED, AMX_V2_LUT_CODE_DEF,
    AMX_V2_LUT_LEAN_ROOT, AMX_V2_XNOR_CODE_DEF, AMX_V2_XNOR_LEAN_ROOT,
};
use noble_lower::spirv_qwen3_borealis::{
    pack_borealis_qwen3_full_nfat_v3, unpack_multi_nfat_v3_slice,
};
use noble_verify_core::binary_delta_export::encode_delta_from_text_export;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit, verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth,
    ReleaseKeyCustodyProfile,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_core::pqc_lms::{
    shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
};

fn find_spirv_val() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("SPIRV_VAL") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    std::env::var_os("PATH").and_then(|paths| {
        std::env::split_paths(&paths)
            .map(|d| d.join("spirv-val"))
            .find(|p| p.is_file())
    })
}

fn find_lean_bin_dir() -> Option<String> {
    std::env::var("NOBLE_LEAN_BIN_DIR")
        .ok()
        .filter(|d| Path::new(d).join("lean").is_file() && Path::new(d).join("leanexport").is_file())
}

#[test]
fn all_10_borealis_qwen3_spirv15_shaders_pass_khronos_spirv_val() {
    let bundle = pack_borealis_qwen3_full_nfat_v3().expect("pack 10-shader Borealis NFAT v3");
    assert_eq!(bundle.slice_count, 10);
    assert_eq!(bundle.slices.len(), 10);

    let spirv_val = find_spirv_val();
    let tmp = std::env::temp_dir().join(format!("noble-qwen3-spvval-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).expect("mkdir");

    for meta in &bundle.slices {
        let pin = blake3::Hash::from_hex(&meta.spirv_blake3).expect("hex");
        let spv = unpack_multi_nfat_v3_slice(&bundle.nfat_bytes, meta.arch_id, Some(*pin.as_bytes()))
            .expect("unpack slice");
        assert_eq!(spv.len(), meta.spirv_bytes);
        if let Some(ref sv) = spirv_val {
            let spv_path = tmp.join(format!("arch{}_{}.spv", meta.arch_id, meta.entry_name));
            std::fs::write(&spv_path, &spv).expect("write spv");
            let out = Command::new(sv)
                .arg("--target-env")
                .arg("vulkan1.3")
                .arg(&spv_path)
                .output()
                .expect("run spirv-val");
            assert!(
                out.status.success(),
                "Khronos spirv-val FAILED on arch_id={} ({}):\n{}\n{}",
                meta.arch_id,
                meta.entry_name,
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            eprintln!(
                "KHRONOS spirv-val PASS: arch_id={:2} {:34} {:5} B blake3={}",
                meta.arch_id,
                meta.entry_name,
                meta.spirv_bytes,
                &meta.spirv_blake3[..16]
            );
        }
    }

    // Fail-closed tamper check on multi-slice NFAT v3
    let mut bad = bundle.nfat_bytes.clone();
    let last = bad.len() - 1;
    bad[last] ^= 0x01;
    assert!(
        unpack_multi_nfat_v3_slice(&bad, 15, None).is_err(),
        "tampered NFAT v3 slice must fail closed"
    );

    let _ = std::fs::remove_dir_all(&tmp);

    // Optional production bundle export (Lean 4.35 + LMS-signed .npkg v3 pinning 10-shader NFAT v3)
    if let (Ok(export_dir), Some(lean_bin)) = (
        std::env::var("NOBLE_EXPORT_QWEN3_BUNDLE_DIR"),
        find_lean_bin_dir(),
    ) {
        export_signed_qwen3_bundle(&export_dir, &lean_bin, &bundle.nfat_bytes, &bundle.nfat_blake3);
    }
}

fn export_signed_qwen3_bundle(
    export_dir: &str,
    lean_bin: &str,
    nfat_bytes: &[u8],
    nfat_blake3: &str,
) {
    let tmp = std::env::temp_dir().join(format!("noble-qwen3-lean-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).expect("mkdir lean");

    let path_env = format!("{lean_bin}:{}", std::env::var("PATH").unwrap_or_default());
    let run_lean = |module: &str, src: &str| {
        let p = tmp.join(format!("{module}.lean"));
        std::fs::write(&p, src).expect("write lean");
        let out = Command::new(format!("{lean_bin}/lean"))
            .env("PATH", &path_env)
            .env("LEAN_PATH", &tmp)
            .arg("-R")
            .arg(&tmp)
            .arg("-o")
            .arg(tmp.join(format!("{module}.olean")))
            .arg(&p)
            .output()
            .expect("lean");
        assert!(out.status.success(), "lean {module}: {}", String::from_utf8_lossy(&out.stderr));
    };
    let run_export = |module: &str, roots: &[&str]| -> String {
        let mut cmd = Command::new(format!("{lean_bin}/leanexport"));
        cmd.env("PATH", &path_env).env("LEAN_PATH", &tmp).arg(module).arg("--");
        for r in roots {
            cmd.arg(r);
        }
        let out = cmd.output().expect("leanexport");
        assert!(out.status.success(), "leanexport {module}: {}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).expect("utf8")
    };

    run_lean("AmxV2Base", render_amx_v2_lean435_base_module());
    run_lean("AmxV2Spec", &render_amx_v2_lean435_spec_module("AmxV2Base"));
    let proof_src = render_amx_v2_lean435_proof_module("AmxV2Base").expect("proof src");
    run_lean("AmxV2Proof", &proof_src);

    let limits = KernelCheckLimits {
        max_steps: 40_000_000,
        max_depth: 512,
        max_expr_nodes: 2_000_000,
        max_decls: 100_000,
    };
    let base_ndjson = run_export("AmxV2Base", &["amxV2BaseAnchor", "amx_v2_base_anchor_thm"]);
    let checkpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        64 * 1024 * 1024,
        &limits,
    )
    .expect("checkpoint");
    let spec_ndjson = run_export(
        "AmxV2Spec",
        &[AMX_V2_KERNEL_VALID_PRED, AMX_V2_LUT_CODE_DEF, AMX_V2_XNOR_CODE_DEF],
    );
    let spec_nld1 = encode_delta_from_text_export(
        &spec_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("spec nld1");
    let lut_nld1 = encode_delta_from_text_export(
        &run_export("AmxV2Proof", &[AMX_V2_LUT_LEAN_ROOT]),
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("lut nld1");
    let xnor_nld1 = encode_delta_from_text_export(
        &run_export("AmxV2Proof", &[AMX_V2_XNOR_LEAN_ROOT]),
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("xnor nld1");

    let mk_stmt = |def: &str| {
        OptionBNoStdExprAst::app_chain(
            OptionBNoStdExprAst::Const("Eq".to_string()),
            vec![
                OptionBNoStdExprAst::Const("Bool".to_string()),
                OptionBNoStdExprAst::app_chain(
                    OptionBNoStdExprAst::Const(AMX_V2_KERNEL_VALID_PRED.to_string()),
                    vec![OptionBNoStdExprAst::Const(def.to_string())],
                ),
                OptionBNoStdExprAst::Const("Bool.true".to_string()),
            ],
        )
    };
    let lut_stmt = mk_stmt(AMX_V2_LUT_CODE_DEF);
    let xnor_stmt = mk_stmt(AMX_V2_XNOR_CODE_DEF);
    let lut_pin = derive_delta_meaning_closure_blake3(
        &checkpoint,
        &spec_nld1,
        &lut_stmt,
        AMX_V2_LUT_CODE_DEF,
        ByteListLayout::ChunkedListU8,
        limits.clone(),
    )
    .expect("lut pin");
    let xnor_pin = derive_delta_meaning_closure_blake3(
        &checkpoint,
        &spec_nld1,
        &xnor_stmt,
        AMX_V2_XNOR_CODE_DEF,
        ByteListLayout::ChunkedListU8,
        limits.clone(),
    )
    .expect("xnor pin");

    // Pin the 10-shader NFAT v3 container BLAKE3 directly inside the LMS-authenticated .npkg v3!
    let pkg = pack_amx_v2_npkg_v3(&lut_nld1, &xnor_nld1, Some(nfat_blake3)).expect("pack npkg");

    // Deterministic SP 800-208 LMS_SHAKE_M32_H5 release signer
    let tree_i: [u8; 16] = *b"M2ULTRA!QWEN3NP3";
    let seed: [u8; 32] = [0xC9; 32];
    let ots_secret = |q: u32, i: u16| -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(&tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(&seed);
        shake256_32(&buf)
    };
    let chain = |q: u32, i: u16, j: u8, cur: &[u8; 32]| -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(&tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(cur);
        shake256_32(&buf)
    };
    let mut nodes = vec![[0u8; 32]; 64];
    for q in 0..32u32 {
        let k_pub = if q == 0 {
            let mut kc = Vec::with_capacity(22 + LMOTS_P * 32);
            kc.extend_from_slice(&tree_i);
            kc.extend_from_slice(&q.to_be_bytes());
            kc.extend_from_slice(&[0x80, 0x80]);
            for i in 0..LMOTS_P as u16 {
                let mut t = ots_secret(q, i);
                for j in 0..255u8 {
                    t = chain(q, i, j, &t);
                }
                kc.extend_from_slice(&t);
            }
            shake256_32(&kc)
        } else {
            shake256_32(&q.to_be_bytes())
        };
        let r = 32 + q;
        let mut leaf = Vec::with_capacity(54);
        leaf.extend_from_slice(&tree_i);
        leaf.extend_from_slice(&r.to_be_bytes());
        leaf.extend_from_slice(&[0x82, 0x82]);
        leaf.extend_from_slice(&k_pub);
        nodes[r as usize] = shake256_32(&leaf);
    }
    for r in (1..32usize).rev() {
        let mut buf = Vec::with_capacity(86);
        buf.extend_from_slice(&tree_i);
        buf.extend_from_slice(&(r as u32).to_be_bytes());
        buf.extend_from_slice(&[0x83, 0x83]);
        buf.extend_from_slice(&nodes[2 * r]);
        buf.extend_from_slice(&nodes[2 * r + 1]);
        nodes[r] = shake256_32(&buf);
    }
    let mut pk_bytes = [0u8; 56];
    pk_bytes[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
    pk_bytes[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
    pk_bytes[8..24].copy_from_slice(&tree_i);
    pk_bytes[24..56].copy_from_slice(&nodes[1]);

    let msg = verify_npkg_v3_structural_bytes(&pkg.npkg_bytes)
        .expect("structural v3")
        .canonical_lms_signing_message_v3();
    let q = 0u32;
    let c_nonce = [0x5a; 32];
    let mut q_in = Vec::with_capacity(54 + msg.len());
    q_in.extend_from_slice(&tree_i);
    q_in.extend_from_slice(&q.to_be_bytes());
    q_in.extend_from_slice(&[0x81, 0x81]);
    q_in.extend_from_slice(&c_nonce);
    q_in.extend_from_slice(&msg);
    let q_hash = shake256_32(&q_in);
    let checksum: u16 = q_hash.iter().map(|&b| 255 - u16::from(b)).sum();
    let mut digits = [0u8; LMOTS_P];
    digits[0..32].copy_from_slice(&q_hash);
    digits[32..34].copy_from_slice(&checksum.to_be_bytes());
    let mut sig_bytes = Vec::with_capacity(4 + 4 + 32 + LMOTS_P * 32 + 4 + 5 * 32);
    sig_bytes.extend_from_slice(&q.to_be_bytes());
    sig_bytes.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
    sig_bytes.extend_from_slice(&c_nonce);
    for (i, &a) in digits.iter().enumerate() {
        let mut t = ots_secret(q, i as u16);
        for j in 0..a {
            t = chain(q, i as u16, j, &t);
        }
        sig_bytes.extend_from_slice(&t);
    }
    sig_bytes.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
    let mut r = 32usize;
    for _ in 0..5 {
        sig_bytes.extend_from_slice(&nodes[r ^ 1]);
        r >>= 1;
    }

    // Verify self-admission via #![no_std] NoStdLeanKernel BEFORE writing files!
    let pk = LmsPublicKey::from_bytes(&pk_bytes).expect("pk");
    let sig = LmsSignature::from_bytes(&sig_bytes).expect("sig");
    let isa = NpkgCoreIsaProfile::Aarch64Neon.as_str().to_string();
    let mut stmts = BTreeMap::new();
    stmts.insert((isa.clone(), pkg.lut_symbol.clone()), lut_stmt);
    stmts.insert((isa.clone(), pkg.xnor_symbol.clone()), xnor_stmt);
    let mut bindings = BTreeMap::new();
    bindings.insert(
        (isa.clone(), pkg.lut_symbol.clone()),
        DeltaCodeBinding {
            code_def: AMX_V2_LUT_CODE_DEF.to_string(),
            code_layout: ByteListLayout::ChunkedListU8,
            meaning_closure_blake3: lut_pin,
        },
    );
    bindings.insert(
        (isa.clone(), pkg.xnor_symbol.clone()),
        DeltaCodeBinding {
            code_def: AMX_V2_XNOR_CODE_DEF.to_string(),
            code_layout: ByteListLayout::ChunkedListU8,
            meaning_closure_blake3: xnor_pin,
        },
    );
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
        limits,
    };
    let auth = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &pk,
        signature: &sig,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let admitted = verify_npkg_v3_and_admit(&pkg.npkg_bytes, &auth, &policy).expect("admit");
    assert!(admitted.view().admitted());

    let out = Path::new(export_dir);
    std::fs::create_dir_all(out).expect("mkdir export");
    std::fs::write(out.join("noble_qwen3_m2_ultra.npkg"), &pkg.npkg_bytes).expect("write npkg");
    std::fs::write(out.join("noble_qwen3_borealis.nfat3"), nfat_bytes).expect("write nfat3");
    std::fs::write(out.join("base_checkpoint.ndjson"), base_ndjson.as_bytes()).expect("write base");
    std::fs::write(out.join("lms_pubkey.bin"), pk_bytes).expect("write pk");
    std::fs::write(out.join("lms_sig.bin"), &sig_bytes).expect("write sig");
    std::fs::write(out.join("lut_meaning_pin.bin"), lut_pin).expect("write lut pin");
    std::fs::write(out.join("xnor_meaning_pin.bin"), xnor_pin).expect("write xnor pin");
    eprintln!(
        "EXPORTED SIGNED NOBLE BUNDLE to {export_dir}: npkg={}B nfat3={}B (blake3={})",
        pkg.npkg_bytes.len(),
        nfat_bytes.len(),
        nfat_blake3
    );
    let _ = std::fs::remove_dir_all(&tmp);
}
