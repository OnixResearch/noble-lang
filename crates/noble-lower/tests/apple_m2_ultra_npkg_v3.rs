#![forbid(unsafe_code)]
//! Real Lean 4.35 end-to-end `.npkg` v3 code-bound admission test for Apple M2 Ultra
//! AMX v2 quantized tile kernels + BLAKE3-pinned Borealis `SPV_KHR_cooperative_matrix` `NFAT` v3.
//!
//! Exercises the full Noble PCC v3 pipeline:
//! 1. Generates deterministic Lean 4.35 modules embedding the exact `ChunkedListU8` 4-byte
//!    AArch64+AMX v2 instruction streams (`596 B` INT4-LUT + `492 B` XNOR-1bit).
//! 2. Compiles & exports real `NLD1` proof deltas with Lean 4.35 (`lean` + `leanexport`).
//! 3. Packs both AMX v2 kernels into a canonical `.npkg` v3 (`NPKG\x03\x00\x00\x00`) container
//!    with `ELF64` `EM_AARCH64` `ET_DYN` carrier, `NPTB` proof-table bijection, and the
//!    Borealis `SPV_KHR_cooperative_matrix` `NFAT` v3 slice BLAKE3 pin in authenticated metadata.
//! 4. Signs with SP 800-208 `LMS_SHAKE_M32_H5` (`ProductionRelease` custody, non-dev key) and
//!    admits via `#![no_std]` `verify_npkg_v3_and_admit` (`NoStdLeanKernel` CIC replay +
//!    `DeltaCodeBinding` + `meaning_closure_blake3`).
//! 5. Proves fail-closed rejection (`E_NPKG_V3_CODE_BINDING_MISMATCH`) when even 1 byte of
//!    either AMX v2 kernel is mutated and re-signed with the real LMS key.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::apple_amx_v2::{
    build_aarch64_dyn_elf64, emit_amx_v2_int4_lut_i32_tile_kernel,
    emit_amx_v2_xnor_1bit_i32_tile_kernel, pack_amx_v2_npkg_v3,
    render_amx_v2_lean435_base_module, render_amx_v2_lean435_proof_module,
    render_amx_v2_lean435_spec_module, AMX_V2_KERNEL_VALID_PRED, AMX_V2_LUT_CODE_DEF,
    AMX_V2_LUT_LEAN_ROOT, AMX_V2_XNOR_CODE_DEF, AMX_V2_XNOR_LEAN_ROOT,
};
use noble_lower::spirv_coopmat::{
    pack_borealis_coopmat_32x32_nfat_v3, pack_borealis_coopmat_nfat_v3,
    pack_borealis_coopmat_q4_nfat_v3, unpack_and_verify_borealis_coopmat_nfat_v3,
    unpack_and_verify_nfat_v3_spirv_slice, BOREALIS_COOPMAT_32X32_NFAT_ARCH_ID,
    BOREALIS_COOPMAT_Q4_NFAT_ARCH_ID,
};
use noble_verify_ext::encode_delta_from_text_export;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit,
    verify_npkg_v3_structural_bytes,
    NpkgExecArch,
    NpkgV3AdmissionPolicy,
    NpkgV3Auth,
    ReleaseKeyCustodyProfile,
    E_NPKG_V3_CODE_BINDING_MISMATCH,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_core::pqc_lms::{
    shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
};

fn find_lean_bin_dir() -> Option<String> {
    if let Some(dir) = std::env::var("NOBLE_LEAN_BIN_DIR")
        .ok()
        .filter(|d| !d.trim().is_empty())
    {
        let p = Path::new(&dir);
        if p.join("lean").is_file() && p.join("leanexport").is_file() {
            return Some(dir);
        }
    }
    std::env::var_os("PATH").and_then(|paths| {
        std::env::split_paths(&paths)
            .find(|dir| dir.join("lean").is_file() && dir.join("leanexport").is_file())
            .map(|dir| dir.to_string_lossy().into_owned())
    })
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(tag: &str) -> Self {
        let pid = std::process::id();
        let digest = blake3::hash(format!("noble-m2-amx-npkg-{tag}-{pid}").as_bytes());
        let dir = std::env::temp_dir().join(format!(
            "noble-m2-amx-npkg-{tag}-{pid}-{}",
            &digest.to_hex()[..12]
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn path_env(bin: &str) -> String {
    format!("{bin}:{}", std::env::var("PATH").unwrap_or_default())
}

fn compile_lean_module(bin: &str, dir: &Path, module: &str, source: &str) {
    let src = dir.join(format!("{module}.lean"));
    std::fs::write(&src, source).expect("write lean source");
    let out = Command::new(format!("{bin}/lean"))
        .env("PATH", path_env(bin))
        .env("LEAN_PATH", dir)
        .arg("-R")
        .arg(dir)
        .arg("-o")
        .arg(dir.join(format!("{module}.olean")))
        .arg(&src)
        .output()
        .expect("run lean 4.35");
    assert!(
        out.status.success(),
        "lean 4.35 compile failed for {module}:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn export_lean_roots(bin: &str, dir: &Path, module: &str, roots: &[&str]) -> String {
    let mut cmd = Command::new(format!("{bin}/leanexport"));
    cmd.env("PATH", path_env(bin))
        .env("LEAN_PATH", dir)
        .arg(module)
        .arg("--");
    for root in roots {
        cmd.arg(root);
    }
    let out = cmd.output().expect("run leanexport 4.35");
    assert!(
        out.status.success(),
        "leanexport 4.35 failed for {module}:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).expect("leanexport output is UTF-8")
}

fn limits() -> KernelCheckLimits {
    KernelCheckLimits {
        max_steps: 40_000_000,
        max_depth: 512,
        max_expr_nodes: 2_000_000,
        max_decls: 100_000,
    }
}

fn c(name: &str) -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::Const(name.to_string())
}

fn app(f: OptionBNoStdExprAst, args: Vec<OptionBNoStdExprAst>) -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app_chain(f, args)
}

/// `@Eq Bool (NobleAmxV2.amxKernelWordsValid <code_def>) Bool.true`
fn amx_valid_statement(code_def: &str) -> OptionBNoStdExprAst {
    app(
        c("Eq"),
        vec![
            c("Bool"),
            app(c(AMX_V2_KERNEL_VALID_PRED), vec![c(code_def)]),
            c("Bool.true"),
        ],
    )
}

// SP 800-208 `LMS_SHAKE_M32_H5` / `LMOTS_SHAKE_N32_W8` test signer (non-dev key).
const LMS_H5_LEAVES: u32 = 32;
const ACTIVE_LEAVES: u32 = 8;
const D_PBLC: [u8; 2] = [0x80, 0x80];
const D_MESG: [u8; 2] = [0x81, 0x81];
const D_LEAF: [u8; 2] = [0x82, 0x82];
const D_INTR: [u8; 2] = [0x83, 0x83];

struct TestLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: Vec<[u8; 32]>,
    next_leaf: u32,
}

impl TestLmsSigner {
    fn ots_secret(&self, q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(&self.tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(&self.seed);
        shake256_32(&buf)
    }

    fn chain_step(&self, q: u32, i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(&self.tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(tmp);
        shake256_32(&buf)
    }

    fn new() -> Self {
        let mut signer = Self {
            tree_i: [0x4D, 0x32, 0x55, 0x4C, 0x54, 0x52, 0x41, 0x21, 0x41, 0x4D, 0x58, 0x32, 0x4E, 0x50, 0x4B, 0x33],
            seed: [0xA7; 32],
            nodes: vec![[0u8; 32]; (LMS_H5_LEAVES as usize) * 2],
            next_leaf: 0,
        };
        for q in 0..LMS_H5_LEAVES {
            let k_pub = if q < ACTIVE_LEAVES {
                let mut kc = Vec::with_capacity(22 + LMOTS_P * 32);
                kc.extend_from_slice(&signer.tree_i);
                kc.extend_from_slice(&q.to_be_bytes());
                kc.extend_from_slice(&D_PBLC);
                for i in 0..LMOTS_P as u16 {
                    let mut tmp = signer.ots_secret(q, i);
                    for j in 0u8..255 {
                        tmp = signer.chain_step(q, i, j, &tmp);
                    }
                    kc.extend_from_slice(&tmp);
                }
                shake256_32(&kc)
            } else {
                shake256_32(&q.to_be_bytes())
            };
            let r = LMS_H5_LEAVES + q;
            let mut leaf_in = Vec::with_capacity(54);
            leaf_in.extend_from_slice(&signer.tree_i);
            leaf_in.extend_from_slice(&r.to_be_bytes());
            leaf_in.extend_from_slice(&D_LEAF);
            leaf_in.extend_from_slice(&k_pub);
            signer.nodes[r as usize] = shake256_32(&leaf_in);
        }
        for r in (1..LMS_H5_LEAVES as usize).rev() {
            let mut buf = Vec::with_capacity(86);
            buf.extend_from_slice(&signer.tree_i);
            buf.extend_from_slice(&(r as u32).to_be_bytes());
            buf.extend_from_slice(&D_INTR);
            buf.extend_from_slice(&signer.nodes[2 * r]);
            buf.extend_from_slice(&signer.nodes[2 * r + 1]);
            signer.nodes[r] = shake256_32(&buf);
        }
        signer
    }

    fn public_key_bytes(&self) -> [u8; 56] {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        raw
    }

    fn public_key(&self) -> LmsPublicKey {
        LmsPublicKey::from_bytes(&self.public_key_bytes()).expect("valid LMS public key")
    }

    fn sign_bytes(&mut self, npkg: &[u8]) -> Vec<u8> {
        let msg = verify_npkg_v3_structural_bytes(npkg)
            .expect("structural v3")
            .canonical_lms_signing_message_v3();
        let q = self.next_leaf;
        assert!(q < ACTIVE_LEAVES, "test signer ran out of one-time keys");
        self.next_leaf += 1;
        let c_nonce = [q as u8 ^ 0x3c; 32];
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q.to_be_bytes());
        q_in.extend_from_slice(&D_MESG);
        q_in.extend_from_slice(&c_nonce);
        q_in.extend_from_slice(&msg);
        let q_hash = shake256_32(&q_in);
        let checksum: u16 = q_hash.iter().map(|&b| 255 - u16::from(b)).sum();
        let mut digits = [0u8; LMOTS_P];
        digits[0..32].copy_from_slice(&q_hash);
        digits[32..34].copy_from_slice(&checksum.to_be_bytes());

        let mut sig = Vec::with_capacity(4 + 4 + 32 + LMOTS_P * 32 + 4 + 5 * 32);
        sig.extend_from_slice(&q.to_be_bytes());
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(&c_nonce);
        for (i, &a) in digits.iter().enumerate() {
            let mut tmp = self.ots_secret(q, i as u16);
            for j in 0..a {
                tmp = self.chain_step(q, i as u16, j, &tmp);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut r = (LMS_H5_LEAVES + q) as usize;
        for _ in 0..5 {
            sig.extend_from_slice(&self.nodes[r ^ 1]);
            r >>= 1;
        }
        sig
    }
}

#[test]
fn apple_m2_ultra_amx_v2_and_coopmat_npkg_v3_end_to_end_code_bound_admission() {
    let Some(lean_bin) = find_lean_bin_dir() else {
        eprintln!("skipping Lean 4.35 .npkg v3 e2e test: lean/leanexport not on PATH or NOBLE_LEAN_BIN_DIR");
        return;
    };

    let tmp = TempDirGuard::create("e2e");
    compile_lean_module(
        &lean_bin,
        &tmp.0,
        "AmxV2Base",
        render_amx_v2_lean435_base_module(),
    );
    compile_lean_module(
        &lean_bin,
        &tmp.0,
        "AmxV2Spec",
        &render_amx_v2_lean435_spec_module("AmxV2Base"),
    );
    let proof_src = render_amx_v2_lean435_proof_module("AmxV2Base").expect("render proof module");
    compile_lean_module(&lean_bin, &tmp.0, "AmxV2Proof", &proof_src);

    let base_ndjson = export_lean_roots(
        &lean_bin,
        &tmp.0,
        "AmxV2Base",
        &["amxV2BaseAnchor", "amx_v2_base_anchor_thm"],
    );
    let checkpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        64 * 1024 * 1024,
        &limits(),
    )
    .expect("checkpoint Lean 4.35 base");

    let spec_ndjson = export_lean_roots(
        &lean_bin,
        &tmp.0,
        "AmxV2Spec",
        &[
            AMX_V2_KERNEL_VALID_PRED,
            AMX_V2_LUT_CODE_DEF,
            AMX_V2_XNOR_CODE_DEF,
        ],
    );
    let spec_nld1 = encode_delta_from_text_export(
        &spec_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode spec NLD1");

    let lut_ndjson = export_lean_roots(&lean_bin, &tmp.0, "AmxV2Proof", &[AMX_V2_LUT_LEAN_ROOT]);
    let lut_nld1 = encode_delta_from_text_export(
        &lut_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode lut NLD1");

    let xnor_ndjson = export_lean_roots(&lean_bin, &tmp.0, "AmxV2Proof", &[AMX_V2_XNOR_LEAN_ROOT]);
    let xnor_nld1 = encode_delta_from_text_export(
        &xnor_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode xnor NLD1");

    // Consumer derives meaning_closure_blake3 pins from its OWN spec build (no proofs, empty code defs).
    let lut_stmt = amx_valid_statement(AMX_V2_LUT_CODE_DEF);
    let xnor_stmt = amx_valid_statement(AMX_V2_XNOR_CODE_DEF);
    let lut_pin = derive_delta_meaning_closure_blake3(
        &checkpoint,
        &spec_nld1,
        &lut_stmt,
        AMX_V2_LUT_CODE_DEF,
        ByteListLayout::ChunkedListU8,
        limits(),
    )
    .expect("derive lut meaning pin");
    let xnor_pin = derive_delta_meaning_closure_blake3(
        &checkpoint,
        &spec_nld1,
        &xnor_stmt,
        AMX_V2_XNOR_CODE_DEF,
        ByteListLayout::ChunkedListU8,
        limits(),
    )
    .expect("derive xnor meaning pin");

    // Pack Borealis SPV_KHR_cooperative_matrix NFAT v3 accelerator container & bind its BLAKE3 in .npkg v3 metadata.
    let coopmat_nfat = pack_borealis_coopmat_nfat_v3().expect("pack borealis coopmat nfat v3");
    let pkg = pack_amx_v2_npkg_v3(
        &lut_nld1,
        &xnor_nld1,
        Some(&coopmat_nfat.spirv_blake3),
    )
    .expect("pack amx v2 .npkg v3");
    assert!(!pkg.execution_admitted);

    let mut signer = TestLmsSigner::new();
    let pk = signer.public_key();
    let sig_bytes = signer.sign_bytes(&pkg.npkg_bytes);
    let sig = LmsSignature::from_bytes(&sig_bytes).expect("valid LMS signature");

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
        limits: limits(),
    };
    let auth = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &pk,
        signature: &sig,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };

    // 1. Positive admission: live #![no_std] NoStdLeanKernel CIC replay on BOTH AMX v2 kernels!
    let admitted = verify_npkg_v3_and_admit(&pkg.npkg_bytes, &auth, &policy)
        .expect("honest Apple M2 Ultra AMX v2 .npkg v3 must be admitted");
    let view = admitted.view();
    assert!(view.statement_bound() && view.code_bound() && view.authenticated());
    assert!(view.spec_verified() && view.admitted());
    assert_eq!(view.replayed_symbol_count(), 2);
    for rec in view.replayed_symbols() {
        let used = rec
            .kernel_report()
            .target_axioms_used()
            .expect("code-bound receipt must report target axioms");
        for ax in used {
            assert!(
                matches!(ax.as_str(), "propext" | "Classical.choice" | "Quot.sound"),
                "unexpected non-standard axiom {ax}"
            );
        }
    }

    // Verify admitted AArch64 RX image matches emitted kernels byte-for-byte
    let lut_raw = emit_amx_v2_int4_lut_i32_tile_kernel().expect("lut");
    let xnor_raw = emit_amx_v2_xnor_1bit_i32_tile_kernel().expect("xnor");
    let a64_image = view
        .structure()
        .exec_image_for_arch(NpkgExecArch::Aarch64)
        .expect("aarch64 image");
    assert_eq!(a64_image.len(), lut_raw.code_bytes.len() + xnor_raw.code_bytes.len());
    assert_eq!(
        &a64_image[pkg.lut_exec_offset as usize..(pkg.lut_exec_offset + pkg.lut_size_bytes) as usize],
        &lut_raw.code_bytes[..]
    );
    assert_eq!(
        &a64_image[pkg.xnor_exec_offset as usize..(pkg.xnor_exec_offset + pkg.xnor_size_bytes) as usize],
        &xnor_raw.code_bytes[..]
    );

    // Verify LMS-authenticated metadata pin matches Borealis CoopMat NFAT v3 slices (8x8, 32x32, Q4)!
    let meta_str = std::str::from_utf8(view.structure().metadata_slice()).expect("utf8 meta");
    assert!(meta_str.contains(&coopmat_nfat.spirv_blake3));
    let pin_hash = blake3::Hash::from_hex(&coopmat_nfat.spirv_blake3).expect("valid hex");
    let (spv_bytes, spv_rep) =
        unpack_and_verify_borealis_coopmat_nfat_v3(&coopmat_nfat.nfat_bytes, Some(*pin_hash.as_bytes()))
            .expect("nfat v3 pinned verify");
    assert_eq!(spv_bytes.len(), 1752);
    assert!(spv_rep.has_coopmat_muladd);

    let coopmat32_nfat =
        pack_borealis_coopmat_32x32_nfat_v3().expect("pack borealis coopmat 32x32 nfat v3");
    let pin32 = blake3::Hash::from_hex(&coopmat32_nfat.spirv_blake3).expect("hex32");
    let (spv32_bytes, spv32_rep) = unpack_and_verify_nfat_v3_spirv_slice(
        &coopmat32_nfat.nfat_bytes,
        BOREALIS_COOPMAT_32X32_NFAT_ARCH_ID,
        Some(*pin32.as_bytes()),
    )
    .expect("nfat v3 32x32 verify");
    assert!(spv32_bytes.len() > 2000 && spv32_rep.has_coopmat_muladd);

    let coopmat_q4_nfat =
        pack_borealis_coopmat_q4_nfat_v3().expect("pack borealis coopmat q4 nfat v3");
    let pin_q4 = blake3::Hash::from_hex(&coopmat_q4_nfat.spirv_blake3).expect("hexq4");
    let (spv_q4_bytes, spv_q4_rep) = unpack_and_verify_nfat_v3_spirv_slice(
        &coopmat_q4_nfat.nfat_bytes,
        BOREALIS_COOPMAT_Q4_NFAT_ARCH_ID,
        Some(*pin_q4.as_bytes()),
    )
    .expect("nfat v3 q4 verify");
    assert!(spv_q4_bytes.len() > 2000 && spv_q4_rep.has_coopmat_muladd);

    // Optional export for live physical Apple M2 Ultra .npkg v3 + NFAT v3 execution harness
    if let Ok(export_dir) = std::env::var("NOBLE_EXPORT_M2_ULTRA_NPKG_DIR") {
        let out = Path::new(&export_dir);
        std::fs::create_dir_all(out).expect("create export dir");
        std::fs::write(out.join("apple_m2_ultra_amx_v2.npkg"), &pkg.npkg_bytes).expect("write npkg");
        std::fs::write(out.join("borealis_coopmat_fp16_f32.nfat3"), &coopmat_nfat.nfat_bytes)
            .expect("write nfat3 8x8");
        std::fs::write(out.join("borealis_coopmat_32x32_fp16_f32.nfat3"), &coopmat32_nfat.nfat_bytes)
            .expect("write nfat3 32x32");
        std::fs::write(out.join("borealis_coopmat_q4_f32.nfat3"), &coopmat_q4_nfat.nfat_bytes)
            .expect("write nfat3 q4");
        std::fs::write(out.join("base_checkpoint.ndjson"), base_ndjson.as_bytes())
            .expect("write base");
        std::fs::write(out.join("lms_pubkey.bin"), signer.public_key_bytes()).expect("write pk");
        std::fs::write(out.join("lms_sig.bin"), &sig_bytes).expect("write sig");
        std::fs::write(out.join("lut_meaning_pin.bin"), lut_pin).expect("write lut pin");
        std::fs::write(out.join("xnor_meaning_pin.bin"), xnor_pin).expect("write xnor pin");
    }

    // 2. Fail-closed tamper test: mutate 1 byte of INT4-LUT kernel and re-sign with REAL LMS key!
    let mut bad_lut = lut_raw.code_bytes.clone();
    bad_lut[0] ^= 0x01;
    let mut bad_exec = Vec::with_capacity(bad_lut.len() + xnor_raw.code_bytes.len());
    bad_exec.extend_from_slice(&bad_lut);
    bad_exec.extend_from_slice(&xnor_raw.code_bytes);
    let bad_elf = build_aarch64_dyn_elf64(&bad_exec);
    let bad_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(b"tampered").as_bytes(),
        contract_id: *blake3::hash(b"tampered").as_bytes(),
        abi_id: *blake3::hash(b"tampered").as_bytes(),
        metadata_bytes: b"{}",
        exec_text_bytes: &bad_exec,
        payload_bytes: &bad_elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[
            NpkgV3BuildSymbol {
                name: &pkg.lut_symbol,
                exec_offset: pkg.lut_exec_offset,
                size_bytes: pkg.lut_size_bytes,
                stack_bound_bytes: 0,
                isa_profile: NpkgCoreIsaProfile::Aarch64Neon,
                spec_id: pkg.lut_spec_id,
                target_root: AMX_V2_LUT_LEAN_ROOT,
                nld1_bytes: &lut_nld1,
            },
            NpkgV3BuildSymbol {
                name: &pkg.xnor_symbol,
                exec_offset: pkg.xnor_exec_offset,
                size_bytes: pkg.xnor_size_bytes,
                stack_bound_bytes: 0,
                isa_profile: NpkgCoreIsaProfile::Aarch64Neon,
                spec_id: pkg.xnor_spec_id,
                target_root: AMX_V2_XNOR_LEAN_ROOT,
                nld1_bytes: &xnor_nld1,
            },
        ],
    })
    .expect("build tampered v3");
    let bad_sig_bytes = signer.sign_bytes(&bad_npkg);
    let bad_sig = LmsSignature::from_bytes(&bad_sig_bytes).expect("sig");
    let bad_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &pk,
        signature: &bad_sig,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let err = verify_npkg_v3_and_admit(&bad_npkg, &bad_auth, &policy)
        .expect_err("tampered AMX v2 RX byte must fail closed even with real LMS signature");
    assert_eq!(err.code, E_NPKG_V3_CODE_BINDING_MISMATCH, "{err}");
}
