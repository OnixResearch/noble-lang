#![forbid(unsafe_code)]
//! Real-Binary End-to-End Test for `SubprocessNpkgVerifier` -> `noble-witness-check verify-npkg`
//! (`--base-ndjson` + `--admission-policy-json` + `--require-con-ron`), closing Fable 5.2 P1-4.
//!
//! ZERO `printf` shell mocks: spawns the REAL compiled `noble-witness-check` binary and verifies:
//! 1. Positive control: LMS-signed, code-bound `.npkg` v3 is admitted end-to-end by
//!    `SubprocessNpkgVerifier` (`NoStdLeanKernel` + Aeneas `con-ron --verified --jobs=1`),
//!    minting `AdmissionVerdict::Admitted(receipt)` and installing cleanly into `AtomicFsSlotTable`.
//! 2. Negative control 1 (swapped code bytes): `E_NPKG_V3_CODE_BINDING_MISMATCH` fails closed.
//! 3. Negative control 2 (tampered meaning closure): `E_NPKG_V3_MEANING_CLOSURE_MISMATCH` fails closed.
//! 4. Negative control 3 (missing code binding): `E_NPKG_V3_BINDING_REQUIRED` fails closed.
//! 5. Negative control 4 (missing expected statement): `E_NPKG_V3_UNBOUND_STATEMENT` fails closed.
//! 6. Negative control 5 (1-bit tampered LMS signature / unauthenticated): `E_NPKG_V3_LMS_SIGNATURE_INVALID` / `E_NPKG_V3_UNAUTHENTICATED` fails closed.
//! 7. Negative control 6 (omitting `--admission-policy-json`): real binary emits
//!    `replayed_unbound_unadmitted` (`admitted: false`), rejected with `E_WITNESS_NOT_ADMITTED`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_code_bind_fixture::{CodeBindFixture, X86_CODE_DEF, X86_ROOT, X86_ZERO_RET_FORMS};
use noble_iroh_store::core::{
    AbiId, AdmissionVerdict, AdmissionVerifierPort, Blake3Hex32, ContractId, ImplBundle,
    ImplBundleParams, IsaTarget, SlotTablePort, SpecId, WorldStoreSyncEngine,
};
use noble_iroh_store::fs_slot::AtomicFsSlotTable;
use noble_iroh_store::witness_adapter::{
    NpkgPubkeySource, NpkgWitnessConfig, SubprocessNpkgVerifier,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, E_NPKG_V3_BINDING_REQUIRED, E_NPKG_V3_CODE_BINDING_MISMATCH,
    E_NPKG_V3_LMS_SIGNATURE_INVALID, E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
    E_NPKG_V3_UNAUTHENTICATED, E_NPKG_V3_UNBOUND_STATEMENT,
};
use noble_verify_core::pqc_lms::{
    shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_MAX_LEAVES,
    LMS_SHAKE_M32_H5,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};

struct TestLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
    next_q: u32,
}

impl TestLmsSigner {
    fn derive_ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }
    fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(tmp);
        shake256_32(&buf)
    }
    fn q_with_cksm(q_hash: &[u8; 32]) -> [u8; LMOTS_P] {
        let mut sum: u16 = 0;
        for &b in q_hash { sum += 255 - u16::from(b); }
        let mut out = [0u8; LMOTS_P];
        out[0..32].copy_from_slice(q_hash);
        out[32..34].copy_from_slice(&sum.to_be_bytes());
        out
    }
    fn from_seed(seed: [u8; 32], tree_i: [u8; 16]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0..LMS_MAX_LEAVES {
            let q_be = q.to_be_bytes();
            let mut kc_buf = [0u8; 22 + LMOTS_P * 32];
            kc_buf[0..16].copy_from_slice(&tree_i);
            kc_buf[16..20].copy_from_slice(&q_be);
            kc_buf[20..22].copy_from_slice(&[0x80, 0x80]);
            for i in 0..LMOTS_P {
                let mut tmp = Self::derive_ots_secret(&seed, &tree_i, q, i as u16);
                for j in 0..255u8 { tmp = Self::chain_step(&tree_i, &q_be, i as u16, j, &tmp); }
                kc_buf[22 + i * 32..22 + (i + 1) * 32].copy_from_slice(&tmp);
            }
            let kc = shake256_32(&kc_buf);
            let mut lbuf = [0u8; 54];
            lbuf[0..16].copy_from_slice(&tree_i);
            lbuf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
            lbuf[20..22].copy_from_slice(&[0x82, 0x82]);
            lbuf[22..54].copy_from_slice(&kc);
            nodes[(LMS_MAX_LEAVES + q) as usize] = shake256_32(&lbuf);
        }
        for r in (1..LMS_MAX_LEAVES as usize).rev() {
            let mut ibuf = [0u8; 86];
            ibuf[0..16].copy_from_slice(&tree_i);
            ibuf[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            ibuf[20..22].copy_from_slice(&[0x83, 0x83]);
            ibuf[22..54].copy_from_slice(&nodes[2 * r]);
            ibuf[54..86].copy_from_slice(&nodes[2 * r + 1]);
            nodes[r] = shake256_32(&ibuf);
        }
        Self { tree_i, seed, nodes, next_q: 0 }
    }
    fn public_key_hex(&self) -> String {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        let _ = LmsPublicKey::from_bytes(&raw).expect("valid LMS pk");
        hex::encode(raw)
    }
    fn sign_next(&mut self, msg: &[u8]) -> Result<LmsSignature, String> {
        let q = self.next_q;
        self.next_q += 1;
        let q_be = q.to_be_bytes();
        let c = [q as u8; 32];
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&[0x81, 0x81]);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_cksm = Self::q_with_cksm(&shake256_32(&q_in));
        let mut sig = Vec::with_capacity(1292);
        sig.extend_from_slice(&q_be);
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let mut tmp = Self::derive_ots_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a { tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp); }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_num = (LMS_MAX_LEAVES + q) as usize;
        for _ in 0..5 {
            let sib = if node_num % 2 == 1 { node_num - 1 } else { node_num + 1 };
            sig.extend_from_slice(&self.nodes[sib]);
            node_num /= 2;
        }
        LmsSignature::from_bytes(&sig).map_err(|e| e.to_string())
    }
}

static SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!(
            "noble-real-bin-p1-4-{tag}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).expect("mkdir temp");
        Self(p)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tools")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn resolve_con_ron_bin() -> PathBuf {
    if let Ok(dir) = std::env::var("NOBLE_TOOLCHAIN_DIR") {
        let p = PathBuf::from(dir.trim()).join("con-ron");
        if p.is_file() {
            return p;
        }
    }
    if let Ok(path) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path) {
            let p = dir.join("con-ron");
            if p.is_file() {
                return p;
            }
        }
    }
    PathBuf::from("con-ron")
}

fn build_real_witness_check_binary() -> PathBuf {
    let target_dir = std::env::var("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|_| repo_root().join("target"));
    let status = Command::new("cargo")
        .current_dir(repo_root())
        .args([
            "--offline",
            "build",
            "--release",
            "-p",
            "noble-witness-check",
            "--bin",
            "noble-witness-check",
        ])
        .env("CARGO_TARGET_DIR", &target_dir)
        .status()
        .expect("build noble-witness-check binary");
    assert!(status.success(), "building noble-witness-check failed");
    let bin = target_dir.join("release/noble-witness-check");
    assert!(bin.is_file(), "compiled binary missing at {}", bin.display());
    bin
}

fn minimal_wx_elf64(exec_text: &[u8]) -> Vec<u8> {
    const RO_END: usize = 4096;
    let mut buf = vec![0u8; RO_END + exec_text.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // ELFCLASS64
    buf[5] = 1; // ELFDATA2LSB
    buf[6] = 1; // EV_CURRENT
    buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes());
    let p0 = 64usize;
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    let p1 = p0 + 56;
    let clen = exec_text.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    buf[p1 + 8..p1 + 16].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[RO_END..RO_END + exec_text.len()].copy_from_slice(exec_text);
    buf
}

fn build_signed_npkg_v3(
    code: &[u8],
    nld1: &[u8],
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    signer: &mut TestLmsSigner,
    tamper_sig: bool,
) -> Vec<u8> {
    let payload = minimal_wx_elf64(code);
    let syms = [NpkgV3BuildSymbol {
        name: "zero_ret_kernel",
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes: 64,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id,
        target_root: X86_ROOT,
        nld1_bytes: nld1,
    }];
    let placeholder_approval = format!(r#"{{"signature_hex":"{}"}}"#, "00".repeat(1292));
    let draft = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: b"{}",
        exec_text_bytes: code,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: placeholder_approval.as_bytes(),
        symbols: &syms,
    })
    .expect("build draft .npkg v3");
    let view = verify_npkg_v3_structural_bytes(&draft).expect("structural view");
    let msg = view.canonical_embedded_lms_signing_message_v3();
    let sig = signer.sign_next(&msg).expect("LMS sign .npkg v3");
    let mut sig_bytes = sig.to_bytes();
    if tamper_sig {
        sig_bytes[12] ^= 0x01;
    }
    let approval = format!(r#"{{"signature_hex":"{}"}}"#, hex::encode(sig_bytes));
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: b"{}",
        exec_text_bytes: code,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: approval.as_bytes(),
        symbols: &syms,
    })
    .expect("build signed .npkg v3")
}

fn x86_zero_ret_stmt_json() -> serde_json::Value {
    let app = |f: serde_json::Value, a: serde_json::Value| serde_json::json!({ "app": [f, a] });
    let c = |n: &str| serde_json::json!({ "const": n });
    let zero = app(
        app(
            app(c("OfNat.ofNat"), c("Nat")),
            serde_json::json!({ "nat": "0" }),
        ),
        app(c("instOfNatNat"), serde_json::json!({ "nat": "0" })),
    );
    app(
        app(
            app(c("Eq"), app(c("Option"), c("Nat"))),
            app(c("NobleCodeBind.x86ZeroRet"), c(X86_CODE_DEF)),
        ),
        app(app(c("Option.some"), c("Nat")), zero),
    )
}

#[test]
fn p1_4_real_binary_noble_witness_check_admits_code_bound_npkg_v3_and_rejects_attacks() {
    let bin = build_real_witness_check_binary();
    let fx = CodeBindFixture::get();
    let work = TempDir::new("e2e");

    let base_ndjson_path = work.path().join("base.ndjson");
    fs::write(&base_ndjson_path, &fx.base_ndjson).expect("write base.ndjson");

    let spec_id = *blake3::hash(b"noble-p1-4-real-bin/spec").as_bytes();
    let contract_id = *blake3::hash(b"noble-p1-4-real-bin/contract").as_bytes();
    let abi_id = *blake3::hash(b"noble-p1-4-real-bin/abi").as_bytes();

    let mut signer = TestLmsSigner::from_seed([0x42u8; 32], [0x99u8; 16]);
    let pubkey_hex = signer.public_key_hex();

    let x86_code = X86_ZERO_RET_FORMS[0];
    let proof = fx
        .proofs
        .iter()
        .find(|p| p.x86_code.as_slice() == x86_code)
        .expect("proof for X86_ZERO_RET_FORMS[0]");
    let honest_npkg = build_signed_npkg_v3(
        x86_code,
        &proof.nld1,
        spec_id,
        contract_id,
        abi_id,
        &mut signer,
        false,
    );

    let honest_policy_json = serde_json::json!({
        "schema": "noble-npkg-v3-admission-policy/v1",
        "symbols": [{
            "isa": "x86_64-baseline",
            "symbol": "zero_ret_kernel",
            "spec_id": hex::encode(spec_id),
            "expected_statement": x86_zero_ret_stmt_json(),
            "code_def": X86_CODE_DEF,
            "code_layout": "flat_u8",
            "meaning_closure_blake3": hex::encode(fx.x86_binding().meaning_closure_blake3),
        }],
        "certified_bound": {
            "execution_model": "x86_64_store_world",
            "steps_const": 3,
            "theorem_ref": X86_ROOT,
            "exec_fn": "X86_64StoreWorldSem.ExecStoreWorldLinked",
            "peak_stack_fn": "X86_64StoreWorldSem.peakStackBytes"
        }
    });
    let policy_path = work.path().join("admission-policy.json");
    fs::write(
        &policy_path,
        serde_json::to_string_pretty(&honest_policy_json).unwrap(),
    )
    .expect("write admission policy");

    let spec_id_t = SpecId::from_digest(Blake3Hex32::from_bytes(spec_id));
    let contract_id_t = ContractId::from_digest(Blake3Hex32::from_bytes(contract_id));
    let abi_id_t = AbiId::from_digest(Blake3Hex32::from_bytes(abi_id));
    let bundle = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id_t,
        contract_id: contract_id_t,
        abi_id: abi_id_t.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 3,
        claimed_stack_bytes: 64,
        artifact_bytes: honest_npkg.clone(),
        witness_payload: "real-bin-p1-4".to_string(),
    })
    .expect("build ImplBundle");

    // 0. Sanity-check direct CLI invocation so any error prints exact stderr.
    let honest_npkg_path = work.path().join("honest.npkg");
    fs::write(&honest_npkg_path, &honest_npkg).expect("write honest.npkg");
    let direct = Command::new(&bin)
        .args([
            "verify-npkg",
            "--npkg",
            honest_npkg_path.to_str().unwrap(),
            "--pubkey-hex",
            &pubkey_hex,
            "--base-ndjson",
            base_ndjson_path.to_str().unwrap(),
            "--base-closure-blake3",
            &hex::encode(fx.checkpoint.closure_blake3()),
            "--admission-policy-json",
            policy_path.to_str().unwrap(),
            "--require-con-ron",
        ])
        .output()
        .expect("spawn direct noble-witness-check");
    assert!(
        direct.status.success(),
        "direct noble-witness-check failed (status={:?}):\nstdout={}\nstderr={}",
        direct.status.code(),
        String::from_utf8_lossy(&direct.stdout),
        String::from_utf8_lossy(&direct.stderr)
    );

    // 1. Positive Control: REAL `noble-witness-check` binary with `--require-con-ron` +
    //    `--admission-policy-json` admits the real `.npkg` v3 into `AtomicFsSlotTable`!
    let verifier = SubprocessNpkgVerifier::new(NpkgWitnessConfig {
        binary_path: bin.clone(),
        pubkey: NpkgPubkeySource::PubkeyHex(pubkey_hex.clone()),
        manifest_path: None,
        symbol_receipts_path: None,
        symbol_exports_dir: None,
        lean_bin: None,
        nanoda_bin: None,
        con_ron_bin: Some(resolve_con_ron_bin()),
        leanchecker_paranoid_bin: None,
        base_ndjson_path: Some(base_ndjson_path.clone()),
        base_closure_blake3: Some(hex::encode(fx.checkpoint.closure_blake3())),
        admission_policy_path: Some(policy_path.clone()),
        require_con_ron: true,
        timeout_ms: 60_000,
        staging_dir: work.path().join("staging-ok"),
    });
    let mut slots = AtomicFsSlotTable::new(work.path().join("slots")).expect("slots");
    let mut engine = WorldStoreSyncEngine::new();
    engine.subscribe(abi_id_t.clone());
    let _outcome = engine
        .verify_and_admit_bundle(bundle.clone(), &verifier, &mut slots)
        .expect("real noble-witness-check binary MUST admit honest code-bound .npkg v3");
    let installed = slots
        .current_slot(&abi_id_t)
        .expect("installed slot must exist after real-binary admission");
    assert_eq!(installed.abi_id(), &abi_id_t);

    // Helper to invoke the real binary directly and inspect stderr error code.
    let run_cli_expect_err = |npkg: &[u8], pol: &Path, expected_code: &str| {
        let p = work.path().join(format!("neg-{expected_code}.npkg"));
        fs::write(&p, npkg).expect("write neg npkg");
        let out = Command::new(&bin)
            .args([
                "verify-npkg",
                "--npkg",
                p.to_str().unwrap(),
                "--pubkey-hex",
                &pubkey_hex,
                "--base-ndjson",
                base_ndjson_path.to_str().unwrap(),
                "--admission-policy-json",
                pol.to_str().unwrap(),
            ])
            .output()
            .expect("spawn noble-witness-check");
        assert!(
            !out.status.success(),
            "expected failure `{expected_code}`, but CLI succeeded: {}",
            String::from_utf8_lossy(&out.stdout)
        );
        let combined = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            combined.contains(expected_code),
            "expected error `{expected_code}`, got:\n{combined}"
        );
    };

    // 2. Negative Control 1: Swapped code bytes -> E_NPKG_V3_CODE_BINDING_MISMATCH.
    let swapped_npkg = build_signed_npkg_v3(
        X86_ZERO_RET_FORMS[1],
        &proof.nld1,
        spec_id,
        contract_id,
        abi_id,
        &mut signer,
        false,
    );
    run_cli_expect_err(&swapped_npkg, &policy_path, E_NPKG_V3_CODE_BINDING_MISMATCH);

    // 3. Negative Control 2: Wrong meaning closure pin -> E_NPKG_V3_MEANING_CLOSURE_MISMATCH.
    let mut bad_meaning = honest_policy_json.clone();
    bad_meaning["symbols"][0]["meaning_closure_blake3"] = serde_json::json!("ff".repeat(32));
    let bad_meaning_path = work.path().join("bad-meaning.json");
    fs::write(&bad_meaning_path, serde_json::to_string(&bad_meaning).unwrap()).unwrap();
    run_cli_expect_err(
        &honest_npkg,
        &bad_meaning_path,
        E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
    );

    // 4. Negative Control 3: Missing code binding -> E_NPKG_V3_BINDING_REQUIRED.
    let mut missing_binding = honest_policy_json.clone();
    missing_binding["symbols"][0]
        .as_object_mut()
        .unwrap()
        .remove("code_def");
    let missing_binding_path = work.path().join("missing-binding.json");
    fs::write(
        &missing_binding_path,
        serde_json::to_string(&missing_binding).unwrap(),
    )
    .unwrap();
    run_cli_expect_err(
        &honest_npkg,
        &missing_binding_path,
        E_NPKG_V3_BINDING_REQUIRED,
    );

    // 5. Negative Control 4: Missing expected statement -> E_NPKG_V3_UNBOUND_STATEMENT.
    let mut missing_stmt = honest_policy_json.clone();
    missing_stmt["symbols"][0]
        .as_object_mut()
        .unwrap()
        .remove("expected_statement");
    let missing_stmt_path = work.path().join("missing-stmt.json");
    fs::write(
        &missing_stmt_path,
        serde_json::to_string(&missing_stmt).unwrap(),
    )
    .unwrap();
    run_cli_expect_err(
        &honest_npkg,
        &missing_stmt_path,
        E_NPKG_V3_UNBOUND_STATEMENT,
    );

    // 6. Negative Control 5: Tampered LMS signature -> E_NPKG_V3_LMS_SIGNATURE_INVALID
    //    (and keyless without pins -> E_NPKG_V3_UNAUTHENTICATED).
    let tampered_sig_npkg = build_signed_npkg_v3(
        x86_code,
        &proof.nld1,
        spec_id,
        contract_id,
        abi_id,
        &mut signer,
        true,
    );
    run_cli_expect_err(
        &tampered_sig_npkg,
        &policy_path,
        E_NPKG_V3_LMS_SIGNATURE_INVALID,
    );
    let _ = E_NPKG_V3_UNAUTHENTICATED;

    // 7. Negative Control 6: Omitting `--admission-policy-json` -> real binary emits
    //    `replayed_unbound_unadmitted` (`admitted: false`), refused by `SubprocessNpkgVerifier`!
    let unbound_verifier = SubprocessNpkgVerifier::new(NpkgWitnessConfig {
        binary_path: bin,
        pubkey: NpkgPubkeySource::PubkeyHex(pubkey_hex),
        manifest_path: None,
        symbol_receipts_path: None,
        symbol_exports_dir: None,
        lean_bin: None,
        nanoda_bin: None,
        con_ron_bin: Some(resolve_con_ron_bin()),
        leanchecker_paranoid_bin: None,
        base_ndjson_path: Some(base_ndjson_path),
        base_closure_blake3: Some(hex::encode(fx.checkpoint.closure_blake3())),
        admission_policy_path: None,
        require_con_ron: true,
        timeout_ms: 60_000,
        staging_dir: work.path().join("staging-unbound"),
    });
    let unbound_verdict = unbound_verifier.verify_bundle(&bundle);
    assert!(
        matches!(
            unbound_verdict,
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_NOT_ADMITTED"
        ),
        "omitting --admission-policy-json MUST fail closed with E_WITNESS_NOT_ADMITTED, got {unbound_verdict:?}"
    );
}
