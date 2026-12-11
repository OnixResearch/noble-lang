#![forbid(unsafe_code)]
//! Wave 21+ Track 2: Live Triple-Kernel Option B Reflective Certificate Benchmark & Multi-Closure
//! `BaseExportCheckpointCache` Reuse Test (`option_b_reflective_cert_bench.rs`).
//!
//! Verifies LIVE on pinned Lean 4.35 + `bwrap` + `prlimit` + cBPF seccomp + ALL THREE independent
//! kernels (`nanoda_bin` strict 8 MiB stack, `con-ron --verified`, `leanchecker-paranoid --fresh --from-export`):
//! 1. `NobleReflectiveCertDemo.lean` (< 250 LOC, >= 15x smaller than `NobleBlake3FastByteProof.lean`'s
//!    4,817 LOC) certifying a 19-instruction, 61-byte constant-time x86-64/SSE2 ARX quarter-round +
//!    SIMD mix kernel via ONE `checkExecCert_sound arxQuarterRoundCert rfl` call -> LMS-bound
//!    `ReleaseReceipt` in < 3s live triple-kernel replay.
//! 2. Multi-candidate `BaseExportCheckpointCache` reuse keyed strictly by
//!    `(base_closure_blake3, prefix_blake3)` with bit-for-bit parity against full
//!    `verify_option_b_export_file` and fail-closed prefix/delta/closure/machine-byte tamper controls.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use noble_pcc::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN};
use noble_pcc::pqc_lms::{
    canonical_spec_manifest_signing_message, encode_hex, shake256_32, LmsPublicKey, LmsSignature,
    LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_MAX_LEAVES,
    LMS_SHAKE_M32_H5,
};
use noble_pcc::release::delta_export::{
    BaseClosureProfile, BaseExportCheckpointCache, DEFAULT_MAX_CHECKPOINT_ENTRIES,
};
use noble_pcc::release::option_b_sandbox::{
    elaborate_and_export_in_sandbox_sealed, replay_option_b_export_triple_kernel,
    verify_option_b_export, verify_option_b_export_file, ConRonJobs, OptionBExpectedDef,
    OptionBExpectedDefValue, OptionBExprAst, OptionBPinnedBaseClosure, OptionBSandboxPolicy,
    OptionBStatementAuthority, OptionBTargetBinding, OPTB_BINDING_DEF_ABI_ID,
    OPTB_BINDING_DEF_ARTIFACT, OPTB_BINDING_DEF_CANDIDATE_SSA, OPTB_BINDING_DEF_CONTRACT_ID,
    OPTB_BINDING_DEF_SPEC_ID,
};
use noble_pcc::release::spec_manifest::{
    compute_spec_profile_manifest_blake3, verify_spec_profile_manifest, HardeningPolicy,
    SpecProfileIdentityInput, UntrustedSpecProfileManifest, SPEC_PROFILE_MANIFEST_SCHEMA,
};
use noble_pcc::release::{
    certify_option_b, BaseOleanCachePolicy, BaseOleanClosure, OptionBCertifyRequest,
    PinnedToolchain, ReleaseChecker, ReleasePolicy, UntrustedReceipt, VerifiedBaseExportCheckpoint,
    VerifiedBaseOleanStage, E_OPTB_DELTA_CLOSURE_MISMATCH, E_OPTB_DELTA_PREFIX_MISMATCH,
    RELEASE_NANODA_STACK_BYTES, RELEASE_RECEIPT_SCHEMA, RELEASE_TRUST_MODEL,
};

const ARX_CODE_BYTES: [u8; 61] = [
    0x48, 0x01, 0xf7, 0x48, 0x31, 0xf9, 0x48, 0xc1, 0xc9, 0x20, 0x48, 0x01, 0xca, 0x48, 0x31, 0xd6,
    0x48, 0xc1, 0xce, 0x18, 0x48, 0x01, 0xf7, 0x48, 0x31, 0xf9, 0x48, 0xc1, 0xc9, 0x10, 0x48, 0x01,
    0xca, 0x48, 0x31, 0xd6, 0x48, 0xc1, 0xce, 0x3f, 0x48, 0x89, 0xf8, 0x48, 0x31, 0xf0, 0x48, 0x31,
    0xd0, 0x48, 0x31, 0xc8, 0x66, 0x0f, 0xfe, 0xc1, 0x66, 0x0f, 0xef, 0xc2, 0xc3,
];

const ARX_TRACE_PCS: [u64; 19] = [
    0, 3, 6, 10, 13, 16, 20, 23, 26, 30, 33, 36, 40, 43, 46, 49, 52, 56, 60,
];

const NOBLE_BASE_DEFS_EXPORT_ROOTS: &[&str] = &[
    "NobleBaseDefs.evalStoreWorldProg",
    "NobleBaseDefs.SWEntryPreSat",
    "NobleBaseDefs.CtSecretIndependent",
    "NobleBaseDefs.memFramePreserved",
    "NobleBaseDefs.MemAbiInitState",
    "NobleBaseDefs.EntryPreSat",
    "NobleBaseDefs.StackMemDisjoint",
    "NobleBaseDefs.linkTableWellFormed",
    "NobleBaseDefs.mkLinkEnv",
    "NobleBaseDefs.seqSWStmts",
    "NobleBaseDefs.condMem",
    "NobleBaseDefs.spanAuthorized",
    "NobleBaseDefs.readU64",
    "NobleBaseDefs.writeU64",
    "NobleBaseDefs.CtLeakEvent",
    "NobleBaseDefs.CtTrace",
];

const DEMO_THM_NAME: &str = "NobleReflectiveCertDemo.arx_option_b_target";
const DEMO_CODE_DEF: &str = "NobleReflectiveCertDemo.arxQuarterRoundCodeBytes";
const DEMO_TRACE_DEF: &str = "NobleReflectiveCertDemo.arxQuarterRoundTrace";

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];
const LMS_TREE_H: usize = 5;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root two levels above crates/noble-pcc")
        .to_path_buf()
}

fn cache_root() -> PathBuf {
    std::env::var_os("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            PathBuf::from(std::env::var_os("HOME").expect("HOME set for cache")).join(".cache")
        })
        .join("noble-pcc")
        .join("base-oleans")
}

fn decode_hex32(hex: &str) -> [u8; 32] {
    assert_eq!(hex.len(), 64);
    let bytes = hex.as_bytes();
    let mut out = [0u8; 32];
    for (idx, slot) in out.iter_mut().enumerate() {
        let nib = |b: u8| match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            other => panic!("invalid hex byte {other}"),
        };
        *slot = (nib(bytes[idx * 2]) << 4) | nib(bytes[idx * 2 + 1]);
    }
    out
}

struct TestLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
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
        for &b in q_hash {
            sum += 255 - u16::from(b);
        }
        let mut out = [0u8; LMOTS_P];
        out[0..32].copy_from_slice(q_hash);
        out[32..34].copy_from_slice(&sum.to_be_bytes());
        out
    }

    fn derive_kc(tree_i: &[u8; 16], q_be: &[u8; 4], zs: &[[u8; 32]; LMOTS_P]) -> [u8; 32] {
        let mut buf = [0u8; 22 + LMOTS_P * 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&LMS_D_PBLC);
        for (idx, z) in zs.iter().enumerate() {
            buf[22 + idx * 32..22 + (idx + 1) * 32].copy_from_slice(z);
        }
        shake256_32(&buf)
    }

    fn leaf_hash(tree_i: &[u8; 16], q: u32, kc: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 54];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
        buf[20..22].copy_from_slice(&LMS_D_LEAF);
        buf[22..54].copy_from_slice(kc);
        shake256_32(&buf)
    }

    fn internal_hash(tree_i: &[u8; 16], r: u32, left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 86];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&r.to_be_bytes());
        buf[20..22].copy_from_slice(&LMS_D_INTR);
        buf[22..54].copy_from_slice(left);
        buf[54..86].copy_from_slice(right);
        shake256_32(&buf)
    }

    fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0..LMS_MAX_LEAVES {
            let q_be = q.to_be_bytes();
            let mut zs = [[0u8; 32]; LMOTS_P];
            for (i, z_slot) in zs.iter_mut().enumerate() {
                let i_u16 = u16::try_from(i).expect("LMOTS_P fits");
                let mut tmp = Self::derive_ots_secret(&seed, &tree_i, q, i_u16);
                for j in 0..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i_u16, j, &tmp);
                }
                *z_slot = tmp;
            }
            let kc = Self::derive_kc(&tree_i, &q_be, &zs);
            nodes[usize::try_from(LMS_MAX_LEAVES + q).expect("leaf idx")] =
                Self::leaf_hash(&tree_i, q, &kc);
        }
        for r in (1..usize::try_from(LMS_MAX_LEAVES).expect("max leaves")).rev() {
            nodes[r] = Self::internal_hash(
                &tree_i,
                u32::try_from(r).expect("node idx"),
                &nodes[2 * r],
                &nodes[2 * r + 1],
            );
        }
        Self { tree_i, seed, nodes }
    }

    fn public_key(&self) -> LmsPublicKey {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid LMS pk")
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&LMS_D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_cksm = Self::q_with_cksm(&shake256_32(&q_in));
        let mut sig = Vec::with_capacity(4 + 4 + 32 + LMOTS_P * 32 + 4 + LMS_TREE_H * 32);
        sig.extend_from_slice(&q_be);
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let i_u16 = u16::try_from(i).expect("i fits");
            let mut tmp = Self::derive_ots_secret(&self.seed, &self.tree_i, q, i_u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i_u16, j, &tmp);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_num = usize::try_from(LMS_MAX_LEAVES + q).expect("node");
        for _ in 0..LMS_TREE_H {
            sig.extend_from_slice(&self.nodes[node_num ^ 1]);
            node_num >>= 1;
        }
        LmsSignature::from_bytes(&sig).expect("valid LMS sig")
    }
}

fn sign_manifest(
    signer: &TestLmsSigner,
    q: u32,
    (spec_id, contract_id, abi_id): ([u8; 32], [u8; 32], [u8; 32]),
    semantics_closure_blake3: [u8; 32],
    target_theorem_ast_blake3: [u8; 32],
) -> UntrustedSpecProfileManifest {
    let id_in = SpecProfileIdentityInput {
        spec_id,
        contract_id,
        abi_id,
        semantics_closure_blake3,
        target_theorem_ast_blake3,
        allowed_sw_imports: Vec::new(),
        max_stack_bytes: 64,
        max_unverified_rx_bytes: 0,
        hardening_policy: HardeningPolicy::strict_all(),
    };
    let mb3 = compute_spec_profile_manifest_blake3(&id_in);
    let msg = canonical_spec_manifest_signing_message(&mb3, &spec_id, &contract_id, &abi_id);
    let sig = signer.sign(q, [u8::try_from(q).expect("small q"); 32], &msg);
    UntrustedSpecProfileManifest {
        schema: SPEC_PROFILE_MANIFEST_SCHEMA.to_string(),
        spec_id: encode_hex(&spec_id),
        contract_id: encode_hex(&contract_id),
        abi_id: encode_hex(&abi_id),
        semantics_closure_blake3: encode_hex(&semantics_closure_blake3),
        target_theorem_ast_blake3: encode_hex(&target_theorem_ast_blake3),
        allowed_sw_imports: Vec::new(),
        max_stack_bytes: 64,
        max_unverified_rx_bytes: 0,
        hardening_policy: HardeningPolicy::strict_all(),
        manifest_blake3: encode_hex(&mb3),
        signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
        lms_signature_hex: sig.to_hex(),
        display_metadata: None,
    }
}

fn c(name: &str) -> OptionBExprAst { OptionBExprAst::Const(name.to_string()) }

fn nat_lit(n: u64) -> OptionBExprAst {
    let s = n.to_string();
    OptionBExprAst::app_chain(
        c("OfNat.ofNat"),
        vec![
            c("Nat"),
            OptionBExprAst::NatVal(s.clone()),
            OptionBExprAst::app(c("instOfNatNat"), OptionBExprAst::NatVal(s)),
        ],
    )
}

fn bv64_ty() -> OptionBExprAst { OptionBExprAst::app(c("BitVec"), nat_lit(64)) }

fn ast_list(elem_ty: &OptionBExprAst, elems: Vec<OptionBExprAst>) -> OptionBExprAst {
    let mut acc = OptionBExprAst::app(c("List.nil"), elem_ty.clone());
    for elem in elems.into_iter().rev() {
        acc = OptionBExprAst::app_chain(c("List.cons"), vec![elem_ty.clone(), elem, acc]);
    }
    acc
}

fn expected_arx_trace_ast() -> OptionBExprAst {
    let ev = c("NobleBaseDefs.CtLeakEvent");
    let elems = ARX_TRACE_PCS
        .iter()
        .map(|&pc| OptionBExprAst::app(c("NobleBaseDefs.CtLeakEvent.fetchPc"), nat_lit(pc)))
        .collect();
    ast_list(&ev, elems)
}

fn expected_arx_theorem_ast() -> OptionBExprAst {
    let bv64 = bv64_ty();
    let prod_bv = OptionBExprAst::app_chain(c("Prod"), vec![bv64.clone(), bv64.clone()]);
    let fst_bv = |v: u64| {
        OptionBExprAst::app_chain(
            c("Prod.fst"),
            vec![bv64.clone(), bv64.clone(), OptionBExprAst::BVar(v)],
        )
    };
    let pub_eq = OptionBExprAst::Lam {
        ty: Box::new(prod_bv.clone()),
        body: Box::new(OptionBExprAst::Lam {
            ty: Box::new(prod_bv.clone()),
            body: Box::new(OptionBExprAst::app_chain(
                c("Eq"),
                vec![bv64.clone(), fst_bv(1), fst_bv(0)],
            )),
        }),
    };
    let trace_of = OptionBExprAst::Lam {
        ty: Box::new(prod_bv.clone()),
        body: Box::new(OptionBExprAst::app_chain(
            c("Option.some"),
            vec![c("NobleBaseDefs.CtTrace"), c(DEMO_TRACE_DEF)],
        )),
    };
    let ct_part = OptionBExprAst::app_chain(
        c("NobleBaseDefs.CtSecretIndependent"),
        vec![prod_bv, pub_eq, trace_of],
    );
    let len_part = OptionBExprAst::app_chain(
        c("Eq"),
        vec![
            c("Nat"),
            OptionBExprAst::app_chain(c("List.length"), vec![c("UInt8"), c(DEMO_CODE_DEF)]),
            nat_lit(ARX_CODE_BYTES.len() as u64),
        ],
    );
    OptionBExprAst::app_chain(c("And"), vec![ct_part, len_part])
}

fn render_binding_defs(binding: &OptionBTargetBinding) -> String {
    format!(
        concat!(
            "\ndef {spec_def} : String := \"{spec}\"\n",
            "def {contract_def} : String := \"{contract}\"\n",
            "def {abi_def} : String := \"{abi}\"\n",
            "def {ssa_def} : String := \"{ssa}\"\n",
            "def {art_def} : String := \"{art}\"\n",
        ),
        spec_def = OPTB_BINDING_DEF_SPEC_ID,
        contract_def = OPTB_BINDING_DEF_CONTRACT_ID,
        abi_def = OPTB_BINDING_DEF_ABI_ID,
        ssa_def = OPTB_BINDING_DEF_CANDIDATE_SSA,
        art_def = OPTB_BINDING_DEF_ARTIFACT,
        spec = encode_hex(&binding.spec_id),
        contract = encode_hex(&binding.contract_id),
        abi = encode_hex(&binding.abi_id),
        ssa = encode_hex(&binding.candidate_ssa_blake3),
        art = encode_hex(&binding.artifact_blake3),
    )
}

fn make_arx_binding(tag: &str, demo_src: &str, artifact_blake3: [u8; 32]) -> OptionBTargetBinding {
    OptionBTargetBinding {
        spec_id: *blake3::hash(format!("noble-spec/v1:w21-reflective-arx-{tag}").as_bytes()).as_bytes(),
        contract_id: *blake3::hash(format!("noble-contract/v1:w21-reflective-arx-{tag}").as_bytes()).as_bytes(),
        abi_id: *blake3::hash(b"noble-abi/v1:x86_64-sysv-sse2-arx-61b").as_bytes(),
        candidate_ssa_blake3: *blake3::hash(demo_src.as_bytes()).as_bytes(),
        artifact_blake3,
        theorem_name: DEMO_THM_NAME.to_string(),
        expected_defs: vec![
            OptionBExpectedDef {
                name: DEMO_CODE_DEF.to_string(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: false,
                    expected_blake3: artifact_blake3,
                    expected_len: ARX_CODE_BYTES.len(),
                },
            },
            OptionBExpectedDef {
                name: DEMO_TRACE_DEF.to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(expected_arx_trace_ast()),
            },
        ],
    }
}

struct TempStageDir(PathBuf);
impl Drop for TempStageDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn live_wave21_reflective_cert_option_b_bench_and_cache_reuse() {
    let lean_bin = Path::new(DEFAULT_LEAN_BIN);
    if !lean_bin.exists() || !Path::new("/run/current-system/sw/bin/bwrap").exists() {
        eprintln!("[W21-REFL-BENCH] pinned Lean 4.35 or bwrap unavailable; skipping live bench");
        return;
    }

    let root = repo_root();
    let proof_dir = root.join("verification/gpu-lower/proofs");

    // 1. Assert >= 15x proof-size collapse vs hand-written byte proofs (`NobleBlake3FastByteProof.lean`).
    let demo_src_base = fs::read_to_string(proof_dir.join("NobleReflectiveCertDemo.lean"))
        .expect("read NobleReflectiveCertDemo.lean");
    let blake3_src = fs::read_to_string(proof_dir.join("NobleBlake3FastByteProof.lean"))
        .expect("read NobleBlake3FastByteProof.lean");
    let demo_loc = demo_src_base.lines().count();
    let blake3_loc = blake3_src.lines().count();
    let collapse_ratio = (blake3_loc as f64) / (demo_loc.max(1) as f64);
    assert!(demo_loc < 250, "NobleReflectiveCertDemo.lean must be < 250 LOC, got {demo_loc}");
    assert!(
        collapse_ratio >= 15.0,
        "proof-size collapse ratio must be >= 15x vs NobleBlake3FastByteProof.lean ({blake3_loc} / {demo_loc} = {collapse_ratio:.2}x)"
    );
    println!(
        "[W21-LOC-COLLAPSE] NobleReflectiveCertDemo={demo_loc} LOC vs NobleBlake3FastByteProof={blake3_loc} LOC => {collapse_ratio:.2}x reduction (61 machine bytes, 19 x86-64/SSE2 instrs)"
    );

    let toolchain = PinnedToolchain::verify(lean_bin, &LeanTrustOptions::default())
        .expect("verify pinned Lean 4.35 triple-kernel toolchain");
    let policy = OptionBSandboxPolicy::default_hardened().expect("default hardened policy");
    let auto_jobs = ConRonJobs::auto_safe();

    // 2. Stage NobleBaseDefs.olean (zero-copy) + compile NobleReflectiveExecCertSem.olean into
    // a private ephemeral dir (NEVER writes `.olean` into `verification/gpu-lower/proofs/`).
    let staged_nbd = VerifiedBaseOleanStage::load_or_build(
        &toolchain,
        &proof_dir,
        BaseOleanClosure::NobleBaseDefs,
        BaseOleanCachePolicy::CustomCacheRoot(cache_root()),
    )
    .expect("stage NobleBaseDefs.olean");

    let stage_tmp = TempStageDir(std::env::temp_dir().join(format!(
        "noble-w21-refl-stage-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("time")
            .as_nanos()
    )));
    fs::create_dir_all(&stage_tmp.0).expect("create temp stage dir");
    fs::copy(
        staged_nbd.path().join("NobleBaseDefs.olean"),
        stage_tmp.0.join("NobleBaseDefs.olean"),
    )
    .expect("copy NobleBaseDefs.olean into temp stage");

    let t_sem = Instant::now();
    let sem_status = Command::new(toolchain.lean_bin())
        .env("LEAN_PATH", &stage_tmp.0)
        .args(["-R"])
        .arg(&proof_dir)
        .arg("-o")
        .arg(stage_tmp.0.join("NobleReflectiveExecCertSem.olean"))
        .arg(proof_dir.join("NobleReflectiveExecCertSem.lean"))
        .status()
        .expect("compile NobleReflectiveExecCertSem.lean into temp dir");
    assert!(sem_status.success(), "NobleReflectiveExecCertSem.lean must compile cleanly");
    let sem_compile_ms = t_sem.elapsed().as_millis();
    println!("[W21-SEM-BUILD] NobleReflectiveExecCertSem compiled in {sem_compile_ms}ms");

    // 3. Build triple-kernel-verified NobleBaseDefs checkpoint and register it in BaseExportCheckpointCache.
    let pinned_nbd = OptionBPinnedBaseClosure::compiled_in_noble_base_defs();
    let base_export = elaborate_and_export_in_sandbox_sealed(
        &policy,
        &toolchain,
        "NobleBaseDefsAnchor",
        "import NobleBaseDefs\n",
        NOBLE_BASE_DEFS_EXPORT_ROOTS,
        Some(staged_nbd.path()),
    )
    .expect("export NobleBaseDefs base prefix");
    let checkpoint = VerifiedBaseExportCheckpoint::build_and_verify_base(
        base_export.sealed_export(),
        &pinned_nbd,
        &toolchain,
        60_000,
        auto_jobs,
    )
    .expect("build triple-kernel-verified NobleBaseDefs checkpoint");

    let mut cache = BaseExportCheckpointCache::new(DEFAULT_MAX_CHECKPOINT_ENTRIES)
        .expect("create bounded checkpoint cache");
    let ckpt_key = cache.insert(
        BaseClosureProfile::from_closure_id(pinned_nbd.closure_id()),
        checkpoint,
    );
    assert_eq!(cache.profile_of(&ckpt_key), Some(BaseClosureProfile::NobleBaseDefs));

    // 4. Live hardened sandbox + BaseExportCheckpointCache multi-candidate reuse benchmark +
    // ALL THREE independent kernels on NobleReflectiveCertDemo.lean!
    let artifact_blake3 = *blake3::hash(&ARX_CODE_BYTES).as_bytes();
    let expected_ast = expected_arx_theorem_ast();
    let mut demo_roots: Vec<&str> = NOBLE_BASE_DEFS_EXPORT_ROOTS.to_vec();
    demo_roots.extend_from_slice(&[
        DEMO_THM_NAME,
        DEMO_CODE_DEF,
        DEMO_TRACE_DEF,
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ]);

    let mut primary_raw_export = Vec::new();
    let mut primary_binding_opt = None;
    let mut total_delta_us: u128 = 0;
    let mut total_full_us: u128 = 0;

    for (idx, tag) in ["cand-a", "cand-b", "cand-c"].iter().enumerate() {
        let binding = make_arx_binding(tag, &demo_src_base, artifact_blake3);
        let full_src = format!("{demo_src_base}{}", render_binding_defs(&binding));

        let t_e2e = Instant::now();
        let cand_export = elaborate_and_export_in_sandbox_sealed(
            &policy,
            &toolchain,
            "NobleReflectiveCertDemo",
            &full_src,
            &demo_roots,
            Some(&stage_tmp.0),
        )
        .expect("sandbox elaborate + export NobleReflectiveCertDemo");

        let t_delta = Instant::now();
        let clock_us = || u64::try_from(t_delta.elapsed().as_micros()).unwrap_or(0);
        let delta_audit = cache
            .verify_candidate_export_file_with_clock(
                cand_export.sealed_export(),
                &binding,
                &expected_ast,
                &pinned_nbd,
                OptionBStatementAuthority::LegacyCallerSupplied,
                &clock_us,
            )
            .expect("cached delta audit MUST pass");
        let delta_us = t_delta.elapsed().as_micros();
        total_delta_us += delta_us;

        let t_full = Instant::now();
        let full_verified = verify_option_b_export_file(
            cand_export.sealed_export(),
            &binding,
            &expected_ast,
            &pinned_nbd,
        )
        .expect("full audit MUST pass");
        let full_us = t_full.elapsed().as_micros();
        total_full_us += full_us;
        assert_eq!(delta_audit.verified(), &full_verified, "cached delta audit MUST match full audit bit-for-bit");

        if idx == 0 {
            let t_replay = Instant::now();
            let verdict = replay_option_b_export_triple_kernel(delta_audit.verified(), &toolchain, 60_000)
                .expect("live triple-kernel replay MUST pass");
            let first_replay_ms = t_replay.elapsed().as_millis();
            let first_e2e_ms = t_e2e.elapsed().as_millis().saturating_sub(full_us / 1000);

            // Mint SP 800-208 LMS-bound ReleaseReceipt and verify parity with public `certify_option_b`.
            let signer = TestLmsSigner::from_seed([0x42u8; 16], [0x99u8; 32]);
            let pubkey = signer.public_key();
            let manifest_untrusted = sign_manifest(
                &signer,
                0,
                (binding.spec_id, binding.contract_id, binding.abi_id),
                pinned_nbd.closure_blake3(),
                delta_audit.verified().target_theorem_ast_blake3(),
            );
            let verified_manifest =
                verify_spec_profile_manifest(&manifest_untrusted, &pubkey, &[]).expect("verify LMS manifest");
            let receipt_fast = ReleaseChecker::new(toolchain.clone(), 60_000, None)
                .certify_verified_option_b(delta_audit.verified(), &verdict, &verified_manifest)
                .expect("mint LMS-bound ReleaseReceipt");
            assert_eq!(receipt_fast.schema(), RELEASE_RECEIPT_SCHEMA);
            assert_eq!(receipt_fast.trust_model(), RELEASE_TRUST_MODEL);
            assert_eq!(receipt_fast.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);

            let receipt_public = certify_option_b(
                toolchain.clone(),
                60_000,
                OptionBCertifyRequest {
                    sandbox_policy: &policy,
                    module_name: "NobleReflectiveCertDemo",
                    untrusted_lean_source: &full_src,
                    export_roots: &demo_roots,
                    staged_base_olean_dir: Some(&stage_tmp.0),
                    binding: &binding,
                    expected_theorem_ast: &expected_ast,
                    pinned_base: &pinned_nbd,
                    untrusted_manifest: &manifest_untrusted,
                    pinned_lms_pubkey: &pubkey,
                    admitted_sw_imports: &[],
                },
            )
            .expect("public certify_option_b on NobleReflectiveCertDemo MUST pass");
            assert_eq!(receipt_public.receipt_blake3(), receipt_fast.receipt_blake3());

            // Revalidate receipt against pinned 4.35 policy.
            let rjson = serde_json::to_string(&receipt_public).expect("serialize receipt");
            let untrusted_r: UntrustedReceipt = serde_json::from_str(&rjson).expect("parse receipt");
            let reval = untrusted_r
                .revalidate_against(
                    &ReleasePolicy::pinned_435(),
                    artifact_blake3,
                    decode_hex32(receipt_public.claim_id()),
                )
                .expect("revalidate ReleaseReceipt");
            assert_eq!(reval.receipt_blake3(), receipt_public.receipt_blake3());

            let primary_receipt_b3 = receipt_public.receipt_blake3().to_string();
            primary_raw_export =
                fs::read(cand_export.sealed_export().path_verified().expect("sealed path"))
                    .expect("read sealed export");
            println!(
                "[W21-REFL-OPTB PASS] replay_ms={first_replay_ms} fast_e2e_ms={first_e2e_ms} \
                 base_decls={} delta_decls={} total_decls={} con_ron_decls={} receipt_blake3={primary_receipt_b3}",
                delta_audit.base_decl_count(),
                delta_audit.delta_decl_count(),
                delta_audit.verified().dag_decl_count(),
                receipt_public.con_ron_declarations_checked(),
            );
            assert!(
                first_replay_ms < 3_000,
                "live triple-kernel Option B replay of NobleReflectiveCertDemo must be < 3s, got {first_replay_ms}ms"
            );
            primary_binding_opt = Some(binding);
        }
    }

    let stats_after_hits = cache.stats();
    assert_eq!(stats_after_hits.hits, 3);
    assert_eq!(stats_after_hits.misses, 0);
    println!(
        "[W21-CACHE-REUSE] hits={} misses={} total_delta_us={total_delta_us} total_full_us={total_full_us} speedup={:.2}x",
        stats_after_hits.hits,
        stats_after_hits.misses,
        (total_full_us as f64) / (total_delta_us.max(1) as f64),
    );

    // 5. Fail-closed negative controls!
    let primary_binding = primary_binding_opt.expect("primary binding set");

    // N1: 1-bit flip in base prefix -> E_OPTB_DELTA_PREFIX_MISMATCH
    let mut bad_prefix = primary_raw_export.clone();
    bad_prefix[128] ^= 0x01;
    let err_n1 = cache
        .verify_candidate_export_bytes(&bad_prefix, &primary_binding, &expected_ast, &pinned_nbd)
        .expect_err("1-bit prefix tamper MUST fail closed");
    assert_eq!(err_n1.code, E_OPTB_DELTA_PREFIX_MISMATCH);

    // N2: Forbidden axiom injected in delta slice -> BOTH cache and full audit reject E_OPTB_FORBIDDEN_AXIOM
    let mut evil_delta = primary_raw_export.clone();
    evil_delta.extend_from_slice(
        b"{\"in\":9999999,\"str\":{\"pre\":0,\"str\":\"evilReflAx\"}}\n{\"axiom\":{\"name\":9999999,\"type\":0,\"levelParams\":[]}}\n",
    );
    let err_n2_cache = cache
        .verify_candidate_export_bytes(&evil_delta, &primary_binding, &expected_ast, &pinned_nbd)
        .expect_err("cached delta audit MUST reject forbidden axiom");
    let err_n2_full = verify_option_b_export(&evil_delta, &primary_binding, &expected_ast, &pinned_nbd)
        .expect_err("full audit MUST reject forbidden axiom");
    assert_eq!(err_n2_cache.code, "E_OPTB_FORBIDDEN_AXIOM");
    assert_eq!(err_n2_cache.code, err_n2_full.code);

    // N3: Unregistered closure (`StoreWorld`) lookup -> E_OPTB_DELTA_CLOSURE_MISMATCH
    let sw_closure = OptionBPinnedBaseClosure::compiled_in_store_world();
    let err_n3 = cache
        .verify_candidate_export_bytes(&primary_raw_export, &primary_binding, &expected_ast, &sw_closure)
        .expect_err("unregistered base closure MUST fail closed");
    assert_eq!(err_n3.code, E_OPTB_DELTA_CLOSURE_MISMATCH);

    // N4: 1-bit machine-code tamper in NobleReflectiveCertDemo.lean -> reflective `rfl` MUST fail in sandbox!
    let tampered_src = format!(
        "{}{}",
        demo_src_base.replacen("0x48, 0x01, 0xf7", "0x48, 0x00, 0xf7", 1),
        render_binding_defs(&primary_binding)
    );
    let err_n4 = elaborate_and_export_in_sandbox_sealed(
        &policy,
        &toolchain,
        "NobleReflectiveCertDemo",
        &tampered_src,
        &demo_roots,
        Some(&stage_tmp.0),
    )
    .expect_err("1-bit machine-code tamper MUST fail reflective checkExecCert rfl in sandbox");
    assert!(!err_n4.code.is_empty());
    println!(
        "[W21-NEG-CONTROLS PASS] N1={} N2={} N3={} N4={} cache_stats={:?}",
        err_n1.code,
        err_n2_cache.code,
        err_n3.code,
        err_n4.code,
        cache.stats(),
    );
}
