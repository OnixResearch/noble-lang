#![forbid(unsafe_code)]
//! Wave 18 Track 2: Sub-5s Fast Delta Option B Proof Replay & `NobleBaseDefs` Minimal Export Benchmark.
//!
//! Exercises and benchmarks all four Wave 18 Track 2 speedups LIVE on pinned Lean 4.35 + `bwrap` +
//! `prlimit` + cBPF seccomp + triple independent kernels (`nanoda_bin` 8 MiB + `con-ron --verified` +
//! `leanchecker-paranoid --fresh --from-export`):
//! - Speedup A: Zero-copy `0o400` hardlinked `VerifiedBaseOleanStage` with parallel single-read BLAKE3.
//! - Speedup B: Multi-thread `con-ron --verified --jobs=N` (`N ∈ {1, 4, 8}`) with 100% verdict parity
//!   across both positive and tampered-export negative controls.
//! - Speedup C: Merkle-sealed `VerifiedBaseExportCheckpoint` prefix BLAKE3 authentication + delta-only
//!   `OptionBExportDag` parsing/auditing with bit-for-bit parity against full `verify_option_b_export_file`
//!   and fail-closed tampered-prefix / tampered-delta / mismatched-closure negative controls.
//! - Speedup D: `NobleBaseDefs`-anchored minimal-closure Option B certification of
//!   `NobleOptionBDeltaDemo.lean` (`< 5s` end-to-end live triple-kernel replay -> LMS-bound `ReleaseReceipt`).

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
use noble_pcc::release::option_b_sandbox::{
    elaborate_and_export_in_sandbox_sealed, replay_option_b_export_triple_kernel,
    replay_option_b_export_triple_kernel_with_jobs, verify_option_b_export,
    verify_option_b_export_file, ConRonJobs, OptionBExpectedDef, OptionBExpectedDefValue,
    OptionBExprAst, OptionBPinnedBaseClosure, OptionBSandboxPolicy, OptionBStatementAuthority,
    OptionBTargetBinding, OPTB_BINDING_DEF_ABI_ID, OPTB_BINDING_DEF_ARTIFACT,
    OPTB_BINDING_DEF_CANDIDATE_SSA, OPTB_BINDING_DEF_CONTRACT_ID, OPTB_BINDING_DEF_SPEC_ID,
};
use noble_pcc::release::spec_manifest::{
    compute_spec_profile_manifest_blake3, verify_spec_profile_manifest, HardeningPolicy,
    SpecProfileIdentityInput, UntrustedSpecProfileManifest, SPEC_PROFILE_MANIFEST_SCHEMA,
};
use noble_pcc::release::{
    certify_option_b, BaseOleanCachePolicy, BaseOleanClosure, BaseOleanStageMode,
    OptionBCertifyRequest, PinnedToolchain, ReleaseChecker, ReleasePolicy, UntrustedReceipt,
    VerifiedBaseExportCheckpoint, VerifiedBaseOleanStage, E_OPTB_DELTA_CLOSURE_MISMATCH,
    E_OPTB_DELTA_PREFIX_MISMATCH, RELEASE_NANODA_STACK_BYTES, RELEASE_RECEIPT_SCHEMA,
    RELEASE_TRUST_MODEL,
};

const DEMO_CODE_BYTES: [u8; 10] = [0x48, 0x8b, 0x07, 0x48, 0x01, 0xf0, 0x48, 0x89, 0x07, 0xc3];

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

const DEMO_THM_NAME: &str = "NobleOptionBDeltaDemo.demo_store_world_functional_frame_and_ct";
const DEMO_CODE_DEF: &str = "NobleOptionBDeltaDemo.demoBumpCodeBytes";
const DEMO_PROG_DEF: &str = "NobleOptionBDeltaDemo.demoBumpProg";
const DEMO_TRACE_DEF: &str = "NobleOptionBDeltaDemo.demoBumpTrace";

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

struct TestLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl TestLmsSigner {
    fn derive_ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 1 + 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 1 + 32];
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
        let mut buf = [0u8; 16 + 4 + 2 + LMOTS_P * 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&LMS_D_PBLC);
        for (idx, z) in zs.iter().enumerate() {
            buf[22 + idx * 32..22 + (idx + 1) * 32].copy_from_slice(z);
        }
        shake256_32(&buf)
    }

    fn leaf_hash(tree_i: &[u8; 16], q: u32, kc: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
        buf[20..22].copy_from_slice(&LMS_D_LEAF);
        buf[22..54].copy_from_slice(kc);
        shake256_32(&buf)
    }

    fn internal_hash(tree_i: &[u8; 16], r: u32, left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 64];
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

fn bv64_lit(v: u64) -> OptionBExprAst {
    OptionBExprAst::app_chain(c("BitVec.ofNat"), vec![nat_lit(64), nat_lit(v)])
}

fn ast_list(elem_ty: &OptionBExprAst, elems: Vec<OptionBExprAst>) -> OptionBExprAst {
    let mut acc = OptionBExprAst::app(c("List.nil"), elem_ty.clone());
    for elem in elems.into_iter().rev() {
        acc = OptionBExprAst::app_chain(c("List.cons"), vec![elem_ty.clone(), elem, acc]);
    }
    acc
}

fn expected_demo_prog_ast() -> OptionBExprAst {
    let set_c = OptionBExprAst::app_chain(
        c("NobleBaseDefs.StoreWorldStmt.setConst"),
        vec![nat_lit(4), bv64_lit(0)],
    );
    let load_u64 = OptionBExprAst::app_chain(
        c("NobleBaseDefs.StoreWorldStmt.load"),
        vec![
            c("NobleBaseDefs.MemRegionClass.ram"),
            c("NobleBaseDefs.LoadWidth.u64"),
            nat_lit(5),
            nat_lit(0),
            nat_lit(4),
        ],
    );
    let add_op = OptionBExprAst::app_chain(
        c("NobleBaseDefs.StoreWorldStmt.binOp"),
        vec![c("NobleBaseDefs.ScalarBinOp.add"), nat_lit(6), nat_lit(5), nat_lit(1)],
    );
    let store_u64 = OptionBExprAst::app_chain(
        c("NobleBaseDefs.StoreWorldStmt.store"),
        vec![
            c("NobleBaseDefs.MemRegionClass.ram"),
            c("NobleBaseDefs.StoreWidth.u64"),
            nat_lit(0),
            nat_lit(4),
            nat_lit(6),
        ],
    );
    let p3 = OptionBExprAst::app_chain(c("NobleBaseDefs.StoreWorldStmt.pair"), vec![add_op, store_u64]);
    let p2 = OptionBExprAst::app_chain(c("NobleBaseDefs.StoreWorldStmt.pair"), vec![load_u64, p3]);
    let body = OptionBExprAst::app_chain(c("NobleBaseDefs.StoreWorldStmt.pair"), vec![set_c, p2]);
    OptionBExprAst::app_chain(
        c("NobleBaseDefs.StoreWorldProg.mk"),
        vec![nat_lit(7), nat_lit(64), body, nat_lit(6), c("Bool.true")],
    )
}

fn expected_demo_trace_ast() -> OptionBExprAst {
    let ev = c("NobleBaseDefs.CtLeakEvent");
    let fetch = |pc: u64| OptionBExprAst::app(c("NobleBaseDefs.CtLeakEvent.fetchPc"), nat_lit(pc));
    let events = ast_list(
        &ev,
        vec![
            fetch(0),
            OptionBExprAst::app_chain(c("NobleBaseDefs.CtLeakEvent.memLoad"), vec![OptionBExprAst::BVar(0), nat_lit(8)]),
            fetch(3),
            fetch(6),
            OptionBExprAst::app_chain(c("NobleBaseDefs.CtLeakEvent.memStore"), vec![OptionBExprAst::BVar(0), nat_lit(8)]),
            fetch(9),
        ],
    );
    OptionBExprAst::Lam { ty: Box::new(bv64_ty()), body: Box::new(events) }
}

fn expected_demo_theorem_ast() -> OptionBExprAst {
    let bv64 = bv64_ty();
    let mem = c("NobleBaseDefs.Mem");
    let eval_call = OptionBExprAst::app_chain(
        c("NobleBaseDefs.evalStoreWorldProg"),
        vec![
            c(DEMO_PROG_DEF),
            OptionBExprAst::app(c("List.nil"), c("NobleBaseDefs.LinkEntry")),
            OptionBExprAst::BVar(4),
            OptionBExprAst::BVar(3),
            OptionBExprAst::BVar(2),
            OptionBExprAst::BVar(1),
            OptionBExprAst::BVar(0),
        ],
    );
    let ret_val = OptionBExprAst::app_chain(c("Prod.fst"), vec![bv64.clone(), mem.clone(), eval_call.clone()]);
    let rhs_add = OptionBExprAst::app_chain(
        c("HAdd.hAdd"),
        vec![
            bv64.clone(),
            bv64.clone(),
            bv64.clone(),
            OptionBExprAst::app_chain(
                c("instHAdd"),
                vec![bv64.clone(), OptionBExprAst::app(c("BitVec.instAdd"), nat_lit(64))],
            ),
            OptionBExprAst::app_chain(c("NobleBaseDefs.readU64"), vec![OptionBExprAst::BVar(0), OptionBExprAst::BVar(4)]),
            OptionBExprAst::BVar(3),
        ],
    );
    let c1_eq = OptionBExprAst::app_chain(c("Eq"), vec![bv64.clone(), ret_val, rhs_add]);
    let final_mem = OptionBExprAst::app_chain(c("Prod.snd"), vec![bv64.clone(), mem.clone(), eval_call]);
    let range_pair = OptionBExprAst::app_chain(
        c("Prod.mk"),
        vec![bv64.clone(), bv64.clone(), OptionBExprAst::BVar(4), bv64_lit(8)],
    );
    let ranges = ast_list(&c("NobleBaseDefs.MemRange"), vec![range_pair]);
    let c2_frame = OptionBExprAst::app_chain(
        c("NobleBaseDefs.memFramePreserved"),
        vec![OptionBExprAst::BVar(0), final_mem, ranges],
    );
    let inner = OptionBExprAst::app_chain(c("And"), vec![c1_eq, c2_frame]);
    let mut part1 = OptionBExprAst::ForallE { ty: Box::new(mem), body: Box::new(inner) };
    for _ in 0..4 {
        part1 = OptionBExprAst::ForallE { ty: Box::new(bv64.clone()), body: Box::new(part1) };
    }

    let prod_bv = OptionBExprAst::app_chain(c("Prod"), vec![bv64.clone(), bv64.clone()]);
    let fst_bv = |v: u64| OptionBExprAst::app_chain(c("Prod.fst"), vec![bv64.clone(), bv64.clone(), OptionBExprAst::BVar(v)]);
    let pub_eq = OptionBExprAst::Lam {
        ty: Box::new(prod_bv.clone()),
        body: Box::new(OptionBExprAst::Lam {
            ty: Box::new(prod_bv.clone()),
            body: Box::new(OptionBExprAst::app_chain(c("Eq"), vec![bv64.clone(), fst_bv(1), fst_bv(0)])),
        }),
    };
    let trace_of = OptionBExprAst::Lam {
        ty: Box::new(prod_bv.clone()),
        body: Box::new(OptionBExprAst::app_chain(
            c("Option.some"),
            vec![c("NobleBaseDefs.CtTrace"), OptionBExprAst::app(c(DEMO_TRACE_DEF), fst_bv(0))],
        )),
    };
    let part2 = OptionBExprAst::app_chain(c("NobleBaseDefs.CtSecretIndependent"), vec![prod_bv, pub_eq, trace_of]);
    let part3 = OptionBExprAst::app_chain(
        c("Eq"),
        vec![
            c("Nat"),
            OptionBExprAst::app_chain(c("List.length"), vec![c("UInt8"), c(DEMO_CODE_DEF)]),
            nat_lit(10),
        ],
    );
    OptionBExprAst::app_chain(
        c("And"),
        vec![part1, OptionBExprAst::app_chain(c("And"), vec![part2, part3])],
    )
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

#[test]
fn live_wave18_fast_delta_option_b_bench_and_negative_controls() {
    let lean_bin = Path::new(DEFAULT_LEAN_BIN);
    if !lean_bin.exists() || !Path::new("/run/current-system/sw/bin/bwrap").exists() {
        eprintln!("[W18-BENCH] pinned Lean 4.35 or bwrap unavailable; skipping live bench");
        return;
    }

    // Verify ConRonJobs bounds enforcement (0 and 9 must fail closed!).
    assert_eq!(ConRonJobs::new(0).expect_err("jobs=0 must fail").code, "E_OPTB_INVALID_POLICY");
    assert_eq!(ConRonJobs::new(9).expect_err("jobs=9 must fail").code, "E_OPTB_INVALID_POLICY");
    let auto_jobs = ConRonJobs::auto_safe();
    assert!((ConRonJobs::MIN..=ConRonJobs::MAX).contains(&auto_jobs.get()));

    let toolchain = PinnedToolchain::verify(lean_bin, &LeanTrustOptions::default())
        .expect("verify pinned Lean 4.35 triple-kernel toolchain");
    let proof_dir = repo_root().join("verification/gpu-lower/proofs");
    let cache = cache_root();
    let policy = OptionBSandboxPolicy::default_hardened().expect("default hardened policy");

    // 1. Speedup A: Zero-copy VerifiedBaseOleanStage on NobleBaseDefs & StoreWorld.
    let _warm_nbd = VerifiedBaseOleanStage::load_or_build(
        &toolchain, &proof_dir, BaseOleanClosure::NobleBaseDefs, BaseOleanCachePolicy::CustomCacheRoot(cache.clone()),
    ).expect("ensure NobleBaseDefs cached");
    let t_nbd_stage = Instant::now();
    let staged_nbd = VerifiedBaseOleanStage::load_or_build(
        &toolchain, &proof_dir, BaseOleanClosure::NobleBaseDefs, BaseOleanCachePolicy::CustomCacheRoot(cache.clone()),
    ).expect("warm load NobleBaseDefs");
    let nbd_stage_ms = t_nbd_stage.elapsed().as_millis();
    assert_eq!(staged_nbd.stage_mode(), BaseOleanStageMode::ZeroCopyHardlinked);
    assert!(nbd_stage_ms < 500, "warm NobleBaseDefs zero-copy staging must be < 500ms, got {nbd_stage_ms}ms");

    let _warm_sw = VerifiedBaseOleanStage::load_or_build(
        &toolchain, &proof_dir, BaseOleanClosure::StoreWorld, BaseOleanCachePolicy::CustomCacheRoot(cache.clone()),
    ).expect("ensure StoreWorld v2 cached");
    let t_sw_stage = Instant::now();
    let staged_sw = VerifiedBaseOleanStage::load_or_build(
        &toolchain, &proof_dir, BaseOleanClosure::StoreWorld, BaseOleanCachePolicy::CustomCacheRoot(cache.clone()),
    ).expect("warm load StoreWorld");
    let sw_stage_ms = t_sw_stage.elapsed().as_millis();
    assert_eq!(staged_sw.stage_mode(), BaseOleanStageMode::ZeroCopyHardlinked);
    assert!(sw_stage_ms < 500, "warm StoreWorld (258 MB) zero-copy staging must be < 500ms, got {sw_stage_ms}ms");
    drop(staged_sw);
    println!(
        "[W18-SPEEDUP-A] NobleBaseDefs_stage_ms={nbd_stage_ms} StoreWorld_258MB_stage_ms={sw_stage_ms} mode={:?}",
        staged_nbd.stage_mode(),
    );

    // 2. Speedup C: Build triple-kernel-verified NobleBaseDefs base-export prefix checkpoint!
    let pinned_nbd = OptionBPinnedBaseClosure::compiled_in_noble_base_defs();
    let base_anchor_src = "import NobleBaseDefs\n";
    let t_ckpt = Instant::now();
    let base_export = elaborate_and_export_in_sandbox_sealed(
        &policy, &toolchain, "NobleBaseDefsAnchor", base_anchor_src, NOBLE_BASE_DEFS_EXPORT_ROOTS, Some(staged_nbd.path()),
    ).expect("export NobleBaseDefs base prefix");
    let checkpoint = VerifiedBaseExportCheckpoint::build_and_verify_base(
        base_export.sealed_export(), &pinned_nbd, &toolchain, 60_000, auto_jobs,
    ).expect("build triple-kernel-verified NobleBaseDefs base checkpoint");
    let ckpt_build_ms = t_ckpt.elapsed().as_millis();
    println!(
        "[W18-CHECKPOINT-BUILD] base_decls={} base_top_level={} prefix_bytes={} prefix_blake3={} build_ms={ckpt_build_ms}",
        checkpoint.base_decl_count(),
        checkpoint.base_top_level_decl_count(),
        checkpoint.prefix_byte_len(),
        encode_hex(&checkpoint.prefix_blake3()),
    );

    // 3. Speedup D: Real non-trivial NobleBaseDefs-anchored Option B proof + live triple-kernel replay!
    let artifact_blake3 = *blake3::hash(&DEMO_CODE_BYTES).as_bytes();
    let demo_src_base = fs::read_to_string(proof_dir.join("NobleOptionBDeltaDemo.lean"))
        .expect("read NobleOptionBDeltaDemo.lean");
    let binding = OptionBTargetBinding {
        spec_id: *blake3::hash(b"noble-spec/v1:w18-delta-demo-bump").as_bytes(),
        contract_id: *blake3::hash(b"noble-contract/v1:w18-delta-demo-bump").as_bytes(),
        abi_id: *blake3::hash(b"noble-abi/v1:x86_64-sysv-demo-bump-10b").as_bytes(),
        candidate_ssa_blake3: *blake3::hash(demo_src_base.as_bytes()).as_bytes(),
        artifact_blake3,
        theorem_name: DEMO_THM_NAME.to_string(),
        expected_defs: vec![
            OptionBExpectedDef {
                name: DEMO_CODE_DEF.to_string(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: false,
                    expected_blake3: artifact_blake3,
                    expected_len: DEMO_CODE_BYTES.len(),
                },
            },
            OptionBExpectedDef {
                name: DEMO_PROG_DEF.to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(expected_demo_prog_ast()),
            },
            OptionBExpectedDef {
                name: DEMO_TRACE_DEF.to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(expected_demo_trace_ast()),
            },
        ],
    };
    let expected_ast = expected_demo_theorem_ast();
    let full_demo_src = format!("{demo_src_base}{}", render_binding_defs(&binding));

    let mut demo_roots: Vec<&str> = NOBLE_BASE_DEFS_EXPORT_ROOTS.to_vec();
    demo_roots.extend_from_slice(&[
        DEMO_THM_NAME,
        DEMO_CODE_DEF,
        DEMO_PROG_DEF,
        DEMO_TRACE_DEF,
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ]);

    let t_e2e_fast = Instant::now();
    let t_sandbox = Instant::now();
    let cand_export = elaborate_and_export_in_sandbox_sealed(
        &policy, &toolchain, "NobleOptionBDeltaDemo", &full_demo_src, &demo_roots, Some(staged_nbd.path()),
    ).expect("sandbox elaborate + export NobleOptionBDeltaDemo");
    let sandbox_ms = t_sandbox.elapsed().as_millis();

    // Parity check: checkpoint delta audit MUST match full audit bit-for-bit!
    let t_delta = Instant::now();
    let clock_us = || u64::try_from(t_delta.elapsed().as_micros()).unwrap_or(0);
    let delta_audit = checkpoint
        .verify_candidate_export_file_with_clock(
            cand_export.sealed_export(),
            &binding,
            &expected_ast,
            &pinned_nbd,
            OptionBStatementAuthority::LegacyCallerSupplied,
            &clock_us,
        )
        .expect("checkpoint delta audit MUST pass");
    let delta_total_us = t_delta.elapsed().as_micros();

    let t_full_audit = Instant::now();
    let full_verified = verify_option_b_export_file(
        cand_export.sealed_export(), &binding, &expected_ast, &pinned_nbd,
    ).expect("full audit MUST pass");
    let full_audit_us = t_full_audit.elapsed().as_micros();

    assert_eq!(delta_audit.verified(), &full_verified, "delta audit MUST match full audit bit-for-bit");
    assert_eq!(delta_audit.base_decl_count(), checkpoint.base_decl_count());
    assert!(delta_audit.delta_decl_count() > 0);
    println!(
        "[W18-SPEEDUP-C] base_decls={} delta_decls={} prefix_bytes={} delta_bytes={} \
         prefix_auth_us={} delta_audit_us={} delta_total_us={delta_total_us} full_audit_us={full_audit_us} \
         speedup={:.2}x prefix_blake3={} delta_blake3={}",
        delta_audit.base_decl_count(),
        delta_audit.delta_decl_count(),
        delta_audit.prefix_byte_len(),
        delta_audit.delta_byte_len(),
        delta_audit.prefix_auth_us(),
        delta_audit.delta_audit_us(),
        (full_audit_us as f64) / (delta_total_us.max(1) as f64),
        encode_hex(&delta_audit.prefix_blake3()),
        encode_hex(&delta_audit.delta_blake3()),
    );

    // 4. Speedup B: Replay through ALL 3 kernels with con-ron --verified --jobs={1,4,8} & assert parity!
    let t_replay_auto = Instant::now();
    let verdict_auto = replay_option_b_export_triple_kernel(delta_audit.verified(), &toolchain, 60_000)
        .expect("live parallel triple-kernel replay MUST pass");
    let replay_auto_ms = t_replay_auto.elapsed().as_millis();
    let fast_e2e_ms = t_e2e_fast.elapsed().as_millis() - (full_audit_us / 1000);

    let signer = TestLmsSigner::from_seed([0x7Au8; 16], [0x3Cu8; 32]);
    let pubkey = signer.public_key();
    let manifest_untrusted = sign_manifest(
        &signer,
        0,
        (binding.spec_id, binding.contract_id, binding.abi_id),
        pinned_nbd.closure_blake3(),
        delta_audit.verified().target_theorem_ast_blake3(),
    );
    let verified_manifest = verify_spec_profile_manifest(&manifest_untrusted, &pubkey, &[])
        .expect("verify LMS manifest");
    let receipt_fast = ReleaseChecker::new(toolchain.clone(), 60_000, None)
        .certify_verified_option_b(delta_audit.verified(), &verdict_auto, &verified_manifest)
        .expect("mint ReleaseReceipt via fast delta pipeline");
    assert_eq!(receipt_fast.schema(), RELEASE_RECEIPT_SCHEMA);
    assert_eq!(receipt_fast.trust_model(), RELEASE_TRUST_MODEL);
    assert_eq!(receipt_fast.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);

    // Also run public `certify_option_b` end-to-end and verify IDENTICAL receipt_blake3!
    let t_public = Instant::now();
    let receipt_public = certify_option_b(
        toolchain.clone(),
        60_000,
        OptionBCertifyRequest {
            sandbox_policy: &policy,
            module_name: "NobleOptionBDeltaDemo",
            untrusted_lean_source: &full_demo_src,
            export_roots: &demo_roots,
            staged_base_olean_dir: Some(staged_nbd.path()),
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_nbd,
            untrusted_manifest: &manifest_untrusted,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
    ).expect("live public certify_option_b on NobleBaseDefs MUST pass");
    let public_e2e_ms = t_public.elapsed().as_millis();
    assert_eq!(
        receipt_public.receipt_blake3(),
        receipt_fast.receipt_blake3(),
        "fast delta checkpoint path and public certify_option_b MUST mint identical receipt_blake3"
    );

    // Revalidate minted ReleaseReceipt via ReleasePolicy::pinned_435().
    let rjson = serde_json::to_string(&receipt_public).expect("serialize receipt");
    let untrusted_r: UntrustedReceipt = serde_json::from_str(&rjson).expect("parse receipt");
    let reval = untrusted_r
        .revalidate_against(&ReleasePolicy::pinned_435(), artifact_blake3, decode_hex32(receipt_public.claim_id()))
        .expect("revalidate ReleaseReceipt");
    assert_eq!(reval.receipt_blake3(), receipt_public.receipt_blake3());

    // Benchmark & verify 100% identical verdict for con-ron --jobs=1, 4, 8!
    let mut job_timings = Vec::new();
    for j in [1u8, 4, 8] {
        let tj = Instant::now();
        let v = replay_option_b_export_triple_kernel_with_jobs(
            delta_audit.verified(), &toolchain, 60_000, ConRonJobs::new(j).expect("valid jobs"),
        ).expect("triple-kernel replay with jobs");
        assert_eq!(v, verdict_auto, "verdict at --jobs={j} MUST match auto_safe verdict identically");
        job_timings.push((j, tj.elapsed().as_millis()));
    }
    println!(
        "[W18-SPEEDUP-B-D PASS] sandbox_ms={sandbox_ms} replay_auto_ms={replay_auto_ms} \
         fast_e2e_ms={fast_e2e_ms} public_certify_ms={public_e2e_ms} \
         jobs_ms={job_timings:?} total_decls={} con_ron_decls={} receipt_blake3={}",
        delta_audit.verified().dag_decl_count(),
        receipt_public.con_ron_declarations_checked(),
        receipt_public.receipt_blake3(),
    );
    assert!(
        fast_e2e_ms < 5_000,
        "NobleBaseDefs-anchored fast delta live triple-kernel Option B replay must be < 5s (got {fast_e2e_ms}ms)"
    );
    assert!(
        public_e2e_ms < 10_000,
        "NobleBaseDefs-anchored public certify_option_b must be < 10s (got {public_e2e_ms}ms)"
    );

    // 5. FAIL-CLOSED NEGATIVE CONTROLS
    // N1: 1-bit flip in base prefix -> E_OPTB_DELTA_PREFIX_MISMATCH
    let raw_cand = fs::read(cand_export.sealed_export().path_verified().expect("sealed path"))
        .expect("read cand export");
    let mut bad_prefix = raw_cand.clone();
    bad_prefix[128] ^= 0x01;
    let bad_prefix_err = verify_tampered_bytes_against_checkpoint(
        &checkpoint, &bad_prefix, &binding, &expected_ast, &pinned_nbd,
    );
    assert_eq!(bad_prefix_err.code, E_OPTB_DELTA_PREFIX_MISMATCH);

    // N2: Truncated prefix -> E_OPTB_DELTA_PREFIX_MISMATCH
    let trunc_len = usize::try_from(checkpoint.prefix_byte_len()).expect("prefix len") - 1;
    let trunc_err = verify_tampered_bytes_against_checkpoint(
        &checkpoint, &raw_cand[..trunc_len], &binding, &expected_ast, &pinned_nbd,
    );
    assert_eq!(trunc_err.code, E_OPTB_DELTA_PREFIX_MISMATCH);

    // N3: Injected forbidden axiom in delta slice -> BOTH checkpoint and full audit reject E_OPTB_FORBIDDEN_AXIOM!
    let mut evil_delta = raw_cand.clone();
    evil_delta.extend_from_slice(
        b"{\"in\":9999999,\"str\":{\"pre\":0,\"str\":\"evilInjectedAx\"}}\n{\"axiom\":{\"name\":9999999,\"type\":0,\"levelParams\":[]}}\n",
    );
    let evil_ckpt_err = verify_tampered_bytes_against_checkpoint(
        &checkpoint, &evil_delta, &binding, &expected_ast, &pinned_nbd,
    );
    let evil_full_err = verify_option_b_export(&evil_delta, &binding, &expected_ast, &pinned_nbd)
        .expect_err("full audit must reject injected axiom");
    assert_eq!(evil_ckpt_err.code, "E_OPTB_FORBIDDEN_AXIOM");
    assert_eq!(evil_ckpt_err.code, evil_full_err.code);

    // N4: Tampered artifact byte in Lean source -> BOTH checkpoint and full audit reject E_OPTB_BINDING_MISMATCH!
    let tampered_src = full_demo_src.replacen("0x48, 0x8b", "0x49, 0x8b", 1);
    let tampered_exp = elaborate_and_export_in_sandbox_sealed(
        &policy, &toolchain, "NobleOptionBDeltaDemo", &tampered_src, &demo_roots, Some(staged_nbd.path()),
    ).expect("tampered byte still elaborates (same length 10)");
    let tamp_ckpt_err = checkpoint
        .verify_candidate_export_file(tampered_exp.sealed_export(), &binding, &expected_ast, &pinned_nbd)
        .expect_err("checkpoint must reject tampered artifact byte");
    let tamp_full_err = verify_option_b_export_file(tampered_exp.sealed_export(), &binding, &expected_ast, &pinned_nbd)
        .expect_err("full audit must reject tampered artifact byte");
    assert_eq!(tamp_ckpt_err.code, "E_OPTB_BINDING_MISMATCH");
    assert_eq!(tamp_ckpt_err.code, tamp_full_err.code);

    // N5: Mismatched OptionBPinnedBaseClosure -> E_OPTB_DELTA_CLOSURE_MISMATCH!
    let sw_closure = OptionBPinnedBaseClosure::compiled_in_store_world();
    let closure_err = checkpoint
        .verify_candidate_export_file(cand_export.sealed_export(), &binding, &expected_ast, &sw_closure)
        .expect_err("mismatched base closure must fail closed");
    assert_eq!(closure_err.code, E_OPTB_DELTA_CLOSURE_MISMATCH);

    // N6: Negative control parity across con-ron --verified --jobs={1,4,8} on an invalid export!
    let tmp_bad = std::env::temp_dir().join(format!("noble-w18-conron-neg-{}.ndjson", std::process::id()));
    // Corrupt last theorem's value expression id to 0 (ill-typed proof term -> kernel rejection).
    let raw_str = String::from_utf8(raw_cand).expect("valid utf8");
    let last_nl = raw_str.trim_end().rfind('\n').expect("multiline export");
    let mut bad_conron = raw_str[..=last_nl].to_string();
    bad_conron.push_str("{\"in\":9999998,\"str\":{\"pre\":0,\"str\":\"badThm\"}}\n");
    bad_conron.push_str("{\"thm\":{\"name\":9999998,\"type\":0,\"value\":0,\"levelParams\":[]}}\n");
    fs::write(&tmp_bad, bad_conron.as_bytes()).expect("write bad con-ron export");
    let mut neg_codes = Vec::new();
    for j in [1u8, 4, 8] {
        let out = Command::new(toolchain.con_ron_bin())
            .args(["--verified", &format!("--jobs={j}")])
            .arg(&tmp_bad)
            .output()
            .expect("spawn con-ron negative control");
        assert!(!out.status.success(), "con-ron --verified --jobs={j} MUST reject ill-typed export");
        neg_codes.push(out.status.code());
    }
    let _ = fs::remove_file(&tmp_bad);
    assert_eq!(neg_codes[0], neg_codes[1], "con-ron negative exit code must match across jobs=1 and jobs=4");
    assert_eq!(neg_codes[0], neg_codes[2], "con-ron negative exit code must match across jobs=1 and jobs=8");
    println!("[W18-NEG-CONTROLS PASS] all 6 fail-closed negative controls verified; con_ron_neg_exits={neg_codes:?}");
}

fn verify_tampered_bytes_against_checkpoint(
    checkpoint: &VerifiedBaseExportCheckpoint,
    bytes: &[u8],
    binding: &OptionBTargetBinding,
    expected_ast: &OptionBExprAst,
    pinned_base: &OptionBPinnedBaseClosure,
) -> noble_pcc::release::ReleaseDenial {
    // Seal raw bytes via a temporary sealed file by writing through a helper reader path?
    // Actually `verify_option_b_export_file` / checkpoint take `&SealedExportFile`; build via
    // a tiny valid sandbox or test helper — wait: `SealedExportFile` is private-constructor,
    // so let's expose a `verify_candidate_export_bytes` method on `VerifiedBaseExportCheckpoint`!
    checkpoint
        .verify_candidate_export_bytes(bytes, binding, expected_ast, pinned_base)
        .expect_err("tampered bytes must fail closed")
}
