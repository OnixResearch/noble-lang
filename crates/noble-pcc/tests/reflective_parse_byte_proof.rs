#![forbid(unsafe_code)]
//! Wave 23 Track 4 (`w23-refl-parse-bytes`, closing F1-5): Live Triple-Kernel Option B
//! Sandboxed Replay & AMD Zen 5 `PROT_NONE` Silicon Parity Test for
//! `verification/gpu-lower/proofs/NobleReflectiveParseByteProof.lean`.
//!
//! Verifies LIVE on pinned Lean 4.35 + `bwrap` + `prlimit` + cBPF seccomp + ALL THREE independent
//! kernels (`nanoda_bin` strict 8 MiB stack, `con-ron --verified`, `leanchecker-paranoid --fresh`):
//! 1. `NobleReflectiveParseByteProof.lean` (zero hand-written decode/step lemmas)
//!    certifying BOTH real branch-free System V AMD64 machine-byte security gates:
//!    - `http1SmugglingGateCodeBytes` (89 B, 28 instrs — RFC 9112 anti-smuggling gate)
//!    - `dnsPtrLoopGateCodeBytes`     (85 B, 26 instrs — RFC 1035 compression-loop gate)
//!
//!    The signed target is the strengthened `parse_gates_option_b_target`: exact
//!    `execMachineBytes` execution, spec return value, AAPCS64/stack facts and equality with the
//!    instruction-derived `http1GateCtTrace`/`dnsGateCtTrace`, plus the instruction-derived
//!    constant-time obligation. Its statement content is frozen by transitive Merkle pins of the
//!    obligation defs in `compiled_in_noble_base_defs()`; the export route is explicitly
//!    `StatementChecked`, never consumer authority.
//! 2. Fail-closed controls: 1-bit opcode tampers, artifact-digest and trace-pin tampering, the
//!    superseded prescribed-trace target, and a target missing the constant-time conjunct.
//! 3. Live AMD Zen 5 `PROT_NONE` + `0xA5A5A5A5DEADBEEF` poisoned-stack parity harness
//!    (`tools/noble-rsi-factory/verify_reflective_parsers.c`, 6,000 live calls, 0 mismatches).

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
    verify_option_b_export_file, OptionBExpectedDef, OptionBExpectedDefValue, OptionBExprAst,
    OptionBPinnedBaseClosure, OptionBSandboxPolicy, OptionBTargetBinding, OPTB_BINDING_DEF_ABI_ID,
    OPTB_BINDING_DEF_ARTIFACT, OPTB_BINDING_DEF_CANDIDATE_SSA, OPTB_BINDING_DEF_CONTRACT_ID,
    OPTB_BINDING_DEF_SPEC_ID,
};
use noble_pcc::release::spec_manifest::{
    compute_spec_profile_manifest_blake3, verify_spec_profile_manifest, HardeningPolicy,
    SpecProfileIdentityInput, UntrustedSpecProfileManifest, SPEC_PROFILE_MANIFEST_SCHEMA,
};
use noble_pcc::release::{
    certify_option_b, BaseOleanCachePolicy, BaseOleanClosure, OptionBCertifyRequest,
    OptionBStatementAuthority, PinnedToolchain, ReleaseChecker, ReleasePolicy, UntrustedReceipt,
    VerificationDepth, VerifiedBaseOleanStage, RELEASE_NANODA_STACK_BYTES, RELEASE_RECEIPT_SCHEMA,
    RELEASE_TRUST_MODEL,
};

const HTTP1_GATE_BYTES: [u8; 89] = [
    0x48, 0x8b, 0x37, 0x48, 0x8b, 0x57, 0x08, 0x48, 0x8b, 0x47, 0x10, 0x48, 0x8b, 0x4f, 0x18,
    0x4c, 0x8b, 0x47, 0x20, 0x49, 0x89, 0xf2, 0x49, 0xc1, 0xea, 0x01, 0x4c, 0x09, 0xd0, 0x4d,
    0x31, 0xc9, 0x49, 0x29, 0xf1, 0x49, 0x09, 0xf1, 0x4d, 0x31, 0xd2, 0x49, 0x29, 0xd2, 0x49,
    0x09, 0xd2, 0x4d, 0x21, 0xd1, 0x49, 0xc1, 0xe9, 0x3f, 0x4c, 0x09, 0xc8, 0x4d, 0x89, 0xc1,
    0x49, 0x29, 0xc9, 0x4d, 0x89, 0xca, 0x49, 0x31, 0xca, 0x4d, 0x89, 0xc3, 0x49, 0x31, 0xcb,
    0x4d, 0x21, 0xda, 0x4d, 0x31, 0xd1, 0x49, 0xc1, 0xe9, 0x3f, 0x4c, 0x09, 0xc8, 0xc3,
];

const DNS_GATE_BYTES: [u8; 85] = [
    0x48, 0x8b, 0x37, 0x48, 0x8b, 0x57, 0x08, 0x48, 0x8b, 0x4f, 0x10, 0x4c, 0x8b, 0x47, 0x18,
    0x4c, 0x8b, 0x4f, 0x20, 0x48, 0x89, 0xf0, 0x48, 0x29, 0xd0, 0x49, 0x89, 0xc2, 0x49, 0x31,
    0xd2, 0x49, 0x89, 0xf3, 0x49, 0x31, 0xd3, 0x4d, 0x21, 0xda, 0x4c, 0x31, 0xd0, 0x48, 0xc1,
    0xe8, 0x3f, 0x48, 0xc1, 0xe9, 0x06, 0x49, 0xc1, 0xe8, 0x08, 0x49, 0xc1, 0xe9, 0x06, 0x4c,
    0x09, 0xc1, 0x4c, 0x09, 0xc9, 0x4d, 0x31, 0xdb, 0x49, 0x29, 0xcb, 0x49, 0x09, 0xcb, 0x49,
    0xc1, 0xeb, 0x3f, 0x49, 0x31, 0xc3, 0x4c, 0x21, 0xd8, 0xc3,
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

const TARGET_THM_NAME: &str = "NobleReflectiveParseByteProof.parse_gates_option_b_target";
const HTTP1_CODE_DEF: &str = "NobleReflectiveParseByteProof.http1SmugglingGateCodeBytes";
const DNS_CODE_DEF: &str = "NobleReflectiveParseByteProof.dnsPtrLoopGateCodeBytes";
const HTTP1_TRACE_DEF: &str = "NobleReflectiveParseByteProof.http1GateCtTrace";
const DNS_TRACE_DEF: &str = "NobleReflectiveParseByteProof.dnsGateCtTrace";
const PARSE_GATE1_EXEC_DEF: &str = "NobleReflectiveParseByteProof.parseGate1ExecObligation";
const PARSE_GATE2_EXEC_DEF: &str = "NobleReflectiveParseByteProof.parseGate2ExecObligation";
const PARSE_GATES_CT_DEF: &str = "NobleReflectiveParseByteProof.parseGatesCtObligation";
const PARSE_GATE1_EXEC_THM: &str = "NobleReflectiveParseByteProof.parse_gate1_exec_obligation";
const PARSE_GATE2_EXEC_THM: &str = "NobleReflectiveParseByteProof.parse_gate2_exec_obligation";
const PARSE_GATES_CT_THM: &str = "NobleReflectiveParseByteProof.parse_gates_ct_obligation";

const PINNED_CLANG_WRAPPER: &str =
    "clang";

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

fn c(name: &str) -> OptionBExprAst {
    OptionBExprAst::Const(name.to_string())
}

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

fn bv64_ty() -> OptionBExprAst {
    OptionBExprAst::app(c("BitVec"), nat_lit(64))
}

fn bv64_of_nat(v: u64) -> OptionBExprAst {
    OptionBExprAst::app_chain(c("BitVec.ofNat"), vec![nat_lit(64), nat_lit(v)])
}

fn bv64_add(lhs: OptionBExprAst, rhs: OptionBExprAst) -> OptionBExprAst {
    let bv64 = bv64_ty();
    OptionBExprAst::app_chain(
        c("HAdd.hAdd"),
        vec![
            bv64.clone(),
            bv64.clone(),
            bv64.clone(),
            OptionBExprAst::app_chain(
                c("instHAdd"),
                vec![bv64, OptionBExprAst::app(c("BitVec.instAdd"), nat_lit(64))],
            ),
            lhs,
            rhs,
        ],
    )
}

fn ast_list(elem_ty: &OptionBExprAst, elems: Vec<OptionBExprAst>) -> OptionBExprAst {
    let mut acc = OptionBExprAst::app(c("List.nil"), elem_ty.clone());
    for elem in elems.into_iter().rev() {
        acc = OptionBExprAst::app_chain(c("List.cons"), vec![elem_ty.clone(), elem, acc]);
    }
    acc
}

const HTTP1_TAIL_PCS: [u64; 23] = [
    19, 22, 26, 29, 32, 35, 38, 41, 44, 47, 50, 54, 57, 60, 63, 66, 69, 72, 75, 78, 81, 85, 88,
];

/// One-bit-shifted last `fetchPc` (84 instead of the real `ret` fetch at 88) used only as a
/// fail-closed negative control on the consumer-pinned instruction trace AST.
const HTTP1_TAIL_PCS_TAMPERED: [u64; 23] = [
    19, 22, 26, 29, 32, 35, 38, 41, 44, 47, 50, 54, 57, 60, 63, 66, 69, 72, 75, 78, 81, 85, 84,
];

const DNS_TAIL_PCS: [u64; 21] = [
    19, 22, 25, 28, 31, 34, 37, 40, 43, 47, 51, 55, 59, 62, 65, 68, 71, 74, 78, 81, 84,
];

fn expected_gate_trace_fn_ast(tail_pcs: &[u64]) -> OptionBExprAst {
    let ev = c("NobleBaseDefs.CtLeakEvent");
    let fetch = |pc: u64| OptionBExprAst::app(c("NobleBaseDefs.CtLeakEvent.fetchPc"), nat_lit(pc));
    let load = |addr: OptionBExprAst| {
        OptionBExprAst::app_chain(c("NobleBaseDefs.CtLeakEvent.memLoad"), vec![addr, nat_lit(8)])
    };
    let mut elems = vec![
        fetch(0),
        load(OptionBExprAst::BVar(0)),
        fetch(3),
        load(bv64_add(OptionBExprAst::BVar(0), bv64_of_nat(8))),
        fetch(7),
        load(bv64_add(OptionBExprAst::BVar(0), bv64_of_nat(16))),
        fetch(11),
        load(bv64_add(OptionBExprAst::BVar(0), bv64_of_nat(24))),
        fetch(15),
        load(bv64_add(OptionBExprAst::BVar(0), bv64_of_nat(32))),
    ];
    for &pc in tail_pcs {
        elems.push(fetch(pc));
    }
    OptionBExprAst::Lam {
        ty: Box::new(bv64_ty()),
        body: Box::new(ast_list(&ev, elems)),
    }
}

/// The superseded weak target: it only asserted independence of two prescribed trace lists and
/// two length facts, and never ran the machine. Kept solely as a fail-closed negative control:
/// the strengthened signed target MUST NOT accept it.
fn old_weak_parse_gates_ast() -> OptionBExprAst {
    let bv64 = bv64_ty();
    let mem_ty = c("NobleBaseDefs.Mem");
    let prod_bv_mem = OptionBExprAst::app_chain(c("Prod"), vec![bv64.clone(), mem_ty.clone()]);
    let fst_bv_mem = |v: u64| {
        OptionBExprAst::app_chain(
            c("Prod.fst"),
            vec![bv64.clone(), mem_ty.clone(), OptionBExprAst::BVar(v)],
        )
    };
    let pub_eq = OptionBExprAst::Lam {
        ty: Box::new(prod_bv_mem.clone()),
        body: Box::new(OptionBExprAst::Lam {
            ty: Box::new(prod_bv_mem.clone()),
            body: Box::new(OptionBExprAst::app_chain(
                c("Eq"),
                vec![bv64.clone(), fst_bv_mem(1), fst_bv_mem(0)],
            )),
        }),
    };
    let ct_for = |trace_def: &str| {
        let trace_fn = OptionBExprAst::Lam {
            ty: Box::new(prod_bv_mem.clone()),
            body: Box::new(OptionBExprAst::app_chain(
                c("Option.some"),
                vec![
                    c("NobleBaseDefs.CtTrace"),
                    OptionBExprAst::app(c(trace_def), fst_bv_mem(0)),
                ],
            )),
        };
        OptionBExprAst::app_chain(
            c("NobleBaseDefs.CtSecretIndependent"),
            vec![prod_bv_mem.clone(), pub_eq.clone(), trace_fn],
        )
    };
    let len_eq = |code_def: &str, len: usize| {
        OptionBExprAst::app_chain(
            c("Eq"),
            vec![
                c("Nat"),
                OptionBExprAst::app_chain(c("List.length"), vec![c("UInt8"), c(code_def)]),
                nat_lit(len as u64),
            ],
        )
    };

    let ct_http1 = ct_for(HTTP1_TRACE_DEF);
    let ct_dns = ct_for(DNS_TRACE_DEF);
    let len_http1 = len_eq(HTTP1_CODE_DEF, HTTP1_GATE_BYTES.len());
    let len_dns = len_eq(DNS_CODE_DEF, DNS_GATE_BYTES.len());

    OptionBExprAst::app_chain(
        c("And"),
        vec![
            ct_http1,
            OptionBExprAst::app_chain(
                c("And"),
                vec![
                    ct_dns,
                    OptionBExprAst::app_chain(c("And"), vec![len_http1, len_dns]),
                ],
            ),
        ],
    )
}

/// Consumer-owned exact Lean 4.35 AST of the strengthened target
/// `NobleReflectiveParseByteProof.parse_gates_option_b_target`:
/// `parseGate1ExecObligation ∧ parseGate2ExecObligation ∧ parseGatesCtObligation ∧
///  http1SmugglingGateCodeBytes.length = 89 ∧ dnsPtrLoopGateCodeBytes.length = 85`
/// (right-associative `And`).
///
/// The three obligation facts are named propositions whose *content* (exact
/// `execMachineBytes` execution, `http1GateCtTrace`/`dnsGateCtTrace` trace equality, spec return
/// value, AAPCS64 preservation, `maxStack ≤ 64`, instruction-derived trace independence) is
/// bound by their frozen transitive Merkle pins in `compiled_in_noble_base_defs()`. A theorem
/// that omits either execution fact, or replaces the instruction-derived trace with a prescribed
/// list, no longer has this type.
fn expected_parse_gates_theorem_ast() -> OptionBExprAst {
    let len_eq = |code_def: &str, len: usize| {
        OptionBExprAst::app_chain(
            c("Eq"),
            vec![
                c("Nat"),
                OptionBExprAst::app_chain(c("List.length"), vec![c("UInt8"), c(code_def)]),
                nat_lit(len as u64),
            ],
        )
    };
    let and = |lhs: OptionBExprAst, rhs: OptionBExprAst| {
        OptionBExprAst::app_chain(c("And"), vec![lhs, rhs])
    };
    let lens = and(
        len_eq(HTTP1_CODE_DEF, HTTP1_GATE_BYTES.len()),
        len_eq(DNS_CODE_DEF, DNS_GATE_BYTES.len()),
    );
    and(
        c(PARSE_GATE1_EXEC_DEF),
        and(
            c(PARSE_GATE2_EXEC_DEF),
            and(c(PARSE_GATES_CT_DEF), lens),
        ),
    )
}

/// Negative-control AST: the execution facts and lengths but the constant-time obligation
/// omitted. The signed target must reject it.
fn no_ct_parse_gates_ast() -> OptionBExprAst {
    let len_eq = |code_def: &str, len: usize| {
        OptionBExprAst::app_chain(
            c("Eq"),
            vec![
                c("Nat"),
                OptionBExprAst::app_chain(c("List.length"), vec![c("UInt8"), c(code_def)]),
                nat_lit(len as u64),
            ],
        )
    };
    let and = |lhs: OptionBExprAst, rhs: OptionBExprAst| {
        OptionBExprAst::app_chain(c("And"), vec![lhs, rhs])
    };
    and(
        c(PARSE_GATE1_EXEC_DEF),
        and(
            c(PARSE_GATE2_EXEC_DEF),
            and(
                len_eq(HTTP1_CODE_DEF, HTTP1_GATE_BYTES.len()),
                len_eq(DNS_CODE_DEF, DNS_GATE_BYTES.len()),
            ),
        ),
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

fn make_parse_gates_binding(
    tag: &str,
    proof_src: &str,
    artifact_blake3: [u8; 32],
) -> OptionBTargetBinding {
    let http1_b3 = *blake3::hash(&HTTP1_GATE_BYTES).as_bytes();
    let dns_b3 = *blake3::hash(&DNS_GATE_BYTES).as_bytes();
    OptionBTargetBinding {
        spec_id: *blake3::hash(format!("noble-spec/v1:w23-refl-parse-{tag}").as_bytes()).as_bytes(),
        contract_id: *blake3::hash(format!("noble-contract/v1:w23-refl-parse-{tag}").as_bytes())
            .as_bytes(),
        abi_id: *blake3::hash(b"noble-abi/v1:x86_64-sysv-parse-gates-89b-85b").as_bytes(),
        candidate_ssa_blake3: *blake3::hash(proof_src.as_bytes()).as_bytes(),
        artifact_blake3,
        theorem_name: TARGET_THM_NAME.to_string(),
        expected_defs: vec![
            OptionBExpectedDef {
                name: HTTP1_CODE_DEF.to_string(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: false,
                    expected_blake3: http1_b3,
                    expected_len: HTTP1_GATE_BYTES.len(),
                },
            },
            OptionBExpectedDef {
                name: DNS_CODE_DEF.to_string(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: false,
                    expected_blake3: dns_b3,
                    expected_len: DNS_GATE_BYTES.len(),
                },
            },
            OptionBExpectedDef {
                name: HTTP1_TRACE_DEF.to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(expected_gate_trace_fn_ast(
                    &HTTP1_TAIL_PCS,
                )),
            },
            OptionBExpectedDef {
                name: DNS_TRACE_DEF.to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(expected_gate_trace_fn_ast(
                    &DNS_TAIL_PCS,
                )),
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
fn live_wave23_reflective_parse_byte_proof_option_b_and_zen5_parity() {
    let lean_bin = Path::new(DEFAULT_LEAN_BIN);
    if !lean_bin.exists() || !Path::new("/run/current-system/sw/bin/bwrap").exists() {
        eprintln!("[W23-REFL-PARSE] pinned Lean 4.35 or bwrap unavailable; skipping live test");
        return;
    }

    let root = repo_root();
    let proof_dir = root.join("verification/gpu-lower/proofs");
    let proof_src_base = fs::read_to_string(proof_dir.join("NobleReflectiveParseByteProof.lean"))
        .expect("read NobleReflectiveParseByteProof.lean");
    let proof_loc = proof_src_base.lines().count();
    // The earlier "< 300 LOC" shape claim belonged to the weak target; the strengthened target
    // adds the execution/trace obligation roots, so only forbidden-token absence is asserted here.
    for forbidden in ["sorry", "admit", "native_decide", "\naxiom "] {
        assert!(
            !proof_src_base.contains(forbidden),
            "NobleReflectiveParseByteProof.lean MUST NOT contain `{forbidden}`"
        );
    }
    println!(
        "[W23-REFL-PARSE LOC] NobleReflectiveParseByteProof.lean={proof_loc} LOC, \
         http1_bytes={}, dns_bytes={}",
        HTTP1_GATE_BYTES.len(),
        DNS_GATE_BYTES.len()
    );

    let toolchain = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), lean_bin.to_str().unwrap(), &LeanTrustOptions::default())
        .expect("verify pinned Lean 4.35 triple-kernel toolchain");
    let policy = OptionBSandboxPolicy::default_hardened(&noble_os_port::StdHostIoPort::new()).expect("default hardened sandbox policy");

    // 1. Stage NobleBaseDefs.olean + compile NobleReflectiveExecCertSem.olean in a private ephemeral dir.
    let staged_nbd = VerifiedBaseOleanStage::load_or_build(&noble_os_port::StdHostIoPort::new(), 
        &toolchain,
        proof_dir.to_str().unwrap(),
        BaseOleanClosure::NobleBaseDefs,
        BaseOleanCachePolicy::CustomCacheRoot(cache_root().to_string_lossy().into_owned()),
    )
    .expect("stage NobleBaseDefs.olean");

    let stage_tmp = TempStageDir(std::env::temp_dir().join(format!(
        "noble-w23-refl-parse-stage-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("time")
            .as_nanos()
    )));
    fs::create_dir_all(&stage_tmp.0).expect("create temp stage dir");
    fs::copy(
        Path::new(staged_nbd.path()).join("NobleBaseDefs.olean"),
        stage_tmp.0.join("NobleBaseDefs.olean"),
    )
    .expect("copy NobleBaseDefs.olean");

    let sem_status = Command::new(toolchain.lean_bin())
        .env("LEAN_PATH", &stage_tmp.0)
        .args(["-R"])
        .arg(&proof_dir)
        .arg("-o")
        .arg(stage_tmp.0.join("NobleReflectiveExecCertSem.olean"))
        .arg(proof_dir.join("NobleReflectiveExecCertSem.lean"))
        .status()
        .expect("compile NobleReflectiveExecCertSem.lean into temp dir");
    assert!(
        sem_status.success(),
        "NobleReflectiveExecCertSem.lean must compile cleanly"
    );

    // 2. Live hardened sandbox + Option B export audit + triple-kernel replay + LMS ReleaseReceipts
    // for BOTH kernels (`http1SmugglingGate` 89 B and `dnsPtrLoopGate` 85 B)!
    let pinned_nbd = OptionBPinnedBaseClosure::compiled_in_noble_base_defs();
    let http1_b3 = *blake3::hash(&HTTP1_GATE_BYTES).as_bytes();
    let dns_b3 = *blake3::hash(&DNS_GATE_BYTES).as_bytes();
    let binding = make_parse_gates_binding("http1-gate", &proof_src_base, http1_b3);
    let expected_ast = expected_parse_gates_theorem_ast();
    let full_src = format!("{proof_src_base}{}", render_binding_defs(&binding));

    let mut export_roots: Vec<&str> = NOBLE_BASE_DEFS_EXPORT_ROOTS.to_vec();
    export_roots.extend_from_slice(&[
        TARGET_THM_NAME,
        HTTP1_CODE_DEF,
        DNS_CODE_DEF,
        HTTP1_TRACE_DEF,
        DNS_TRACE_DEF,
        PARSE_GATE1_EXEC_DEF,
        PARSE_GATE2_EXEC_DEF,
        PARSE_GATES_CT_DEF,
        PARSE_GATE1_EXEC_THM,
        PARSE_GATE2_EXEC_THM,
        PARSE_GATES_CT_THM,
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ]);

    let t_elab = Instant::now();
    let cand_export = elaborate_and_export_in_sandbox_sealed(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "NobleReflectiveParseByteProof",
        &full_src,
        &export_roots,
        Some(stage_tmp.0.to_str().unwrap()),
    )
    .expect("sandbox elaborate + export NobleReflectiveParseByteProof");
    let elab_ms = t_elab.elapsed().as_millis();

    let verified_export = verify_option_b_export_file(&noble_os_port::StdHostIoPort::new(), 
        cand_export.sealed_export(),
        &binding,
        &expected_ast,
        &pinned_nbd,
    )
    .expect("Option B AST + byte-binding audit MUST pass for BOTH HTTP/1.1 & DNS kernels");

    // The signed export is a statement/replay diagnostic, never consumer authority: the exact
    // strengthened proposition was checked, but no translation/spec depth is claimed.
    assert_eq!(
        verified_export.verification_depth(),
        VerificationDepth::StatementChecked,
        "generic Option B export checking MUST stay diagnostics-only (statement_checked)"
    );
    assert_eq!(
        verified_export.statement_authority(),
        OptionBStatementAuthority::LegacyCallerSupplied,
        "generic Option B export checking MUST NOT claim a consumer-generated statement"
    );

    let t_replay = Instant::now();
    let verdict = replay_option_b_export_triple_kernel(&noble_os_port::StdHostIoPort::new(), &verified_export, &toolchain, 60_000)
        .expect("live triple-kernel replay MUST pass");
    let replay_ms = t_replay.elapsed().as_millis();

    let signer = TestLmsSigner::from_seed([0x23u8; 16], [0x77u8; 32]);
    let pubkey = signer.public_key();
    let manifest_untrusted = sign_manifest(
        &signer,
        0,
        (binding.spec_id, binding.contract_id, binding.abi_id),
        pinned_nbd.closure_blake3(),
        verified_export.target_theorem_ast_blake3(),
    );
    let verified_manifest =
        verify_spec_profile_manifest(&manifest_untrusted, &pubkey, &[]).expect("verify LMS manifest");
    let receipt_fast = ReleaseChecker::new(toolchain.clone(), 60_000, None)
        .certify_verified_option_b(&verified_export, &verdict, &verified_manifest)
        .expect("mint LMS-bound ReleaseReceipt for HTTP/1.1 gate");
    assert_eq!(receipt_fast.schema(), RELEASE_RECEIPT_SCHEMA);
    assert_eq!(receipt_fast.trust_model(), RELEASE_TRUST_MODEL);
    assert_eq!(receipt_fast.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert_eq!(
        receipt_fast.verification_depth(),
        VerificationDepth::StatementChecked,
        "the generic export route MUST NOT mint a compilation/spec-depth receipt"
    );
    assert_eq!(
        receipt_fast.statement_authority(),
        Some(OptionBStatementAuthority::LegacyCallerSupplied),
        "the generic export route MUST NOT carry consumer statement authority"
    );

    let receipt_public = certify_option_b(&noble_os_port::StdHostIoPort::new(), 
        toolchain.clone(),
        60_000,
        OptionBCertifyRequest {
            sandbox_policy: &policy,
            module_name: "NobleReflectiveParseByteProof",
            untrusted_lean_source: &full_src,
            export_roots: &export_roots,
            staged_base_olean_dir: Some(stage_tmp.0.to_str().unwrap()),
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_nbd,
            untrusted_manifest: &manifest_untrusted,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
    )
    .expect("public certify_option_b for HTTP/1.1 gate MUST pass");
    assert_eq!(receipt_public.receipt_blake3(), receipt_fast.receipt_blake3());

    let rjson = receipt_public.to_json_string();
    let untrusted_r: UntrustedReceipt = UntrustedReceipt::from_json_str(&rjson).expect("parse receipt");
    let reval = untrusted_r
        .revalidate_against(
            &ReleasePolicy::pinned_435_legacy_compat(),
            http1_b3,
            decode_hex32(receipt_public.claim_id()),
        )
        .expect("revalidate HTTP/1.1 ReleaseReceipt against pinned 4.35 policy");
    assert_eq!(reval.receipt_blake3(), receipt_public.receipt_blake3());

    // Mint & revalidate second SP 800-208 LMS-bound ReleaseReceipt anchored to DNS gate artifact_blake3!
    let dns_binding = make_parse_gates_binding("dns-gate", &proof_src_base, dns_b3);
    let dns_full_src = format!("{proof_src_base}{}", render_binding_defs(&dns_binding));
    let dns_manifest = sign_manifest(
        &signer,
        1,
        (dns_binding.spec_id, dns_binding.contract_id, dns_binding.abi_id),
        pinned_nbd.closure_blake3(),
        verified_export.target_theorem_ast_blake3(),
    );
    let dns_receipt = certify_option_b(&noble_os_port::StdHostIoPort::new(), 
        toolchain.clone(),
        60_000,
        OptionBCertifyRequest {
            sandbox_policy: &policy,
            module_name: "NobleReflectiveParseByteProof",
            untrusted_lean_source: &dns_full_src,
            export_roots: &export_roots,
            staged_base_olean_dir: Some(stage_tmp.0.to_str().unwrap()),
            binding: &dns_binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_nbd,
            untrusted_manifest: &dns_manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
    )
    .expect("public certify_option_b for DNS gate MUST pass");
    let dns_rjson = dns_receipt.to_json_string();
    let dns_untrusted_r: UntrustedReceipt = UntrustedReceipt::from_json_str(&dns_rjson).expect("parse DNS receipt");
    let dns_reval = dns_untrusted_r
        .revalidate_against(
            &ReleasePolicy::pinned_435_legacy_compat(),
            dns_b3,
            decode_hex32(dns_receipt.claim_id()),
        )
        .expect("revalidate DNS ReleaseReceipt against pinned 4.35 policy");
    assert_eq!(dns_reval.receipt_blake3(), dns_receipt.receipt_blake3());

    println!(
        "[W23-REFL-PARSE OPTB PASS] loc={proof_loc} elab_ms={elab_ms} replay_ms={replay_ms} \
         dag_decls={} con_ron_decls={} http1_receipt={} dns_receipt={}",
        verified_export.dag_decl_count(),
        receipt_public.con_ron_declarations_checked(),
        receipt_public.receipt_blake3(),
        dns_receipt.receipt_blake3(),
    );
    assert!(
        replay_ms < 3_000,
        "triple-kernel replay of NobleReflectiveParseByteProof must be < 3s, got {replay_ms}ms"
    );

    // 3. Fail-closed negative controls (1-bit opcode tamper on HTTP/1.1 & DNS + digest mismatch).
    let tampered_http1 = format!(
        "{}{}",
        proof_src_base.replacen(
            "0x48, 0x8b, 0x37, 0x48, 0x8b, 0x57, 0x08, 0x48, 0x8b, 0x47, 0x10",
            "0x48, 0x8a, 0x37, 0x48, 0x8b, 0x57, 0x08, 0x48, 0x8b, 0x47, 0x10",
            1
        ),
        render_binding_defs(&binding)
    );
    let err_http1 = elaborate_and_export_in_sandbox_sealed(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "NobleReflectiveParseByteProof",
        &tampered_http1,
        &export_roots,
        Some(stage_tmp.0.to_str().unwrap()),
    )
    .expect_err("1-bit HTTP/1.1 opcode tamper MUST fail reflective rfl in sandbox");
    assert!(!err_http1.code.is_empty());

    let tampered_dns = format!(
        "{}{}",
        proof_src_base.replacen(
            "0x48, 0x8b, 0x37, 0x48, 0x8b, 0x57, 0x08, 0x48, 0x8b, 0x4f, 0x10",
            "0x48, 0x8a, 0x37, 0x48, 0x8b, 0x57, 0x08, 0x48, 0x8b, 0x4f, 0x10",
            1
        ),
        render_binding_defs(&binding)
    );
    let err_dns = elaborate_and_export_in_sandbox_sealed(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "NobleReflectiveParseByteProof",
        &tampered_dns,
        &export_roots,
        Some(stage_tmp.0.to_str().unwrap()),
    )
    .expect_err("1-bit DNS opcode tamper MUST fail reflective rfl in sandbox");
    assert!(!err_dns.code.is_empty());

    let mut bad_binding = binding.clone();
    bad_binding.expected_defs[0].expected = OptionBExpectedDefValue::ByteListMatchingBlake3 {
        is_chunked_list: false,
        expected_blake3: [0xABu8; 32],
        expected_len: HTTP1_GATE_BYTES.len(),
    };
    let err_b3 = verify_option_b_export_file(&noble_os_port::StdHostIoPort::new(), 
        cand_export.sealed_export(),
        &bad_binding,
        &expected_ast,
        &pinned_nbd,
    )
    .expect_err("wrong HTTP/1.1 machine-byte BLAKE3 MUST fail Option B audit");
    assert!(!err_b3.code.is_empty());

    // The superseded weak target MUST no longer discharge the strengthened claim.
    let err_weak = verify_option_b_export_file(&noble_os_port::StdHostIoPort::new(), 
        cand_export.sealed_export(),
        &binding,
        &old_weak_parse_gates_ast(),
        &pinned_nbd,
    )
    .expect_err("prescribed-trace/length weak target AST MUST be rejected");
    assert_eq!(
        err_weak.code, "E_OPTB_PROPOSITION_MISMATCH",
        "weak target MUST fail as a structural proposition mismatch: {err_weak}"
    );

    // Omitting the instruction-derived constant-time obligation MUST fail.
    let err_no_ct = verify_option_b_export_file(&noble_os_port::StdHostIoPort::new(), 
        cand_export.sealed_export(),
        &binding,
        &no_ct_parse_gates_ast(),
        &pinned_nbd,
    )
    .expect_err("target AST without the constant-time obligation MUST be rejected");
    assert_eq!(err_no_ct.code, "E_OPTB_PROPOSITION_MISMATCH", "err={err_no_ct}");

    // A single falsified `fetchPc` in the consumer-pinned instruction trace MUST fail.
    let mut bad_trace_binding = binding.clone();
    bad_trace_binding.expected_defs[2].expected =
        OptionBExpectedDefValue::ExactDefValueAst(expected_gate_trace_fn_ast(
            &HTTP1_TAIL_PCS_TAMPERED,
        ));
    let err_trace = verify_option_b_export_file(&noble_os_port::StdHostIoPort::new(), 
        cand_export.sealed_export(),
        &bad_trace_binding,
        &expected_ast,
        &pinned_nbd,
    )
    .expect_err("falsified instruction-trace AST MUST fail Option B audit");
    assert_eq!(
        err_trace.code, "E_OPTB_EXPECTED_DEF_VALUE_MISMATCH",
        "trace tamper MUST fail as a pinned-def value mismatch: {err_trace}"
    );

    println!(
        "[W23-REFL-PARSE NEG-CONTROLS PASS] http1_tamper={} dns_tamper={} digest_tamper={} \
         weak_target={} no_ct={} trace_tamper={}",
        err_http1.code, err_dns.code, err_b3.code, err_weak.code, err_no_ct.code, err_trace.code
    );

    // 4. Live AMD Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned-stack silicon parity check!
    let clang_path = Path::new(PINNED_CLANG_WRAPPER);
    assert!(
        clang_path.exists(),
        "pinned clang wrapper must exist at {PINNED_CLANG_WRAPPER}"
    );
    let c_src = root.join("crates/noble-pcc/tests/fixtures/verify_reflective_parsers.c");
    let c_bin = stage_tmp.0.join("verify_reflective_parsers");
    let cc_out = Command::new(clang_path)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(&c_src)
        .arg("-o")
        .arg(&c_bin)
        .output()
        .expect("compile verify_reflective_parsers.c");
    assert!(
        cc_out.status.success(),
        "verify_reflective_parsers.c compile failed: {}",
        String::from_utf8_lossy(&cc_out.stderr)
    );
    let run_out = Command::new(&c_bin)
        .output()
        .expect("execute verify_reflective_parsers on live Zen 5 silicon");
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    let stderr = String::from_utf8_lossy(&run_out.stderr);
    assert!(
        run_out.status.success(),
        "verify_reflective_parsers failed: stdout={stdout} stderr={stderr}"
    );
    assert!(stdout.contains("[ZEN5-REFL-PARSE PASS]"), "missing pass banner: {stdout}");
    assert!(stdout.contains("total_calls=6000"), "expected 6000 live calls: {stdout}");
    assert!(stdout.contains("mismatches=0"), "expected 0 mismatches: {stdout}");
    assert!(stdout.contains("clobbers=0"), "expected 0 clobbers: {stdout}");
    assert!(stdout.contains("faults=0"), "expected 0 faults: {stdout}");
    print!("{stdout}");
}
