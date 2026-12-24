#![forbid(unsafe_code)]
//! Comprehensive unit & CLI positive/negative-control test suite for `noble-witness-check`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_pcc::pcc_elf::{DEFAULT_LEAN_BIN, PINNED_LEAN_435_BINARY_SHA256};
use noble_pcc::release::custody::PCC_STORE_WORLD_RECEIPT_SCHEMA;
use noble_pcc::pqc_lms::{
    canonical_receipt_signing_message, canonical_spec_manifest_signing_message, encode_hex,
    shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8,
    LMS_ALGORITHM_LABEL, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_MAX_LEAVES, LMS_SHAKE_M32_H5,
};
use noble_pcc::release::option_b_sandbox::{
    OptionBExpectedDef, OptionBExpectedDefValue, OptionBExprAst, OptionBPinnedBaseClosure,
    OptionBTargetBinding,
};
use noble_pcc::release::receipt::{
    compute_receipt_blake3_with_bound, LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA, ReceiptDigestInput,
    OptionBStatementAuthority, VerificationDepth,
};
use noble_pcc::release::spec_manifest::{
    compute_spec_profile_manifest_blake3,
    HardeningPolicy, SpecProfileIdentityInput, UntrustedSpecProfileManifest,
    SPEC_PROFILE_MANIFEST_SCHEMA,
};
use noble_pcc::release::{
    ReleasePolicy, LEGACY_DUAL_KERNEL_TRUST_MODEL, RELEASE_NANODA_STACK_BYTES,
    RELEASE_RECEIPT_SCHEMA, RELEASE_TRUST_MODEL,
};
use noble_pcc_elf_core::elf64_loader::{
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_DYN,
    EV_CURRENT, PF_R, PF_W, PF_X,
};
use noble_witness_check::{
    canonical_boundary_package_signing_message, compute_impl_cert_blake3,
    compute_optb_theorem_ast_blake3_from_ndjson, self_disclosure, verify_lms_manifest_json,
    verify_option_b_export_standalone, verify_option_b_export_with_binding,
    verify_package_so_bytes, verify_receipt_json, BoundaryPackageSigningInputs,
    OptionBStandaloneRequest, ReceiptCheckOptions, UntrustedBoundaryPackageLmsEnvelope,
    BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA, BOUNDARY_PACKAGE_SCHEMA,
    OFFLINE_FORMAT_VALIDATED_STATUS, OFFLINE_STRUCTURAL_MODE, SELF_DISCLOSURE_SCHEMA,
    TRIPLE_KERNEL_ADMITTED_STATUS, UNVERIFIED_BUILD_ARTIFACT_STATUS,
};
use noble_witness_check::package_so::{
    canonical_boundary_package_signing_message_v2, AUTHENTICATED_UNREPLAYED_STATUS,
    BoundaryPackageSigningInputsV2, UntrustedBoundaryPackageLmsEnvelopeV2,
    BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA,
};

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];
const LMS_TREE_H: usize = 5;

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "noble-witness-check-test-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&path).expect("create temp test dir");
        Self { path }
    }

    fn write(&self, name: &str, bytes: &[u8]) -> PathBuf {
        let p = self.path.join(name);
        fs::write(&p, bytes).expect("write test fixture");
        p
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Deterministic test-only NIST SP 800-208 `LMS_SHAKE_M32_H5` signer built on public `pqc_lms`.
struct TestLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl TestLmsSigner {
    fn ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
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

    fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0..LMS_MAX_LEAVES {
            let q_be = q.to_be_bytes();
            let mut kc_buf = [0u8; 22 + LMOTS_P * 32];
            kc_buf[0..16].copy_from_slice(&tree_i);
            kc_buf[16..20].copy_from_slice(&q_be);
            kc_buf[20..22].copy_from_slice(&LMS_D_PBLC);
            for i in 0..LMOTS_P {
                let i_u16 = u16::try_from(i).expect("LMOTS_P fits in u16");
                let mut tmp = Self::ots_secret(&seed, &tree_i, q, i_u16);
                for j in 0..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i_u16, j, &tmp);
                }
                let start = 22 + i * 32;
                kc_buf[start..start + 32].copy_from_slice(&tmp);
            }
            let kc = shake256_32(&kc_buf);
            let mut leaf_buf = [0u8; 54];
            leaf_buf[0..16].copy_from_slice(&tree_i);
            leaf_buf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
            leaf_buf[20..22].copy_from_slice(&LMS_D_LEAF);
            leaf_buf[22..54].copy_from_slice(&kc);
            nodes[usize::try_from(LMS_MAX_LEAVES + q).expect("fits")] = shake256_32(&leaf_buf);
        }
        for r in (1..usize::try_from(LMS_MAX_LEAVES).expect("fits")).rev() {
            let mut buf = [0u8; 86];
            buf[0..16].copy_from_slice(&tree_i);
            buf[16..20].copy_from_slice(&u32::try_from(r).expect("fits").to_be_bytes());
            buf[20..22].copy_from_slice(&LMS_D_INTR);
            buf[22..54].copy_from_slice(&nodes[2 * r]);
            buf[54..86].copy_from_slice(&nodes[2 * r + 1]);
            nodes[r] = shake256_32(&buf);
        }
        Self { tree_i, seed, nodes }
    }

    fn public_key(&self) -> LmsPublicKey {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid LMS pubkey")
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&LMS_D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let mut sum: u16 = 0;
        for &b in &q_hash {
            sum += 255 - u16::from(b);
        }
        let mut q_cksm = [0u8; LMOTS_P];
        q_cksm[0..32].copy_from_slice(&q_hash);
        q_cksm[32..34].copy_from_slice(&sum.to_be_bytes());

        let mut sig = Vec::with_capacity(1292);
        sig.extend_from_slice(&q_be);
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let i_u16 = u16::try_from(i).expect("fits");
            let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i_u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i_u16, j, &tmp);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node = usize::try_from(LMS_MAX_LEAVES + q).expect("fits");
        for _ in 0..LMS_TREE_H {
            sig.extend_from_slice(&self.nodes[node ^ 1]);
            node >>= 1;
        }
        LmsSignature::from_bytes(&sig).expect("valid LMS sig")
    }
}

fn run_cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_noble-witness-check"))
        .args(args)
        .output()
        .expect("spawn noble-witness-check")
}

fn parse_stdout_json(out: &Output) -> serde_json::Value {
    let s = String::from_utf8_lossy(&out.stdout);
    serde_json::from_str(&s).unwrap_or_else(|e| panic!("non-JSON stdout `{s}`: {e}"))
}

fn sign_spec_manifest(
    signer: &TestLmsSigner,
    q: u32,
    semantics_closure: [u8; 32],
    target_ast: [u8; 32],
) -> UntrustedSpecProfileManifest {
    let spec_id = *blake3::hash(b"witness-test-spec-id").as_bytes();
    let contract_id = *blake3::hash(b"witness-test-contract-id").as_bytes();
    let abi_id = *blake3::hash(b"witness-test-abi-id").as_bytes();
    let id_in = SpecProfileIdentityInput {
        spec_id,
        contract_id,
        abi_id,
        semantics_closure_blake3: semantics_closure,
        target_theorem_ast_blake3: target_ast,
        allowed_sw_imports: Vec::new(),
        max_stack_bytes: 1024,
        max_unverified_rx_bytes: 0,
        hardening_policy: HardeningPolicy::strict_all(),
    };
    sign_profile(signer, q, id_in)
}

fn sign_profile(signer: &TestLmsSigner, q: u32, id_in: SpecProfileIdentityInput) -> UntrustedSpecProfileManifest {
    let spec_id = id_in.spec_id;
    let contract_id = id_in.contract_id;
    let abi_id = id_in.abi_id;
    let mb3 = compute_spec_profile_manifest_blake3(&id_in);
    let msg = canonical_spec_manifest_signing_message(&mb3, &spec_id, &contract_id, &abi_id);
    let sig = signer.sign(q, [u8::try_from(q).expect("small q"); 32], &msg);
    UntrustedSpecProfileManifest {
        schema: SPEC_PROFILE_MANIFEST_SCHEMA.to_string(),
        spec_id: encode_hex(&spec_id),
        contract_id: encode_hex(&contract_id),
        abi_id: encode_hex(&abi_id),
        semantics_closure_blake3: encode_hex(&id_in.semantics_closure_blake3),
        target_theorem_ast_blake3: encode_hex(&id_in.target_theorem_ast_blake3),
        allowed_sw_imports: Vec::new(),
        max_stack_bytes: id_in.max_stack_bytes,
        max_unverified_rx_bytes: 0,
        hardening_policy: HardeningPolicy::strict_all(),
        manifest_blake3: encode_hex(&mb3),
        signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
        lms_signature_hex: sig.to_hex(),
        display_metadata: None,
    }
}

fn compute_v2_receipt_digest(obj: &serde_json::Value) -> String {
    let axioms: Vec<String> = obj["axioms"]
        .as_array()
        .expect("axioms array")
        .iter()
        .map(|ax| ax.as_str().expect("ax str").to_string())
        .collect();
    let input = ReceiptDigestInput {
        schema: obj["schema"].as_str().expect("schema"),
        subject_kind: obj["subject_kind"].as_str().expect("subject_kind"),
        trust_model: obj["trust_model"].as_str().expect("trust_model"),
        artifact_blake3: obj["artifact_blake3"].as_str().expect("artifact_blake3"),
        claim_id: obj["claim_id"].as_str().expect("claim_id"),
        source_closure_blake3: obj["source_closure_blake3"].as_str().expect("source_closure_blake3"),
        base_closure_blake3: obj["base_closure_blake3"].as_str().expect("base_closure_blake3"),
        export_blake3: obj["export_blake3"].as_str().expect("export_blake3"),
        lean_binary_sha256: obj["lean_binary_sha256"].as_str().expect("lean_binary_sha256"),
        libleanshared_sha256: obj["libleanshared_sha256"].as_str().expect("libleanshared_sha256"),
        leanexport_sha256: obj["leanexport_sha256"].as_str().expect("leanexport_sha256"),
        nanoda_sha256: obj["nanoda_sha256"].as_str().expect("nanoda_sha256"),
        nanoda_stack_size_bytes: obj["nanoda_stack_size_bytes"].as_u64().expect("u64"),
        con_ron_sha256: obj["con_ron_sha256"].as_str().expect("con_ron_sha256"),
        con_ron_declarations_checked: usize::try_from(
            obj["con_ron_declarations_checked"].as_u64().expect("u64"),
        )
        .expect("usize"),
        leanchecker_paranoid_sha256: obj["leanchecker_paranoid_sha256"]
            .as_str()
            .expect("leanchecker_paranoid_sha256"),
        axioms: &axioms,
    };
    compute_receipt_blake3_with_bound(
        input,
        obj.get("verification_depth")
            .and_then(serde_json::Value::as_str)
            .map(|s| VerificationDepth::parse_strict(s).expect("depth")),
        obj.get("statement_authority")
            .and_then(serde_json::Value::as_str)
            .map(|s| OptionBStatementAuthority::parse_strict(s).expect("authority")),
        obj.get("certified_bound_blake3").and_then(serde_json::Value::as_str),
    )
}

fn build_valid_v2_receipt_json(
    subject_kind: &str,
    artifact: [u8; 32],
    claim: [u8; 32],
    source_closure: [u8; 32],
    base_closure: [u8; 32],
) -> serde_json::Value {
    let policy = ReleasePolicy::pinned_435_legacy_compat();
    let export_hex = encode_hex(blake3::hash(b"witness-test-export").as_bytes());
    let mut obj = serde_json::json!({
        "schema": RELEASE_RECEIPT_SCHEMA,
        "subject_kind": subject_kind,
        "trust_model": policy.expected_trust_model,
        "artifact_blake3": encode_hex(&artifact),
        "claim_id": encode_hex(&claim),
        "source_closure_blake3": encode_hex(&source_closure),
        "base_closure_blake3": encode_hex(&base_closure),
        "export_blake3": export_hex,
        "lean_binary_sha256": policy.expected_lean_binary_sha256,
        "libleanshared_sha256": policy.expected_libleanshared_sha256,
        "leanexport_sha256": policy.expected_leanexport_sha256,
        "nanoda_sha256": policy.expected_nanoda_sha256,
        "nanoda_stack_size_bytes": policy.required_nanoda_stack_size_bytes,
        "con_ron_sha256": policy.expected_con_ron_sha256,
        "con_ron_declarations_checked": 42,
        "leanchecker_paranoid_sha256": policy.expected_leanchecker_paranoid_sha256,
        "axioms": ["propext", "Quot.sound"],
        "receipt_blake3": ""
    });
    if subject_kind == "option_b_verified_export" {
        obj["verification_depth"] = serde_json::json!("compilation_verified");
        obj["statement_authority"] = serde_json::json!("consumer_generated");
    }
    let digest = compute_v2_receipt_digest(&obj);
    obj["receipt_blake3"] = serde_json::Value::String(digest);
    obj
}

/// Build a minimal synthetic valid `ET_DYN` x86_64 `.so` with 1 `PF_R|PF_X` `PT_LOAD`
/// (code + trailing `pad_bytes`), 1 `PF_R` `PT_LOAD` carrying `PT_DYNAMIC` + SysV hash +
/// `.dynstr` + `.dynsym` exporting `sym_name`, and optional extra `PF_X` segment or W^X bit.
fn build_synthetic_so(
    sym_name: &str,
    code_bytes: &[u8],
    pad_bytes: &[u8],
    extra_exec_seg: bool,
    wx_violate: bool,
) -> Vec<u8> {
    let exec_sz = (code_bytes.len() + pad_bytes.len()) as u64;
    let mut img = vec![0u8; 0x4000];

    let dynstr_off = 0x400usize;
    img[dynstr_off] = 0;
    img[dynstr_off + 1..dynstr_off + 1 + sym_name.len()].copy_from_slice(sym_name.as_bytes());
    img[dynstr_off + 1 + sym_name.len()] = 0;
    let strsz = (sym_name.len() + 2) as u64;

    let sym1 = 0x500 + 24;
    img[sym1..sym1 + 4].copy_from_slice(&1u32.to_le_bytes());
    img[sym1 + 4] = 0x12; // STB_GLOBAL | STT_FUNC
    img[sym1 + 6..sym1 + 8].copy_from_slice(&3u16.to_le_bytes());
    img[sym1 + 8..sym1 + 16].copy_from_slice(&0x1000u64.to_le_bytes());
    img[sym1 + 16..sym1 + 24].copy_from_slice(&(code_bytes.len() as u64).to_le_bytes());

    let hash_off = 0x600usize;
    img[hash_off..hash_off + 4].copy_from_slice(&1u32.to_le_bytes());
    img[hash_off + 4..hash_off + 8].copy_from_slice(&2u32.to_le_bytes());
    img[hash_off + 8..hash_off + 12].copy_from_slice(&1u32.to_le_bytes());

    let dyn_entries: [(i64, u64); 6] = [
        (4, 0x600),
        (5, 0x400),
        (6, 0x500),
        (10, strsz),
        (11, 24),
        (0, 0),
    ];
    for (i, (tag, val)) in dyn_entries.iter().enumerate() {
        let p = 0x700 + i * 16;
        img[p..p + 8].copy_from_slice(&tag.to_le_bytes());
        img[p + 8..p + 16].copy_from_slice(&val.to_le_bytes());
    }

    img[0x1000..0x1000 + code_bytes.len()].copy_from_slice(code_bytes);
    img[0x1000 + code_bytes.len()..0x1000 + code_bytes.len() + pad_bytes.len()]
        .copy_from_slice(pad_bytes);
    if extra_exec_seg {
        img[0x3000] = 0xC3;
    }

    let mut phdrs: Vec<(u32, u32, u64, u64, u64, u64)> = vec![
        (1, PF_R, 0, 0, 0x1000, 0x1000),
        (
            1,
            if wx_violate { PF_R | PF_W | PF_X } else { PF_R | PF_X },
            0x1000,
            0x1000,
            exec_sz,
            0x1000,
        ),
    ];
    if extra_exec_seg {
        phdrs.push((1, PF_R | PF_X, 0x3000, 0x3000, 1, 0x1000));
    }
    phdrs.push((2, PF_R, 0x700, 0x700, 0x100, 8)); // PT_DYNAMIC
    phdrs.push((0x6474_e551, PF_R | PF_W, 0, 0, 0, 16)); // PT_GNU_STACK

    img[0..4].copy_from_slice(&ELF_MAGIC);
    img[4] = ELFCLASS64;
    img[5] = ELFDATA2LSB;
    img[6] = EV_CURRENT;
    img[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
    img[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    img[20..24].copy_from_slice(&u32::from(EV_CURRENT).to_le_bytes());
    img[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
    img[40..48].copy_from_slice(&0x2000u64.to_le_bytes());
    img[52..54].copy_from_slice(&u16::try_from(ELF64_EHDR_SIZE).expect("fits").to_le_bytes());
    img[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
    img[56..58].copy_from_slice(&u16::try_from(phdrs.len()).expect("fits").to_le_bytes());
    img[58..60].copy_from_slice(&64u16.to_le_bytes());
    img[60..62].copy_from_slice(&5u16.to_le_bytes());
    img[62..64].copy_from_slice(&4u16.to_le_bytes());

    for (idx, (p_type, p_flags, p_off, p_vaddr, p_sz, p_align)) in phdrs.iter().enumerate() {
        let b = ELF64_EHDR_SIZE + idx * usize::from(ELF64_PHENTSIZE);
        img[b..b + 4].copy_from_slice(&p_type.to_le_bytes());
        img[b + 4..b + 8].copy_from_slice(&p_flags.to_le_bytes());
        img[b + 8..b + 16].copy_from_slice(&p_off.to_le_bytes());
        img[b + 16..b + 24].copy_from_slice(&p_vaddr.to_le_bytes());
        img[b + 24..b + 32].copy_from_slice(&p_vaddr.to_le_bytes());
        img[b + 32..b + 40].copy_from_slice(&p_sz.to_le_bytes());
        img[b + 40..b + 48].copy_from_slice(&p_sz.to_le_bytes());
        img[b + 48..b + 56].copy_from_slice(&p_align.to_le_bytes());
    }

    struct TestShdr {
        idx: usize,
        name: u32,
        ty: u32,
        flags: u64,
        addr: u64,
        off: u64,
        sz: u64,
        link: u32,
        info: u32,
        align: u64,
        entsz: u64,
    }
    let shstrtab = b"\0.dynsym\0.dynstr\0.text\0.shstrtab\0";
    img[0x2400..0x2400 + shstrtab.len()].copy_from_slice(shstrtab);
    let shdrs = [
        TestShdr { idx: 1, name: 1, ty: 11, flags: 2, addr: 0x500, off: 0x500, sz: 48, link: 2, info: 1, align: 8, entsz: 24 },
        TestShdr { idx: 2, name: 9, ty: 3, flags: 2, addr: 0x400, off: 0x400, sz: strsz, link: 0, info: 0, align: 1, entsz: 0 },
        TestShdr { idx: 3, name: 17, ty: 1, flags: 6, addr: 0x1000, off: 0x1000, sz: exec_sz, link: 0, info: 0, align: 16, entsz: 0 },
        TestShdr { idx: 4, name: 23, ty: 3, flags: 0, addr: 0, off: 0x2400, sz: shstrtab.len() as u64, link: 0, info: 0, align: 1, entsz: 0 },
    ];
    for s in shdrs {
        let p = 0x2000 + s.idx * 64;
        img[p..p + 4].copy_from_slice(&s.name.to_le_bytes());
        img[p + 4..p + 8].copy_from_slice(&s.ty.to_le_bytes());
        img[p + 8..p + 16].copy_from_slice(&s.flags.to_le_bytes());
        img[p + 16..p + 24].copy_from_slice(&s.addr.to_le_bytes());
        img[p + 24..p + 32].copy_from_slice(&s.off.to_le_bytes());
        img[p + 32..p + 40].copy_from_slice(&s.sz.to_le_bytes());
        img[p + 40..p + 44].copy_from_slice(&s.link.to_le_bytes());
        img[p + 44..p + 48].copy_from_slice(&s.info.to_le_bytes());
        img[p + 48..p + 56].copy_from_slice(&s.align.to_le_bytes());
        img[p + 56..p + 64].copy_from_slice(&s.entsz.to_le_bytes());
    }
    img
}

fn sign_boundary_lms_envelope(
    signer: &TestLmsSigner,
    q: u32,
    so_bytes: &[u8],
    code_bytes: &[u8],
    receipt_b3: [u8; 32],
    claim_id: [u8; 32],
    impl_cert_b3: [u8; 32],
) -> UntrustedBoundaryPackageLmsEnvelope {
    let inputs = BoundaryPackageSigningInputs {
        spec_id: *blake3::hash(b"pkg-spec").as_bytes(),
        contract_id: *blake3::hash(b"pkg-contract").as_bytes(),
        abi_id: *blake3::hash(b"pkg-abi").as_bytes(),
        dossier_blake3: *blake3::hash(b"pkg-dossier").as_bytes(),
        so_blake3: *blake3::hash(so_bytes).as_bytes(),
        impl_cert_blake3: impl_cert_b3,
        merkle_v2_blake3: *blake3::hash(b"pkg-merkle-v2").as_bytes(),
        static_stack_bound_bytes: 256,
        receipt_blake3: receipt_b3,
        symbol_text_blake3: *blake3::hash(code_bytes).as_bytes(),
        claim_id,
    };
    let msg = canonical_boundary_package_signing_message(&inputs);
    let sig = signer.sign(q, [0x42u8; 32], &msg);
    UntrustedBoundaryPackageLmsEnvelope {
        schema: BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA.to_string(),
        signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
        spec_id: encode_hex(&inputs.spec_id),
        contract_id: encode_hex(&inputs.contract_id),
        abi_id: encode_hex(&inputs.abi_id),
        dossier_blake3: encode_hex(&inputs.dossier_blake3),
        so_blake3: encode_hex(&inputs.so_blake3),
        impl_cert_blake3: encode_hex(&inputs.impl_cert_blake3),
        merkle_v2_blake3: encode_hex(&inputs.merkle_v2_blake3),
        static_stack_bound_bytes: inputs.static_stack_bound_bytes,
        receipt_blake3: encode_hex(&inputs.receipt_blake3),
        symbol_text_blake3: encode_hex(&inputs.symbol_text_blake3),
        claim_id: encode_hex(&inputs.claim_id),
        lms_signature_hex: sig.to_hex(),
    }
}

fn sign_boundary_lms_envelope_v2(
    signer: &TestLmsSigner,
    q: u32,
    so_bytes: &[u8],
    code_bytes: &[u8],
    static_stack_bound_bytes: u64,
) -> UntrustedBoundaryPackageLmsEnvelopeV2 {
    let inputs = BoundaryPackageSigningInputsV2 {
        spec_id: *blake3::hash(b"pkg-v2-spec").as_bytes(),
        contract_id: *blake3::hash(b"pkg-v2-contract").as_bytes(),
        abi_id: *blake3::hash(b"pkg-v2-abi").as_bytes(),
        dossier_blake3: None,
        so_blake3: *blake3::hash(so_bytes).as_bytes(),
        impl_cert_blake3: None,
        merkle_v2_blake3: None,
        static_stack_bound_bytes,
        receipt_blake3: None,
        symbol_text_blake3: *blake3::hash(code_bytes).as_bytes(),
        claim_id: None,
    };
    let msg = canonical_boundary_package_signing_message_v2(&inputs);
    let sig = signer.sign(q, [0x43u8; 32], &msg);
    UntrustedBoundaryPackageLmsEnvelopeV2 {
        schema: BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA.to_string(),
        signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
        spec_id: encode_hex(&inputs.spec_id),
        contract_id: encode_hex(&inputs.contract_id),
        abi_id: encode_hex(&inputs.abi_id),
        dossier_blake3: None,
        so_blake3: encode_hex(&inputs.so_blake3),
        impl_cert_blake3: None,
        merkle_v2_blake3: None,
        static_stack_bound_bytes: inputs.static_stack_bound_bytes,
        receipt_blake3: None,
        symbol_text_blake3: encode_hex(&inputs.symbol_text_blake3),
        claim_id: None,
        lms_signature_hex: sig.to_hex(),
    }
}

#[test]
fn self_disclosure_reports_exact_tcb_pins_and_cli_roundtrip() {
    let disc = self_disclosure();
    assert!(disc.forbid_unsafe_code());
    assert!(disc.zero_compiler_deps());
    assert_eq!(disc.pinned_nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert_eq!(disc.pinned_lms_algorithm(), LMS_ALGORITHM_LABEL);
    assert_eq!(disc.pinned_lean_binary_sha256(), PINNED_LEAN_435_BINARY_SHA256);

    let out = run_cli(&["self-disclosure"]);
    assert_eq!(out.status.code(), Some(0));
    let val = parse_stdout_json(&out);
    assert_eq!(val["schema"], SELF_DISCLOSURE_SCHEMA);
    assert_eq!(val["forbid_unsafe_code"], true);
    assert_eq!(val["zero_compiler_deps"], true);
    assert_eq!(val["pinned_trust_model"], RELEASE_TRUST_MODEL);
    assert_eq!(val["pinned_nanoda_stack_size_bytes"], 8_388_608);
    assert_eq!(val["pinned_lms_algorithm"], LMS_ALGORITHM_LABEL);
    assert_eq!(val["pinned_toolchain"]["lean_binary_sha256"], PINNED_LEAN_435_BINARY_SHA256);

    let bad = run_cli(&["self-disclosure", "--bogus"]);
    assert_eq!(bad.status.code(), Some(2));
    assert_eq!(parse_stdout_json(&bad)["error_code"], "E_USAGE");
}

#[test]
fn verify_lms_manifest_positive_and_fail_closed_negatives() {
    let signer = TestLmsSigner::from_seed([0x11u8; 16], *blake3::hash(b"manifest-kp").as_bytes());
    let wrong_signer = TestLmsSigner::from_seed([0x22u8; 16], *blake3::hash(b"wrong-kp").as_bytes());
    let pubkey = signer.public_key();
    let sem_b3 = *blake3::hash(b"sem-closure").as_bytes();
    let ast_b3 = *blake3::hash(b"manifest-target-ast").as_bytes();
    let manifest = sign_spec_manifest(&signer, 1, sem_b3, ast_b3);
    let raw_json = serde_json::to_string_pretty(&manifest).expect("serialize manifest");

    // 1. Positive library + CLI check
    let w = verify_lms_manifest_json(&raw_json, &pubkey, &[]).expect("valid manifest");
    assert_eq!(w.spec_id(), manifest.spec_id);
    assert_eq!(w.contract_id(), manifest.contract_id);
    assert_eq!(w.abi_id(), manifest.abi_id);
    assert_eq!(w.manifest_blake3(), manifest.manifest_blake3);
    assert_eq!(w.obligations_count(), 1);
    assert_eq!(w.lms_leaf_index_q(), 1);

    let dir = TempDir::new("manifest");
    let m_path = dir.write("manifest.json", raw_json.as_bytes());
    let pk_hex = pubkey.to_hex();
    let out = run_cli(&["verify-lms-manifest", "--manifest", m_path.to_str().expect("utf8"), "--lms-pubkey-hex", &pk_hex]);
    assert_eq!(out.status.code(), Some(0));
    let j = parse_stdout_json(&out);
    assert_eq!(j["verified"], true);
    assert_eq!(j["manifest_blake3"], manifest.manifest_blake3);
    assert_eq!(j["obligations_count"], 1);

    // 3. Wrong caller-pinned pubkey -> E_MANIFEST_SIGNATURE_INVALID
    let wrong_pk = wrong_signer.public_key().to_hex();
    let bad_pk = run_cli(&["verify-lms-manifest", "--manifest", m_path.to_str().expect("utf8"), "--lms-pubkey-hex", &wrong_pk]);
    assert_eq!(bad_pk.status.code(), Some(1));
    assert_eq!(parse_stdout_json(&bad_pk)["error_code"], "E_MANIFEST_SIGNATURE_INVALID");

    // 4. 1-byte tamper in manifest field -> E_MANIFEST_DIGEST_MISMATCH
    let mut tampered = manifest.clone();
    tampered.max_stack_bytes += 1;
    let err_tamper = verify_lms_manifest_json(
        &serde_json::to_string(&tampered).expect("json"),
        &pubkey,
        &[],
    )
    .expect_err("tampered manifest must fail closed");
    assert_eq!(err_tamper.code, "E_MANIFEST_DIGEST_MISMATCH");

    // 5. Duplicate JSON key -> E_MANIFEST_DUPLICATE_JSON_KEY
    let dup_json = raw_json.replacen("\"max_stack_bytes\": 1024,", "\"max_stack_bytes\": 1024, \"max_stack_bytes\": 1024,", 1);
    let err_dup = verify_lms_manifest_json(&dup_json, &pubkey, &[])
        .expect_err("duplicate key must fail closed");
    assert_eq!(err_dup.code, "E_MANIFEST_DUPLICATE_JSON_KEY");
}

#[test]
fn verify_receipt_positive_and_corrupted_negative_controls() {
    let signer = TestLmsSigner::from_seed([0x33u8; 16], *blake3::hash(b"rcpt-kp").as_bytes());
    let pubkey = signer.public_key();
    let pk_hex = pubkey.to_hex();
    let art = *blake3::hash(b"rcpt-artifact").as_bytes();
    let claim = *blake3::hash(b"rcpt-claim").as_bytes();
    let src_closure = *blake3::hash(b"rcpt-source-closure").as_bytes();
    let rcpt = build_valid_v2_receipt_json("option_b_verified_export", art, claim, src_closure, src_closure);
    let rcpt_str = serde_json::to_string_pretty(&rcpt).expect("json");
    let manifest = sign_spec_manifest(&signer, 2, src_closure, *blake3::hash(b"ast").as_bytes());
    let manifest_str = serde_json::to_string_pretty(&manifest).expect("json");

    // 1. Positive v2 receipt + expected claim/artifact + LMS manifest cross-check (CLI)
    let dir = TempDir::new("receipt");
    let r_path = dir.write("receipt.json", rcpt_str.as_bytes());
    let m_path = dir.write("manifest.json", manifest_str.as_bytes());
    let art_hex = encode_hex(&art);
    let claim_hex = encode_hex(&claim);
    let out = run_cli(&[
        "verify-receipt",
        "--receipt", r_path.to_str().expect("utf8"),
        "--manifest", m_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
        "--expected-claim-id", &claim_hex,
        "--expected-artifact-blake3", &art_hex,
    ]);
    assert_eq!(out.status.code(), Some(0));
    let j = parse_stdout_json(&out);
    assert_eq!(j["status"], OFFLINE_FORMAT_VALIDATED_STATUS);
    assert_eq!(j["admitted"], false);
    assert!(j.get("verified").is_none(), "offline receipt witness must not emit verified=true");
    assert!(j.get("verification_depth").is_none());
    assert_eq!(j["claimed_verification_depth"], "compilation_verified");
    assert_eq!(j["all_expected_pins_supplied"], true);
    assert_eq!(j["verification_mode"], OFFLINE_STRUCTURAL_MODE);
    assert_eq!(j["live_replayed"], false);
    assert_eq!(j["independent_kernel_verified"], false);
    assert_eq!(j["nanoda_stack_size_bytes"], 8_388_608);

    // 1b. Unpinned raw JSON receipt reports all_expected_pins_supplied=false, admitted=false
    let w_unpinned = verify_receipt_json(
        &rcpt_str,
        &ReceiptCheckOptions {
            expected_claim_id_hex: None,
            expected_artifact_blake3_hex: None,
            manifest_json: None,
            lms_pubkey_hex: None,
            resolved_sw_imports: &[],
        },
    )
    .expect("format-valid unpinned receipt");
    assert_eq!(w_unpinned.status(), OFFLINE_FORMAT_VALIDATED_STATUS);
    assert!(!w_unpinned.admitted());
    assert!(!w_unpinned.live_replayed());
    assert!(!w_unpinned.independent_kernel_verified());
    assert!(!w_unpinned.all_expected_pins_supplied());

    // 2. Positive LMS-signed receipt envelope
    let rcpt_b3_hex = rcpt["receipt_blake3"].as_str().expect("digest");
    let mut rcpt_b3 = [0u8; 32];
    for i in 0..32 {
        rcpt_b3[i] = u8::from_str_radix(&rcpt_b3_hex[2 * i..2 * i + 2], 16).expect("hex");
    }
    let lms_sig = signer.sign(3, [0x99u8; 32], &canonical_receipt_signing_message(&rcpt_b3, &art, &claim));
    let env_json = serde_json::json!({
        "schema": LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA,
        "signature_kind": LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
        "receipt": rcpt,
        "lms_signature_hex": lms_sig.to_hex(),
    })
    .to_string();
    let w_env = verify_receipt_json(
        &env_json,
        &ReceiptCheckOptions {
            expected_claim_id_hex: Some(&claim_hex),
            expected_artifact_blake3_hex: Some(&art_hex),
            manifest_json: None,
            lms_pubkey_hex: Some(&pk_hex),
            resolved_sw_imports: &[],
        },
    )
    .expect("valid LMS receipt envelope");
    assert!(w_env.lms_envelope_authenticated());
    assert!(!w_env.live_replayed());
    assert!(!w_env.independent_kernel_verified());

    // 3. Negative controls: stack != 8 MiB, forbidden axiom, legacy trust_model, wrong claim/artifact, dup key
    let base_opts = ReceiptCheckOptions {
        expected_claim_id_hex: None,
        expected_artifact_blake3_hex: None,
        manifest_json: None,
        lms_pubkey_hex: None,
        resolved_sw_imports: &[],
    };
    let mut bad_stack = rcpt.clone();
    bad_stack["nanoda_stack_size_bytes"] = serde_json::json!(4_194_304);
    assert_eq!(verify_receipt_json(&bad_stack.to_string(), &base_opts).expect_err("bad stack").code, "E_RELEASE_RECEIPT_STACK_LIMIT");

    let mut bad_ax = rcpt.clone();
    bad_ax["axioms"] = serde_json::json!(["propext", "sorryAx"]);
    assert_eq!(verify_receipt_json(&bad_ax.to_string(), &base_opts).expect_err("sorryAx").code, "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM");

    let mut bad_trust = rcpt.clone();
    bad_trust["trust_model"] = serde_json::json!(LEGACY_DUAL_KERNEL_TRUST_MODEL);
    assert_eq!(verify_receipt_json(&bad_trust.to_string(), &base_opts).expect_err("legacy trust").code, "E_RELEASE_RECEIPT_TRUST_MODEL");

    let mut bad_conron = rcpt.clone();
    bad_conron["con_ron_declarations_checked"] = serde_json::json!(0);
    assert_eq!(verify_receipt_json(&bad_conron.to_string(), &base_opts).expect_err("0 con_ron decls").code, "E_RELEASE_RECEIPT_CON_RON_DECLS");

    let wrong_claim = encode_hex(blake3::hash(b"wrong-claim").as_bytes());
    let err_claim = verify_receipt_json(&rcpt_str, &ReceiptCheckOptions { expected_claim_id_hex: Some(&wrong_claim), ..base_opts.clone() }).expect_err("wrong claim");
    assert_eq!(err_claim.code, "E_RELEASE_RECEIPT_CLAIM_MISMATCH");

    let wrong_art = encode_hex(blake3::hash(b"wrong-art").as_bytes());
    let err_art = verify_receipt_json(&rcpt_str, &ReceiptCheckOptions { expected_artifact_blake3_hex: Some(&wrong_art), ..base_opts.clone() }).expect_err("wrong art");
    assert_eq!(err_art.code, "E_RELEASE_RECEIPT_ARTIFACT_MISMATCH");

    let dup_rcpt = rcpt_str.replacen("\"con_ron_declarations_checked\": 42,", "\"con_ron_declarations_checked\": 42, \"con_ron_declarations_checked\": 42,", 1);
    assert_eq!(verify_receipt_json(&dup_rcpt, &base_opts).expect_err("dup key").code, "E_WITNESS_DUPLICATE_JSON_KEY");

    // 4. Wrapper receipt negative controls: missing con_ron_passed, leanchecker_paranoid_passed == false,
    //    arbitrary wrapper schema, and unknown field inside independent_kernel_recheck
    let policy = ReleasePolicy::pinned_435_legacy_compat();
    let make_wrapper = |schema_str: &str, con_ron_val: serde_json::Value, paranoid: bool| {
        serde_json::json!({
            "schema": schema_str,
            "status": "verified",
            "verified": true,
            "trust_model": RELEASE_TRUST_MODEL,
            "independent_kernel_recheck": {
                "nanoda_passed": true,
                "nanoda_stack_size_bytes": 8_388_608,
                "con_ron_passed": con_ron_val,
                "leanchecker_paranoid_passed": paranoid,
                "axioms": ["propext", "Quot.sound"],
                "export_blake3": rcpt["export_blake3"],
                "leanexport_sha256": policy.expected_leanexport_sha256,
                "nanoda_sha256": policy.expected_nanoda_sha256,
                "leanchecker_paranoid_sha256": policy.expected_leanchecker_paranoid_sha256,
            },
            "release_receipt": rcpt,
        })
        .to_string()
    };
    let w_ok = verify_receipt_json(
        &make_wrapper(PCC_STORE_WORLD_RECEIPT_SCHEMA, serde_json::json!(true), true),
        &base_opts,
    )
    .expect("valid wrapper");
    assert_eq!(w_ok.status(), OFFLINE_FORMAT_VALIDATED_STATUS);
    assert!(!w_ok.admitted());
    assert!(!w_ok.independent_kernel_verified());
    assert!(!w_ok.all_expected_pins_supplied());
    assert_eq!(
        verify_receipt_json(
            &make_wrapper(PCC_STORE_WORLD_RECEIPT_SCHEMA, serde_json::Value::Null, true),
            &base_opts,
        )
        .expect_err("missing con_ron_passed")
        .code,
        "E_WITNESS_CON_RON_REQUIRED"
    );
    assert_eq!(
        verify_receipt_json(
            &make_wrapper(PCC_STORE_WORLD_RECEIPT_SCHEMA, serde_json::json!(true), false),
            &base_opts,
        )
        .expect_err("paranoid false")
        .code,
        "E_WITNESS_KERNEL_FAILED"
    );
    // P2-1: arbitrary wrapper schema string must be rejected fail-closed
    assert_eq!(
        verify_receipt_json(
            &make_wrapper("arbitrary-spoofed-wrapper/v1", serde_json::json!(true), true),
            &base_opts,
        )
        .expect_err("arbitrary wrapper schema")
        .code,
        "E_RELEASE_RECEIPT_SCHEMA"
    );
    // P2-1: unknown field inside independent_kernel_recheck must fail closed (deny_unknown_fields)
    let mut bad_recheck: serde_json::Value = serde_json::from_str(&make_wrapper(
        PCC_STORE_WORLD_RECEIPT_SCHEMA,
        serde_json::json!(true),
        true,
    ))
    .expect("json");
    bad_recheck["independent_kernel_recheck"]["smuggled_field"] = serde_json::json!(true);
    assert_eq!(
        verify_receipt_json(&bad_recheck.to_string(), &base_opts)
            .expect_err("unknown field in UntrustedWrapperRecheck")
            .code,
        "E_WITNESS_RECEIPT_PARSE"
    );
}

#[test]
fn verify_package_so_positive_and_tamper_negative_controls() {
    let signer = TestLmsSigner::from_seed([0x44u8; 16], *blake3::hash(b"so-kp").as_bytes());
    let wrong_signer = TestLmsSigner::from_seed([0x55u8; 16], *blake3::hash(b"wrong-so-kp").as_bytes());
    let pubkey = signer.public_key();
    let pk_hex = pubkey.to_hex();

    let code: &[u8] = &[0x48, 0x31, 0xC0, 0xC3]; // xor rax, rax; ret
    let so_bytes = build_synthetic_so("test_kernel", code, &[0xCC, 0xCC, 0x90, 0xCC], false, false);
    let code_b3 = *blake3::hash(code).as_bytes();
    let claim = *blake3::hash(b"pkg-claim").as_bytes();
    let src_cl = *blake3::hash(b"pkg-src-closure").as_bytes();
    let rcpt = build_valid_v2_receipt_json("store_world_regalloc", code_b3, claim, src_cl, src_cl);
    let rcpt_b3_hex = rcpt["receipt_blake3"].as_str().expect("rcpt digest");
    let mut rcpt_b3 = [0u8; 32];
    for i in 0..32 {
        rcpt_b3[i] = u8::from_str_radix(&rcpt_b3_hex[2 * i..2 * i + 2], 16).expect("hex");
    }

    let abi_hex = encode_hex(blake3::hash(b"pkg-abi").as_bytes());
    let so_hex = encode_hex(blake3::hash(&so_bytes).as_bytes());
    let sym_hex = encode_hex(&code_b3);
    let ssa_hex = encode_hex(blake3::hash(b"pkg-ssa").as_bytes());
    let mv2_hex = encode_hex(blake3::hash(b"pkg-merkle-v2").as_bytes());
    let impl_cert_hex = compute_impl_cert_blake3(&abi_hex, &so_hex, &sym_hex, &ssa_hex, &mv2_hex, rcpt_b3_hex);
    let mut impl_cert_b3 = [0u8; 32];
    for i in 0..32 {
        impl_cert_b3[i] = u8::from_str_radix(&impl_cert_hex[2 * i..2 * i + 2], 16).expect("hex");
    }

    let lms_env = sign_boundary_lms_envelope(&signer, 4, &so_bytes, code, rcpt_b3, claim, impl_cert_b3);
    let lms_env_json = serde_json::to_string_pretty(&lms_env).expect("json");

    // 1. Positive detached LMS boundary envelope (without & with --symbol)
    let w_no_sym = verify_package_so_bytes(&so_bytes, &lms_env_json, &pubkey, None).expect("valid so + detached envelope");
    assert!(w_no_sym.authenticated());
    assert!(!w_no_sym.admitted());
    assert!(!w_no_sym.verified());
    assert_eq!(w_no_sym.status(), AUTHENTICATED_UNREPLAYED_STATUS);
    assert_eq!(w_no_sym.exported_symbol_count(), 1);
    assert_eq!(w_no_sym.authenticated_symbol_count(), 1);
    assert_eq!(w_no_sym.replayed_symbol_count(), 0);
    assert_eq!(w_no_sym.verified_symbol_count(), 0);
    assert_eq!(w_no_sym.unverified_text_bytes(), (code.len() + 4) as u64);
    assert_eq!(w_no_sym.verified_text_bytes(), code.len());
    assert_eq!(w_no_sym.artifact_blake3(), sym_hex);
    let w_sym = verify_package_so_bytes(&so_bytes, &lms_env_json, &pubkey, Some("test_kernel")).expect("valid so + symbol");
    assert_eq!(w_sym.unverified_text_bytes(), (code.len() + 4) as u64);

    // 2. Positive full `boundary-package/v1` manifest via CLI
    let full_manifest = serde_json::json!({
        "schema": BOUNDARY_PACKAGE_SCHEMA,
        "admission_status": TRIPLE_KERNEL_ADMITTED_STATUS,
        "trust_role": "pcc-certified-boundary-package",
        "fn_name": "test_kernel",
        "so_filename": "test_kernel.so",
        "header_filename": "test_kernel.h",
        "alloc_map_filename": "test_kernel.alloc.json",
        "spec_id": lms_env.spec_id,
        "contract_id": lms_env.contract_id,
        "abi_id": abi_hex,
        "dossier_blake3": lms_env.dossier_blake3,
        "ssa_blake3": ssa_hex,
        "merkle_v2_blake3": mv2_hex,
        "so_blake3": so_hex,
        "so_size_bytes": so_bytes.len(),
        "symbol_vaddr": 0x1000,
        "symbol_text_len": code.len(),
        "symbol_text_blake3": sym_hex,
        "alloc_map_blake3": encode_hex(blake3::hash(b"alloc").as_bytes()),
        "header_blake3": encode_hex(blake3::hash(b"hdr").as_bytes()),
        "static_stack_bound_bytes": 256,
        "frame_bytes": 64,
        "saved_callee_regs": ["rbx"],
        "elf_security": {
            "elf_type": "ET_DYN",
            "wx_clean": true,
            "pt_load_count": 2,
            "dt_needed_count": 0,
            "dt_init_present": false,
            "dt_fini_present": false,
            "dt_textrel_present": false,
            "dt_reloc_present": false
        },
        "impl_cert_blake3": impl_cert_hex,
        "pcc_admission": {
            "receipt_schema": RELEASE_RECEIPT_SCHEMA,
            "subject_kind": "store_world_regalloc",
            "trust_model": RELEASE_TRUST_MODEL,
            "nanoda_stack_size_bytes": RELEASE_NANODA_STACK_BYTES,
            "stmt_blake3": encode_hex(blake3::hash(b"stmt").as_bytes()),
            "semantics_blake3": encode_hex(&src_cl),
            "pcc_receipt_filename": "receipt.json",
            "pcc_receipt_blake3": rcpt_b3_hex,
            "release_receipt_blake3": rcpt_b3_hex,
            "release_receipt": rcpt,
            "lms_envelope_filename": "lms.json",
            "lms_envelope_blake3": encode_hex(blake3::hash(lms_env_json.as_bytes()).as_bytes()),
            "lms_pubkey_hex": pk_hex,
            "lms_leaf_index_q": 4,
            "lms_envelope": lms_env
        },
        "payload_blake3": encode_hex(blake3::hash(b"payload").as_bytes()),
        "keyed_mac_blake3": encode_hex(blake3::hash(b"mac").as_bytes()),
        "export_aliases": { "test_kernel": impl_cert_hex }
    });
    let dir = TempDir::new("pkg-so");
    let so_path = dir.write("test_kernel.so", &so_bytes);
    let mf_path = dir.write("boundary-manifest.json", serde_json::to_string_pretty(&full_manifest).expect("json").as_bytes());
    let out = run_cli(&[
        "verify-package-so",
        "--so", so_path.to_str().expect("utf8"),
        "--manifest", mf_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
    ]);
    assert_eq!(out.status.code(), Some(0));
    let j = parse_stdout_json(&out);
    assert_eq!(j["status"], AUTHENTICATED_UNREPLAYED_STATUS);
    assert_eq!(j["authenticated"], true);
    assert_eq!(j["admitted"], false);
    assert_eq!(j["verified"], false);
    assert_eq!(j["verification_mode"], OFFLINE_STRUCTURAL_MODE);
    assert_eq!(j["live_replayed"], false);
    assert_eq!(j["static_only_no_dlopen"], true);
    assert_eq!(j["unverified_text_bytes"], code.len() + 4);
    assert_eq!(j["independent_kernel_verified"], false);
    assert_eq!(j["exported_symbol_count"], 1);
    assert_eq!(j["authenticated_symbol_count"], 1);
    assert_eq!(j["replayed_symbol_count"], 0);
    assert_eq!(j["verified_symbol_count"], 0);

    // 3. Tamper 1 byte in `.so` `.text` -> E_WITNESS_SO_DIGEST_MISMATCH
    let mut tampered_so = so_bytes.clone();
    tampered_so[0x1000] ^= 0x01;
    assert_eq!(verify_package_so_bytes(&tampered_so, &lms_env_json, &pubkey, None).expect_err("tampered .so").code, "E_WITNESS_SO_DIGEST_MISMATCH");

    // 4. Extra `PF_X` `PT_LOAD` segment (even if signed into so_blake3!) -> E_WITNESS_UNVERIFIED_EXEC_BYTES
    let extra_px_so = build_synthetic_so("test_kernel", code, &[0xCC, 0xCC], true, false);
    let extra_env = sign_boundary_lms_envelope(&signer, 5, &extra_px_so, code, rcpt_b3, claim, impl_cert_b3);
    assert_eq!(
        verify_package_so_bytes(&extra_px_so, &serde_json::to_string(&extra_env).expect("json"), &pubkey, None)
            .expect_err("extra PF_X segment")
            .code,
        "E_WITNESS_UNVERIFIED_EXEC_BYTES"
    );

    // 5. W^X violation (`PF_W | PF_X`) -> E_WITNESS_LOADER_IMAGE
    let wx_so = build_synthetic_so("test_kernel", code, &[0xCC], false, true);
    let wx_env = sign_boundary_lms_envelope(&signer, 6, &wx_so, code, rcpt_b3, claim, impl_cert_b3);
    assert_eq!(
        verify_package_so_bytes(&wx_so, &serde_json::to_string(&wx_env).expect("json"), &pubkey, None)
            .expect_err("W^X violation")
            .code,
        "E_WITNESS_LOADER_IMAGE"
    );

    // 6. Unadmitted `unverified-build-artifact` manifest -> E_WITNESS_PACKAGE_UNADMITTED
    let mut unadm = full_manifest.clone();
    unadm["admission_status"] = serde_json::json!(UNVERIFIED_BUILD_ARTIFACT_STATUS);
    assert_eq!(verify_package_so_bytes(&so_bytes, &unadm.to_string(), &pubkey, None).expect_err("unadmitted").code, "E_WITNESS_PACKAGE_UNADMITTED");

    // 7. Non-0xCC/0x90 trailing unverified instruction byte in PF_X -> E_WITNESS_UNVERIFIED_EXEC_BYTES
    let trailing_code_so = build_synthetic_so("test_kernel", code, &[0xCC, 0xC3], false, false);
    let trailing_env = sign_boundary_lms_envelope(&signer, 7, &trailing_code_so, code, rcpt_b3, claim, impl_cert_b3);
    assert_eq!(
        verify_package_so_bytes(&trailing_code_so, &serde_json::to_string(&trailing_env).expect("json"), &pubkey, Some("test_kernel"))
            .expect_err("non-padding trailing byte")
            .code,
        "E_WITNESS_UNVERIFIED_EXEC_BYTES"
    );

    // 8. Wrong LMS pubkey -> E_LMS_ROOT_MISMATCH
    assert_eq!(verify_package_so_bytes(&so_bytes, &lms_env_json, &wrong_signer.public_key(), None).expect_err("wrong pubkey").code, "E_LMS_ROOT_MISMATCH");

    // 9. Duplicate JSON key in manifest -> E_WITNESS_DUPLICATE_JSON_KEY & non-ELF -> E_WITNESS_ELF_HEADER
    let dup_env = lms_env_json.replacen("\"static_stack_bound_bytes\": 256,", "\"static_stack_bound_bytes\": 256, \"static_stack_bound_bytes\": 256,", 1);
    assert_eq!(verify_package_so_bytes(&so_bytes, &dup_env, &pubkey, None).expect_err("dup key").code, "E_WITNESS_DUPLICATE_JSON_KEY");
    let non_elf = b"NOT_AN_ELF_BINARY_AT_ALL_0123456789";
    let non_elf_env = sign_boundary_lms_envelope(&signer, 8, non_elf, code, rcpt_b3, claim, impl_cert_b3);
    assert_eq!(verify_package_so_bytes(non_elf, &serde_json::to_string(&non_elf_env).expect("json"), &pubkey, None).expect_err("non-elf").code, "E_WITNESS_ELF_HEADER");

    // 10. P2-1: pcc_admission.receipt_schema != RELEASE_RECEIPT_SCHEMA -> E_RELEASE_RECEIPT_SCHEMA
    let mut bad_rcpt_schema = full_manifest.clone();
    bad_rcpt_schema["pcc_admission"]["receipt_schema"] = serde_json::json!("noble-pcc-release-receipt/v1");
    assert_eq!(
        verify_package_so_bytes(&so_bytes, &bad_rcpt_schema.to_string(), &pubkey, None)
            .expect_err("legacy pcc_admission.receipt_schema")
            .code,
        "E_RELEASE_RECEIPT_SCHEMA"
    );
}

#[test]
fn lms_envelope_v2_optional_fields_authenticate_without_invented_receipts() {
    let signer = TestLmsSigner::from_seed([0x46u8; 16], *blake3::hash(b"pkg-v2-kp").as_bytes());
    let pubkey = signer.public_key();
    let code: &[u8] = &[0x48, 0x31, 0xC0, 0xC3];
    let so_bytes = build_synthetic_so("v2_kernel", code, &[0xCC, 0xCC], false, false);

    let envelope = sign_boundary_lms_envelope_v2(&signer, 3, &so_bytes, code, 512);
    let envelope_json = serde_json::to_string_pretty(&envelope).expect("v2 envelope json");
    let w = verify_package_so_bytes(&so_bytes, &envelope_json, &pubkey, None)
        .expect("v2 envelope with absent Layer-3 fields MUST authenticate bytes");
    assert!(w.authenticated());
    assert!(!w.admitted());
    assert!(!w.verified());
    assert_eq!(w.status(), AUTHENTICATED_UNREPLAYED_STATUS);
    assert_eq!(w.unverified_text_bytes(), (code.len() + 2) as u64);
    assert_eq!(w.verified_symbol_count(), 0);
    assert_eq!(w.artifact_blake3(), encode_hex(blake3::hash(code).as_bytes()));

    // Absent optional field is distinct from a present zero digest: flipping null -> 32 zero bytes
    // without re-signing MUST fail signature verification.
    let mut zero_claim = envelope.clone();
    zero_claim.claim_id = Some("00".repeat(32));
    assert!(
        verify_package_so_bytes(&so_bytes, &serde_json::to_string(&zero_claim).expect("json"), &pubkey, None).is_err(),
        "inventing an absent claim_id must break the v2 signature"
    );

    // Unknown fields and an unbound .so digest fail closed.
    let mut unknown = serde_json::to_value(&envelope).expect("value");
    unknown["receipt_count"] = serde_json::json!(1);
    assert_eq!(
        verify_package_so_bytes(&so_bytes, &unknown.to_string(), &pubkey, None).expect_err("unknown field").code,
        "E_WITNESS_PACKAGE_PARSE"
    );
    let mut wrong_so = so_bytes.clone();
    wrong_so[0x1000] ^= 0x01;
    assert_eq!(
        verify_package_so_bytes(&wrong_so, &envelope_json, &pubkey, None).expect_err("wrong so digest").code,
        "E_WITNESS_SO_DIGEST_MISMATCH"
    );
}

#[test]
fn p1_2_pt_dynamic_mapped_view_and_forbidden_tags_fail_closed() {
    let signer = TestLmsSigner::from_seed([0x51u8; 16], *blake3::hash(b"p1-2-so-kp").as_bytes());
    let pubkey = signer.public_key();
    let code: &[u8] = &[0x48, 0x31, 0xC0, 0xC3];
    let claim = *blake3::hash(b"p1-2-claim").as_bytes();
    let rcpt_b3 = *blake3::hash(b"p1-2-rcpt").as_bytes();
    let impl_cert_b3 = *blake3::hash(b"p1-2-impl").as_bytes();
    let base_so = build_synthetic_so("test_kernel", code, &[0xCC, 0xCC, 0x90, 0xCC], false, false);

    // Helper: find PT_DYNAMIC phdr offset in `base_so` (index 2 in phdrs: LOAD0, LOAD1, DYNAMIC, GNU_STACK)
    let dyn_ph_off = ELF64_EHDR_SIZE + 2 * usize::from(ELF64_PHENTSIZE);
    let gnu_stack_ph_off = ELF64_EHDR_SIZE + 3 * usize::from(ELF64_PHENTSIZE);
    assert_eq!(u32::from_le_bytes(base_so[dyn_ph_off..dyn_ph_off + 4].try_into().expect("u32")), 2);
    assert_eq!(
        u32::from_le_bytes(base_so[gnu_stack_ph_off..gnu_stack_ph_off + 4].try_into().expect("u32")),
        0x6474_e551
    );

    // (a) Exact #84 P1-2 exploit: split PT_DYNAMIC p_offset (unmapped clean {DT_NULL} at 0x2800)
    //     vs PT_DYNAMIC p_vaddr (mapped inside PT_LOAD at 0x700 containing {DT_NEEDED, DT_INIT, DT_RELA})
    let mut split_so = base_so.clone();
    // Write clean { DT_NULL } at unmapped file offset 0x2800
    split_so[0x2800..0x2900].fill(0);
    // Point PT_DYNAMIC.p_offset to 0x2800 while keeping PT_DYNAMIC.p_vaddr = 0x700
    split_so[dyn_ph_off + 8..dyn_ph_off + 16].copy_from_slice(&0x2800u64.to_le_bytes());
    // Write malicious { DT_NEEDED, DT_INIT, DT_RELA, DT_NULL } at mapped vaddr 0x700
    for (i, (tag, val)) in [(1i64, 1u64), (12, 0x1000), (7, 0x800), (0, 0)].iter().enumerate() {
        let p = 0x700 + i * 16;
        split_so[p..p + 8].copy_from_slice(&tag.to_le_bytes());
        split_so[p + 8..p + 16].copy_from_slice(&val.to_le_bytes());
    }
    let split_env = sign_boundary_lms_envelope(&signer, 1, &split_so, code, rcpt_b3, claim, impl_cert_b3);
    assert_eq!(
        verify_package_so_bytes(&split_so, &serde_json::to_string(&split_env).expect("json"), &pubkey, None)
            .expect_err("split PT_DYNAMIC p_offset vs p_vaddr must fail closed")
            .code,
        "E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH"
    );

    // (a2) PT_DYNAMIC p_memsz != p_filesz -> E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH
    let mut memsz_so = base_so.clone();
    memsz_so[dyn_ph_off + 40..dyn_ph_off + 48].copy_from_slice(&0x120u64.to_le_bytes());
    let memsz_env = sign_boundary_lms_envelope(&signer, 2, &memsz_so, code, rcpt_b3, claim, impl_cert_b3);
    assert_eq!(
        verify_package_so_bytes(&memsz_so, &serde_json::to_string(&memsz_env).expect("json"), &pubkey, None)
            .expect_err("PT_DYNAMIC memsz != filesz must fail closed")
            .code,
        "E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH"
    );

    // (a3) PT_DYNAMIC p_vaddr outside any PT_LOAD -> E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH
    let mut unmapped_so = base_so.clone();
    unmapped_so[dyn_ph_off + 16..dyn_ph_off + 24].copy_from_slice(&0x9000u64.to_le_bytes());
    let unmapped_env = sign_boundary_lms_envelope(&signer, 3, &unmapped_so, code, rcpt_b3, claim, impl_cert_b3);
    assert_eq!(
        verify_package_so_bytes(&unmapped_so, &serde_json::to_string(&unmapped_env).expect("json"), &pubkey, None)
            .expect_err("unmapped PT_DYNAMIC p_vaddr must fail closed")
            .code,
        "E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH"
    );

    // (b) Forbidden dynamic tags: DT_PREINIT_ARRAY, DT_PREINIT_ARRAYSZ, DT_JMPREL, DT_RELR,
    //     DT_RELRSZ, DT_FLAGS(DF_TEXTREL), DT_AUXILIARY, DT_FILTER, DT_AUDIT, DT_DEPAUDIT
    let forbidden_cases: &[(i64, u64, &str)] = &[
        (32, 0x780, "DT_PREINIT_ARRAY"),
        (33, 8, "DT_PREINIT_ARRAYSZ"),
        (23, 0x780, "DT_JMPREL"),
        (36, 0x780, "DT_RELR"),
        (35, 8, "DT_RELRSZ"),
        (30, 0x4, "DT_FLAGS(DF_TEXTREL)"),
        (0x7fff_fffd, 1, "DT_AUXILIARY"),
        (0x7fff_ffff, 1, "DT_FILTER"),
        (0x6fff_fefc, 1, "DT_AUDIT_ABI"),
        (0x6fff_fefb, 1, "DT_DEPAUDIT_ABI"),
        (0x6fff_fef9, 1, "DT_GNU_LIBLIST"),
        (0x6fff_fef8, 1, "DT_GNU_CONFLICT"),
    ];
    for (idx, &(tag, val, label)) in forbidden_cases.iter().enumerate() {
        let mut bad_so = base_so.clone();
        // Overwrite entry 5 (currently DT_NULL) with forbidden tag, and put DT_NULL at entry 6
        let p = 0x700 + 5 * 16;
        bad_so[p..p + 8].copy_from_slice(&tag.to_le_bytes());
        bad_so[p + 8..p + 16].copy_from_slice(&val.to_le_bytes());
        let p_null = 0x700 + 6 * 16;
        bad_so[p_null..p_null + 16].fill(0);
        let q = u32::try_from(4 + idx).expect("small q");
        let env = sign_boundary_lms_envelope(&signer, q, &bad_so, code, rcpt_b3, claim, impl_cert_b3);
        let err = verify_package_so_bytes(&bad_so, &serde_json::to_string(&env).expect("json"), &pubkey, None)
            .expect_err(&format!("{label} must fail closed"));
        assert_eq!(err.code, "E_WITNESS_ELF_DYNAMIC_FORBIDDEN", "{label} got wrong error: {err}");
    }

    // (c) Forbidden PT_INTERP program header -> E_WITNESS_ELF_INTERP_FORBIDDEN
    let mut interp_so = base_so.clone();
    // Append a 5th phdr of type PT_INTERP (3) right after PT_GNU_STACK (space available up to 0x400)
    let interp_ph_off = ELF64_EHDR_SIZE + 4 * usize::from(ELF64_PHENTSIZE);
    interp_so[interp_ph_off..interp_ph_off + 4].copy_from_slice(&3u32.to_le_bytes());
    interp_so[interp_ph_off + 4..interp_ph_off + 8].copy_from_slice(&PF_R.to_le_bytes());
    interp_so[56..58].copy_from_slice(&5u16.to_le_bytes());
    let interp_env = sign_boundary_lms_envelope(&signer, 20, &interp_so, code, rcpt_b3, claim, impl_cert_b3);
    assert_eq!(
        verify_package_so_bytes(&interp_so, &serde_json::to_string(&interp_env).expect("json"), &pubkey, None)
            .expect_err("PT_INTERP must fail closed")
            .code,
        "E_WITNESS_ELF_INTERP_FORBIDDEN"
    );

    // (d) Executable PT_GNU_STACK (PF_R | PF_W | PF_X) -> rejected fail-closed by LoaderImage/ELF audit
    let mut exec_stack_so = base_so;
    exec_stack_so[gnu_stack_ph_off + 4..gnu_stack_ph_off + 8]
        .copy_from_slice(&(PF_R | PF_W | PF_X).to_le_bytes());
    let exec_stack_env = sign_boundary_lms_envelope(&signer, 21, &exec_stack_so, code, rcpt_b3, claim, impl_cert_b3);
    let exec_stack_err = verify_package_so_bytes(
        &exec_stack_so,
        &serde_json::to_string(&exec_stack_env).expect("json"),
        &pubkey,
        None,
    )
    .expect_err("executable PT_GNU_STACK must fail closed");
    assert!(
        exec_stack_err.code == "E_WITNESS_ELF_EXEC_STACK_FORBIDDEN"
            || (exec_stack_err.code == "E_WITNESS_LOADER_IMAGE"
                && exec_stack_err.message.contains("PT_GNU_STACK")),
        "unexpected error for executable PT_GNU_STACK: {exec_stack_err}"
    );
}

#[test]
fn verify_option_b_export_fail_closed_controls() {
    let signer = TestLmsSigner::from_seed([0x66u8; 16], *blake3::hash(b"optb-kp").as_bytes());
    let wrong_signer = TestLmsSigner::from_seed([0x77u8; 16], *blake3::hash(b"optb-wrong").as_bytes());
    let pubkey = signer.public_key();
    let sw_closure = OptionBPinnedBaseClosure::compiled_in_store_world().closure_blake3();
    let manifest_ast_b3 = *blake3::hash(b"optb-ast").as_bytes();
    let manifest = sign_spec_manifest(&signer, 7, sw_closure, manifest_ast_b3);
    let manifest_str = serde_json::to_string_pretty(&manifest).expect("json");
    let real_bytes: &[u8] = &[0x48, 0x31, 0xC0, 0xC3];
    let real_art_hex = encode_hex(blake3::hash(real_bytes).as_bytes());
    let real_ssa_hex = encode_hex(blake3::hash(b"optb-real-ssa").as_bytes());

    // 1. Wrong pubkey fails closed
    let err_pk = verify_option_b_export_standalone(&OptionBStandaloneRequest {
        raw_ndjson: b"{}",
        manifest_json: &manifest_str,
        pubkey: &wrong_signer.public_key(),
        resolved_sw_imports: &[],
        target_theorem: "demo_thm",
        artifact_def_name: "realBytes",
        artifact_len: real_bytes.len(),
        artifact_chunked: false,
        expected_candidate_ssa_blake3: &real_ssa_hex,
        expected_artifact_blake3: &real_art_hex,
        expected_prop_merkle_blake3: None,
        ssa_source: None,
        prog_def_name: None,
        entry_pre_def_name: None,
        spec_def_name: None,
        spec_ast_blake3: None,
        require_spec_verified: false,
        live_replay: None,
    })
    .expect_err("wrong pubkey");
    assert_eq!(err_pk.code, "E_MANIFEST_SIGNATURE_INVALID");

    // 2. Manifest with non-StoreWorld semantics_closure_blake3 fails closed
    let bad_closure_mf = sign_spec_manifest(&signer, 8, *blake3::hash(b"wrong-closure").as_bytes(), *blake3::hash(b"ast").as_bytes());
    let err_cl = verify_option_b_export_standalone(&OptionBStandaloneRequest {
        raw_ndjson: b"{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        manifest_json: &serde_json::to_string(&bad_closure_mf).expect("json"),
        pubkey: &pubkey,
        resolved_sw_imports: &[],
        target_theorem: "demo_thm",
        artifact_def_name: "realBytes",
        artifact_len: real_bytes.len(),
        artifact_chunked: false,
        expected_candidate_ssa_blake3: &real_ssa_hex,
        expected_artifact_blake3: &real_art_hex,
        expected_prop_merkle_blake3: None,
        ssa_source: None,
        prog_def_name: None,
        entry_pre_def_name: None,
        spec_def_name: None,
        spec_ast_blake3: None,
        require_spec_verified: false,
        live_replay: None,
    })
    .expect_err("wrong semantics closure");
    assert_eq!(err_cl.code, "E_RELEASE_OPTB_MANIFEST_MISMATCH");

    // 3. Forbidden axiom `sorryAx` in NDJSON fails closed via noble-pcc `verify_option_b_export`
    let sorry_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"sorryAx\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"demo_thm\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"realBytes\"}}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"PropWrap\"}}\n",
        "{\"ie\":1,\"sort\":0}\n",
        "{\"ie\":2,\"const\":{\"name\":3,\"us\":[]}}\n",
        "{\"ie\":3,\"const\":{\"name\":4,\"us\":[]}}\n",
        "{\"ie\":4,\"app\":{\"fn\":3,\"arg\":2}}\n",
        "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":1}}\n",
        "{\"thm\":{\"name\":2,\"levelParams\":[],\"type\":4,\"value\":1}}\n"
    );
    let dir = TempDir::new("optb");
    let nd_path = dir.write("sorry.ndjson", sorry_ndjson.as_bytes());
    let mf_path = dir.write("manifest.json", manifest_str.as_bytes());
    let out = run_cli(&[
        "verify-option-b-export",
        "--ndjson", nd_path.to_str().expect("utf8"),
        "--manifest", mf_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pubkey.to_hex(),
        "--target-theorem", "demo_thm",
        "--artifact-def", "realBytes",
        "--artifact-len", "4",
        "--artifact-blake3", &real_art_hex,
        "--candidate-ssa-blake3", &real_ssa_hex,
    ]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(parse_stdout_json(&out)["error_code"], "E_OPTB_FORBIDDEN_AXIOM");

    // 4. Empty NDJSON fails closed with E_OPTB_EXPORT_INVALID
    let err_empty = verify_option_b_export_standalone(&OptionBStandaloneRequest {
        raw_ndjson: b"",
        manifest_json: &manifest_str,
        pubkey: &pubkey,
        resolved_sw_imports: &[],
        target_theorem: "demo_thm",
        artifact_def_name: "realBytes",
        artifact_len: real_bytes.len(),
        artifact_chunked: false,
        expected_candidate_ssa_blake3: &real_ssa_hex,
        expected_artifact_blake3: &real_art_hex,
        expected_prop_merkle_blake3: None,
        ssa_source: None,
        prog_def_name: None,
        entry_pre_def_name: None,
        spec_def_name: None,
        spec_ast_blake3: None,
        require_spec_verified: false,
        live_replay: None,
    })
    .expect_err("empty ndjson");
    assert_eq!(err_empty.code, "E_OPTB_EXPORT_INVALID");

    // 5. Protected-namespace injection (`X86_64StoreWorldSem.fake_decl`) fails closed with E_OPTB_UNPINNED_BASE_DECL
    let injected_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"X86_64StoreWorldSem\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"fake_decl\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"demo_thm\"}}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"realBytes\"}}\n",
        "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"PropWrap\"}}\n",
        "{\"ie\":1,\"sort\":0}\n",
        "{\"ie\":2,\"const\":{\"name\":4,\"us\":[]}}\n",
        "{\"ie\":3,\"const\":{\"name\":5,\"us\":[]}}\n",
        "{\"ie\":4,\"app\":{\"fn\":3,\"arg\":2}}\n",
        "{\"def\":{\"name\":2,\"levelParams\":[],\"type\":1,\"value\":1,\"hints\":\"opaque\",\"safety\":\"safe\"}}\n",
        "{\"thm\":{\"name\":3,\"levelParams\":[],\"type\":4,\"value\":1}}\n"
    );
    let err_inj = verify_option_b_export_standalone(&OptionBStandaloneRequest {
        raw_ndjson: injected_ndjson.as_bytes(),
        manifest_json: &manifest_str,
        pubkey: &pubkey,
        resolved_sw_imports: &[],
        target_theorem: "demo_thm",
        artifact_def_name: "realBytes",
        artifact_len: real_bytes.len(),
        artifact_chunked: false,
        expected_candidate_ssa_blake3: &real_ssa_hex,
        expected_artifact_blake3: &real_art_hex,
        expected_prop_merkle_blake3: None,
        ssa_source: None,
        prog_def_name: None,
        entry_pre_def_name: None,
        spec_def_name: None,
        spec_ast_blake3: None,
        require_spec_verified: false,
        live_replay: None,
    })
    .expect_err("protected namespace injection");
    assert_eq!(err_inj.code, "E_OPTB_UNPINNED_BASE_DECL");

    // 6. Duplicate JSON key inside NDJSON line fails closed with E_OPTB_EXPORT_INVALID
    let dup_ndjson = "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}},\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n";
    let err_dup = verify_option_b_export_standalone(&OptionBStandaloneRequest {
        raw_ndjson: dup_ndjson.as_bytes(),
        manifest_json: &manifest_str,
        pubkey: &pubkey,
        resolved_sw_imports: &[],
        target_theorem: "demo_thm",
        artifact_def_name: "realBytes",
        artifact_len: real_bytes.len(),
        artifact_chunked: false,
        expected_candidate_ssa_blake3: &real_ssa_hex,
        expected_artifact_blake3: &real_art_hex,
        expected_prop_merkle_blake3: None,
        ssa_source: None,
        prog_def_name: None,
        entry_pre_def_name: None,
        spec_def_name: None,
        spec_ast_blake3: None,
        require_spec_verified: false,
        live_replay: None,
    })
    .expect_err("duplicate ndjson key");
    assert_eq!(err_dup.code, "E_OPTB_EXPORT_INVALID");

    // 7. Missing target_theorem fails closed immediately with E_OPTB_THEOREM_MISSING (ZERO Sort(0) sentinel)
    let missing_thm_ndjson = "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n";
    let err_missing_thm = verify_option_b_export_standalone(&OptionBStandaloneRequest {
        raw_ndjson: missing_thm_ndjson.as_bytes(),
        manifest_json: &manifest_str,
        pubkey: &pubkey,
        resolved_sw_imports: &[],
        target_theorem: "demo_thm",
        artifact_def_name: "realBytes",
        artifact_len: real_bytes.len(),
        artifact_chunked: false,
        expected_candidate_ssa_blake3: &real_ssa_hex,
        expected_artifact_blake3: &real_art_hex,
        expected_prop_merkle_blake3: None,
        ssa_source: None,
        prog_def_name: None,
        entry_pre_def_name: None,
        spec_def_name: None,
        spec_ast_blake3: None,
        require_spec_verified: false,
        live_replay: None,
    })
    .expect_err("missing target theorem");
    assert_eq!(err_missing_thm.code, "E_OPTB_THEOREM_MISSING");
}

#[test]
fn p0_1_option_b_decoy_a_spoofed_and_unpinned_cli_fail_closed() {
    let signer = TestLmsSigner::from_seed([0x69u8; 16], *blake3::hash(b"p0-1-kp").as_bytes());
    let pubkey = signer.public_key();
    let sw_closure = OptionBPinnedBaseClosure::compiled_in_store_world().closure_blake3();
    let ast_b3 = *blake3::hash(b"decoy-target-ast").as_bytes();
    let manifest = sign_spec_manifest(&signer, 9, sw_closure, ast_b3);
    let manifest_str = serde_json::to_string_pretty(&manifest).expect("json");

    // Exact #84 P0-1 attack payload:
    // - `def a_spoofed : List UInt8 := [0xde, 0xad, 0xbe, 0xef]` (sorts lexicographically before `realBytes`)
    // - `def realBytes : List UInt8 := [0x48, 0x31, 0xC0, 0xC3]`
    // - `def noble_optb_artifact_blake3 := blake3([0xde, 0xad, 0xbe, 0xef])`
    // - `def noble_optb_candidate_ssa_blake3 := <spoofed>`
    // - `thm T : PropWrap realBytes` (references `realBytes`, NEVER `a_spoofed`!)
    let spoofed_bytes: &[u8] = &[0xde, 0xad, 0xbe, 0xef];
    let spoofed_art_hex = encode_hex(blake3::hash(spoofed_bytes).as_bytes());
    let spoofed_ssa_hex = encode_hex(blake3::hash(b"spoofed-ssa").as_bytes());
    let real_art_b3 = *blake3::hash(&[0x48, 0x31, 0xC0, 0xC3]).as_bytes();
    let real_art_hex = encode_hex(&real_art_b3);
    let decoy_ndjson = format!(
        concat!(
            "{{\"meta\":{{\"format\":{{\"version\":\"3.1.0\"}}}}}}\n",
            "{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"T\"}}}}\n",
            "{{\"in\":2,\"str\":{{\"pre\":0,\"str\":\"realBytes\"}}}}\n",
            "{{\"in\":3,\"str\":{{\"pre\":0,\"str\":\"a_spoofed\"}}}}\n",
            "{{\"in\":4,\"str\":{{\"pre\":0,\"str\":\"PropWrap\"}}}}\n",
            "{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"noble_optb_artifact_blake3\"}}}}\n",
            "{{\"in\":6,\"str\":{{\"pre\":0,\"str\":\"noble_optb_candidate_ssa_blake3\"}}}}\n",
            "{{\"in\":7,\"str\":{{\"pre\":0,\"str\":\"String\"}}}}\n",
            "{{\"in\":8,\"str\":{{\"pre\":0,\"str\":\"List\"}}}}\n",
            "{{\"in\":9,\"str\":{{\"pre\":0,\"str\":\"UInt8\"}}}}\n",
            "{{\"ie\":1,\"sort\":0}}\n",
            "{{\"ie\":2,\"const\":{{\"name\":2,\"us\":[]}}}}\n",
            "{{\"ie\":3,\"const\":{{\"name\":4,\"us\":[]}}}}\n",
            "{{\"ie\":4,\"app\":{{\"fn\":3,\"arg\":2}}}}\n",
            "{{\"ie\":5,\"const\":{{\"name\":7,\"us\":[]}}}}\n",
            "{{\"ie\":6,\"strVal\":\"{spoofed_art_hex}\"}}\n",
            "{{\"ie\":7,\"strVal\":\"{spoofed_ssa_hex}\"}}\n",
            "{{\"ie\":8,\"const\":{{\"name\":8,\"us\":[]}}}}\n",
            "{{\"ie\":9,\"const\":{{\"name\":9,\"us\":[]}}}}\n",
            "{{\"ie\":10,\"app\":{{\"fn\":8,\"arg\":9}}}}\n",
            "{{\"def\":{{\"name\":3,\"levelParams\":[],\"type\":10,\"value\":1,\"hints\":\"opaque\",\"safety\":\"safe\"}}}}\n",
            "{{\"def\":{{\"name\":2,\"levelParams\":[],\"type\":10,\"value\":1,\"hints\":\"opaque\",\"safety\":\"safe\"}}}}\n",
            "{{\"def\":{{\"name\":5,\"levelParams\":[],\"type\":5,\"value\":6,\"hints\":\"opaque\",\"safety\":\"safe\"}}}}\n",
            "{{\"def\":{{\"name\":6,\"levelParams\":[],\"type\":5,\"value\":7,\"hints\":\"opaque\",\"safety\":\"safe\"}}}}\n",
            "{{\"thm\":{{\"name\":1,\"levelParams\":[],\"type\":4,\"value\":1}}}}\n"
        ),
        spoofed_art_hex = spoofed_art_hex,
        spoofed_ssa_hex = spoofed_ssa_hex,
    );

    let dir = TempDir::new("p0-1");
    let nd_path = dir.write("spoofed.ndjson", decoy_ndjson.as_bytes());
    let mf_path = dir.write("real.manifest.json", manifest_str.as_bytes());
    let pk_hex = pubkey.to_hex();

    // 1. CLI omitting consumer-pinned artifact/SSA flags fails closed with exit code 2 (E_USAGE)
    let omitted = run_cli(&[
        "verify-option-b-export",
        "--ndjson", nd_path.to_str().expect("utf8"),
        "--manifest", mf_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
        "--target-theorem", "T",
    ]);
    assert_eq!(omitted.status.code(), Some(2));
    assert_eq!(parse_stdout_json(&omitted)["error_code"], "E_USAGE");

    // 2. CLI passing decoy `--artifact-def a_spoofed` + spoofed metadata fails closed with
    //    E_OPTB_ARTIFACT_DEF_UNREFERENCED because `T` only references `realBytes`!
    let decoy_cli = run_cli(&[
        "verify-option-b-export",
        "--ndjson", nd_path.to_str().expect("utf8"),
        "--manifest", mf_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
        "--target-theorem", "T",
        "--artifact-def", "a_spoofed",
        "--artifact-len", "4",
        "--artifact-blake3", &spoofed_art_hex,
        "--candidate-ssa-blake3", &spoofed_ssa_hex,
    ]);
    assert_eq!(decoy_cli.status.code(), Some(1));
    assert_eq!(parse_stdout_json(&decoy_cli)["error_code"], "E_OPTB_ARTIFACT_DEF_UNREFERENCED");

    // 3. Direct library call `verify_option_b_export_with_binding` with unreferenced `a_spoofed`
    //    also fails closed with E_OPTB_ARTIFACT_DEF_UNREFERENCED!
    let spoofed_art_b3 = *blake3::hash(spoofed_bytes).as_bytes();
    let direct_binding = OptionBTargetBinding {
        spec_id: *blake3::hash(b"witness-test-spec-id").as_bytes(),
        contract_id: *blake3::hash(b"witness-test-contract-id").as_bytes(),
        abi_id: *blake3::hash(b"witness-test-abi-id").as_bytes(),
        candidate_ssa_blake3: *blake3::hash(b"spoofed-ssa").as_bytes(),
        artifact_blake3: spoofed_art_b3,
        theorem_name: "T".to_string(),
        expected_defs: vec![OptionBExpectedDef {
            name: "a_spoofed".to_string(),
            expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                is_chunked_list: false,
                expected_blake3: spoofed_art_b3,
                expected_len: 4,
            },
        }],
    };
    let expected_prop = OptionBExprAst::app(
        OptionBExprAst::Const("PropWrap".to_string()),
        OptionBExprAst::Const("realBytes".to_string()),
    );
    let err_direct = verify_option_b_export_with_binding(
        decoy_ndjson.as_bytes(),
        &manifest_str,
        &pubkey,
        &[],
        &direct_binding,
        &expected_prop,
        None,
    )
    .expect_err("unreferenced decoy def must fail closed in verify_option_b_export_with_binding");
    assert_eq!(err_direct.code, "E_OPTB_ARTIFACT_DEF_UNREFERENCED");

    // 4. Mismatched `--expected-prop-merkle` fails closed with E_RELEASE_OPTB_MANIFEST_MISMATCH
    let wrong_merkle_hex = encode_hex(blake3::hash(b"wrong-prop-merkle").as_bytes());
    let err_merkle = verify_option_b_export_standalone(&OptionBStandaloneRequest {
        raw_ndjson: decoy_ndjson.as_bytes(),
        manifest_json: &manifest_str,
        pubkey: &pubkey,
        resolved_sw_imports: &[],
        target_theorem: "T",
        artifact_def_name: "realBytes",
        artifact_len: 4,
        artifact_chunked: false,
        expected_candidate_ssa_blake3: &spoofed_ssa_hex,
        expected_artifact_blake3: &real_art_hex,
        expected_prop_merkle_blake3: Some(&wrong_merkle_hex),
        ssa_source: None,
        prog_def_name: None,
        entry_pre_def_name: None,
        spec_def_name: None,
        spec_ast_blake3: None,
        require_spec_verified: false,
        live_replay: None,
    })
    .expect_err("mismatched expected_prop_merkle must fail closed");
    assert_eq!(err_merkle.code, "E_RELEASE_OPTB_MANIFEST_MISMATCH");
}

#[test]
fn verify_receipt_tampered_digest_and_manifest_binding_negatives() {
    let signer = TestLmsSigner::from_seed([0x88u8; 16], *blake3::hash(b"rcpt-neg-kp").as_bytes());
    let pubkey = signer.public_key();
    let pk_hex = pubkey.to_hex();
    let art = *blake3::hash(b"neg-art").as_bytes();
    let claim = *blake3::hash(b"neg-claim").as_bytes();
    let closure_a = *blake3::hash(b"closure-a").as_bytes();
    let closure_b = *blake3::hash(b"closure-b").as_bytes();
    let rcpt = build_valid_v2_receipt_json("option_b_verified_export", art, claim, closure_a, closure_a);

    let mut tampered = rcpt.clone();
    tampered["receipt_blake3"] = serde_json::json!(encode_hex(blake3::hash(b"forged").as_bytes()));
    let base_opts = ReceiptCheckOptions {
        expected_claim_id_hex: None,
        expected_artifact_blake3_hex: None,
        manifest_json: None,
        lms_pubkey_hex: None,
        resolved_sw_imports: &[],
    };
    assert_eq!(verify_receipt_json(&tampered.to_string(), &base_opts).expect_err("tampered digest").code, "E_RELEASE_RECEIPT_TAMPERED");

    let wrong_manifest = serde_json::to_string(&sign_spec_manifest(&signer, 9, closure_b, *blake3::hash(b"ast").as_bytes())).expect("json");
    let err_no_pk = verify_receipt_json(
        &rcpt.to_string(),
        &ReceiptCheckOptions { manifest_json: Some(&wrong_manifest), ..base_opts.clone() },
    )
    .expect_err("manifest without pubkey");
    assert_eq!(err_no_pk.code, "E_WITNESS_MISSING_LMS_PUBKEY");

    let err_cl = verify_receipt_json(
        &rcpt.to_string(),
        &ReceiptCheckOptions {
            manifest_json: Some(&wrong_manifest),
            lms_pubkey_hex: Some(&pk_hex),
            ..base_opts
        },
    )
    .expect_err("mismatched closure");
    assert_eq!(err_cl.code, "E_WITNESS_MANIFEST_CLOSURE_MISMATCH");
}

#[test]
fn cli_rejects_unknown_flags_and_missing_required_args() {
    let u = run_cli(&["unknown-cmd"]);
    assert_eq!(u.status.code(), Some(2));
    assert_eq!(parse_stdout_json(&u)["error_code"], "E_USAGE");

    let bad_flag = run_cli(&["verify-receipt", "--receipt", Path::new("x.json").to_str().expect("utf8"), "--typo-flag"]);
    assert_eq!(bad_flag.status.code(), Some(2));
    assert_eq!(parse_stdout_json(&bad_flag)["error_code"], "E_USAGE");
}

fn test_elf_sysv_hash(name: &[u8]) -> u32 {
    let mut h = 0u32;
    for &b in name {
        h = h.wrapping_shl(4).wrapping_add(u32::from(b));
        let g = h & 0xf000_0000;
        if g != 0 {
            h ^= g >> 24;
        }
        h &= !g;
    }
    h
}

type MultiSymEntry<'a> = (&'a str, &'a [u8], u8, Option<(u64, u64)>);

/// Build a sectionless (`e_shnum = 0`) multi-symbol `ET_DYN` `.so` matching `libnoble_crypto.so`
/// layout: `PT_LOAD(R)` at 0x0, `PT_LOAD(RX)` at 0x1000, `PT_DYNAMIC`, and NX `PT_GNU_STACK`.
fn build_multisymbol_so(
    entries: &[MultiSymEntry<'_>],
    inter_gap: &[u8],
) -> (Vec<u8>, Vec<u8>) {
    let page_size = 0x1000usize;
    let mut text = Vec::new();
    let mut layout: Vec<(String, u64, u64, u8)> = Vec::new();
    for (i, &(name, code, st_info, override_range)) in entries.iter().enumerate() {
        if i > 0 {
            text.extend_from_slice(inter_gap);
        }
        let default_vaddr = (page_size + text.len()) as u64;
        let default_size = code.len() as u64;
        let (vaddr, size) = override_range.unwrap_or((default_vaddr, default_size));
        text.extend_from_slice(code);
        layout.push((name.to_string(), vaddr, size, st_info));
    }

    let mut dynstr = vec![0u8];
    let mut str_offs = Vec::new();
    for (name, _, _, _) in &layout {
        str_offs.push(u32::try_from(dynstr.len()).expect("fits"));
        dynstr.extend_from_slice(name.as_bytes());
        dynstr.push(0);
    }

    let nsyms = 1 + layout.len();
    let mut dynsym = vec![0u8; nsyms * 24];
    for (i, &(_, vaddr, size, st_info)) in layout.iter().enumerate() {
        let base = (i + 1) * 24;
        dynsym[base..base + 4].copy_from_slice(&str_offs[i].to_le_bytes());
        dynsym[base + 4] = st_info;
        dynsym[base + 6..base + 8].copy_from_slice(&1u16.to_le_bytes());
        dynsym[base + 8..base + 16].copy_from_slice(&vaddr.to_le_bytes());
        dynsym[base + 16..base + 24].copy_from_slice(&size.to_le_bytes());
    }

    let nbucket = 17usize;
    let nchain = nsyms;
    let mut buckets = vec![0u32; nbucket];
    let mut chains = vec![0u32; nchain];
    for (i, (name, _, _, _)) in layout.iter().enumerate() {
        let sym_idx = u32::try_from(i + 1).expect("fits");
        let b = (test_elf_sysv_hash(name.as_bytes()) as usize) % nbucket;
        chains[i + 1] = buckets[b];
        buckets[b] = sym_idx;
    }
    let mut hash_buf = Vec::with_capacity((2 + nbucket + nchain) * 4);
    hash_buf.extend_from_slice(&u32::try_from(nbucket).expect("fits").to_le_bytes());
    hash_buf.extend_from_slice(&u32::try_from(nchain).expect("fits").to_le_bytes());
    for b in buckets {
        hash_buf.extend_from_slice(&b.to_le_bytes());
    }
    for c in chains {
        hash_buf.extend_from_slice(&c.to_le_bytes());
    }

    let align8 = |v: usize| (v + 7) & !7;
    let phoff = ELF64_EHDR_SIZE;
    let hash_off = align8(phoff + 4 * usize::from(ELF64_PHENTSIZE));
    let dynsym_off = align8(hash_off + hash_buf.len());
    let dynstr_off = align8(dynsym_off + dynsym.len());
    let dynamic_off = align8(dynstr_off + dynstr.len());
    let dyn_entries: [(i64, u64); 6] = [
        (4, hash_off as u64),
        (5, dynstr_off as u64),
        (6, dynsym_off as u64),
        (10, dynstr.len() as u64),
        (11, 24),
        (0, 0),
    ];
    let dyn_sz = dyn_entries.len() * 16;
    let ro_sz = dynamic_off + dyn_sz;
    assert!(ro_sz <= page_size);

    let mut img = vec![0u8; page_size + text.len()];
    img[0..4].copy_from_slice(&ELF_MAGIC);
    img[4] = ELFCLASS64;
    img[5] = ELFDATA2LSB;
    img[6] = EV_CURRENT;
    img[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
    img[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    img[20..24].copy_from_slice(&u32::from(EV_CURRENT).to_le_bytes());
    img[32..40].copy_from_slice(&(phoff as u64).to_le_bytes());
    img[52..54].copy_from_slice(&u16::try_from(ELF64_EHDR_SIZE).expect("fits").to_le_bytes());
    img[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
    img[56..58].copy_from_slice(&4u16.to_le_bytes());

    let phdrs: [(u32, u32, u64, u64, u64, u64); 4] = [
        (1, PF_R, 0, 0, ro_sz as u64, page_size as u64),
        (1, PF_R | PF_X, page_size as u64, page_size as u64, text.len() as u64, page_size as u64),
        (2, PF_R, dynamic_off as u64, dynamic_off as u64, dyn_sz as u64, 8),
        (0x6474_e551, PF_R | PF_W, 0, 0, 0, 16),
    ];
    for (idx, (p_type, p_flags, p_off, p_vaddr, p_sz, p_align)) in phdrs.iter().enumerate() {
        let b = phoff + idx * usize::from(ELF64_PHENTSIZE);
        img[b..b + 4].copy_from_slice(&p_type.to_le_bytes());
        img[b + 4..b + 8].copy_from_slice(&p_flags.to_le_bytes());
        img[b + 8..b + 16].copy_from_slice(&p_off.to_le_bytes());
        img[b + 16..b + 24].copy_from_slice(&p_vaddr.to_le_bytes());
        img[b + 24..b + 32].copy_from_slice(&p_vaddr.to_le_bytes());
        img[b + 32..b + 40].copy_from_slice(&p_sz.to_le_bytes());
        img[b + 40..b + 48].copy_from_slice(&p_sz.to_le_bytes());
        img[b + 48..b + 56].copy_from_slice(&p_align.to_le_bytes());
    }
    img[hash_off..hash_off + hash_buf.len()].copy_from_slice(&hash_buf);
    img[dynsym_off..dynsym_off + dynsym.len()].copy_from_slice(&dynsym);
    img[dynstr_off..dynstr_off + dynstr.len()].copy_from_slice(&dynstr);
    for (i, (tag, val)) in dyn_entries.iter().enumerate() {
        let p = dynamic_off + i * 16;
        img[p..p + 8].copy_from_slice(&tag.to_le_bytes());
        img[p + 8..p + 16].copy_from_slice(&val.to_le_bytes());
    }
    img[page_size..page_size + text.len()].copy_from_slice(&text);
    (img, text)
}

#[test]
fn p1_3_multisymbol_so_dynsym_ifunc_bounds_and_gap_controls() {
    let signer = TestLmsSigner::from_seed([0x91u8; 16], *blake3::hash(b"p1-3-kp").as_bytes());
    let pubkey = signer.public_key();
    let claim = *blake3::hash(b"p1-3-claim").as_bytes();
    let rcpt = *blake3::hash(b"p1-3-rcpt").as_bytes();
    let cert = *blake3::hash(b"p1-3-cert").as_bytes();
    let sym_a: &[u8] = &[0x48, 0x31, 0xC0, 0xC3]; // xor rax, rax; ret
    let sym_b: &[u8] = &[0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3]; // mov eax, 42; ret

    // 1. Multi-symbol .so positive pass (detached full-PF_X AND per-symbol --symbol override)
    let (good_so, good_text) = build_multisymbol_so(
        &[("sym_a", sym_a, 0x12, None), ("sym_b", sym_b, 0x12, None)],
        &[0xCC; 12],
    );
    let env_all = serde_json::to_string(&sign_boundary_lms_envelope(&signer, 1, &good_so, &good_text, rcpt, claim, cert)).expect("json");
    let w_all = verify_package_so_bytes(&good_so, &env_all, &pubkey, None).expect("multi-symbol detached pass");
    assert_eq!(w_all.unverified_text_bytes(), good_text.len() as u64);
    assert_eq!(w_all.verified_text_bytes(), good_text.len());

    let env_b = serde_json::to_string(&sign_boundary_lms_envelope(&signer, 2, &good_so, sym_b, rcpt, claim, cert)).expect("json");
    let w_b = verify_package_so_bytes(&good_so, &env_b, &pubkey, Some("sym_b")).expect("multi-symbol --symbol sym_b pass");
    assert_eq!(w_b.unverified_text_bytes(), good_text.len() as u64);
    assert_eq!(w_b.verified_text_bytes(), sym_b.len());

    // Wrong symbol digest and missing symbol fail closed
    assert_eq!(
        verify_package_so_bytes(&good_so, &env_b, &pubkey, Some("sym_a")).expect_err("wrong symbol hash").code,
        "E_WITNESS_SO_TEXT_MISMATCH"
    );
    assert_eq!(
        verify_package_so_bytes(&good_so, &env_b, &pubkey, Some("nonexistent")).expect_err("missing symbol").code,
        "E_WITNESS_SYMBOL_EXTRACT"
    );

    // 2. STT_GNU_IFUNC (st_info = STB_GLOBAL | STT_GNU_IFUNC = 0x1A) MUST fail closed
    let (ifunc_so, ifunc_text) = build_multisymbol_so(
        &[("sym_a", sym_a, 0x12, None), ("sym_b", sym_b, 0x1A, None)],
        &[0xCC; 12],
    );
    let env_ifunc = serde_json::to_string(&sign_boundary_lms_envelope(&signer, 3, &ifunc_so, &ifunc_text, rcpt, claim, cert)).expect("json");
    assert_eq!(
        verify_package_so_bytes(&ifunc_so, &env_ifunc, &pubkey, None).expect_err("IFUNC must fail closed").code,
        "E_WITNESS_ELF_IFUNC_FORBIDDEN"
    );
    let env_ifunc_a = serde_json::to_string(&sign_boundary_lms_envelope(&signer, 4, &ifunc_so, sym_a, rcpt, claim, cert)).expect("json");
    assert_eq!(
        verify_package_so_bytes(&ifunc_so, &env_ifunc_a, &pubkey, Some("sym_a")).expect_err("IFUNC with --symbol must fail closed").code,
        "E_WITNESS_ELF_IFUNC_FORBIDDEN"
    );

    // 3. Out-of-bounds st_value (below PF_X, past PF_X end, overflow, st_size == 0) MUST fail closed
    for (q, override_range, label) in [
        (5u32, (0x0800u64, sym_b.len() as u64), "st_value below PF_X"),
        (6u32, (0x1010u64, 0x200u64), "st_value + st_size past PF_X"),
        (7u32, (u64::MAX - 2, 16u64), "st_value + st_size overflow"),
        (8u32, (0x1010u64, 0u64), "st_size == 0"),
    ] {
        let (oob_so, oob_text) = build_multisymbol_so(
            &[("sym_a", sym_a, 0x12, None), ("sym_b", sym_b, 0x12, Some(override_range))],
            &[0xCC; 12],
        );
        let env_oob = serde_json::to_string(&sign_boundary_lms_envelope(&signer, q, &oob_so, &oob_text, rcpt, claim, cert)).expect("json");
        assert_eq!(
            verify_package_so_bytes(&oob_so, &env_oob, &pubkey, None).expect_err(label).code,
            "E_WITNESS_ELF_SYMBOL_BOUNDS",
            "case `{label}`"
        );
    }

    // 4. Unverified gap inside PF_X (non-0xCC/0x90 byte AND > 63 B padding gap) MUST fail closed
    let (bad_gap_so, bad_gap_text) = build_multisymbol_so(
        &[("sym_a", sym_a, 0x12, None), ("sym_b", sym_b, 0x12, None)],
        &[0xCC, 0xCC, 0xC3, 0xCC],
    );
    let env_bad_gap = serde_json::to_string(&sign_boundary_lms_envelope(&signer, 9, &bad_gap_so, &bad_gap_text, rcpt, claim, cert)).expect("json");
    assert_eq!(
        verify_package_so_bytes(&bad_gap_so, &env_bad_gap, &pubkey, None).expect_err("non-padding byte in PF_X gap").code,
        "E_WITNESS_UNVERIFIED_EXEC_BYTES"
    );

    let (wide_gap_so, wide_gap_text) = build_multisymbol_so(
        &[("sym_a", sym_a, 0x12, None), ("sym_b", sym_b, 0x12, None)],
        &[0xCC; 64],
    );
    let env_wide_gap = serde_json::to_string(&sign_boundary_lms_envelope(&signer, 10, &wide_gap_so, &wide_gap_text, rcpt, claim, cert)).expect("json");
    assert_eq!(
        verify_package_so_bytes(&wide_gap_so, &env_wide_gap, &pubkey, None).expect_err(">63 B padding gap in PF_X").code,
        "E_WITNESS_UNVERIFIED_EXEC_BYTES"
    );
}

#[test]
fn audit_w13_p0_1_dt_gnu_hash_shadowed_ifunc_and_shn_abs_fail_closed() {
    let signer = TestLmsSigner::from_seed([0x99u8; 16], *blake3::hash(b"audit-w13-p0-1-kp").as_bytes());
    let pubkey = signer.public_key();
    let claim = *blake3::hash(b"audit-w13-p0-1-claim").as_bytes();
    let rcpt = *blake3::hash(b"audit-w13-p0-1-rcpt").as_bytes();
    let cert = *blake3::hash(b"audit-w13-p0-1-cert").as_bytes();
    let code_a: &[u8] = &[0x48, 0x31, 0xC0, 0xC3];
    let (base_so, base_text) = build_multisymbol_so(&[("fn_clean", code_a, 0x12, None)], &[]);

    // (a) Inject DT_GNU_HASH (0x6ffffef5) + shadowed dynsym[nchain] STT_GNU_IFUNC (0x1a)
    //     into PT_DYNAMIC (re-signing the outer LMS envelope) -> E_WITNESS_ELF_DYNAMIC_FORBIDDEN!
    let mut gnu_hash_so = base_so.clone();
    // Locate PT_DYNAMIC phdr (entry index 2: phoff=64, phentsize=56 -> base = 64 + 2*56 = 176)
    let dyn_phdr = ELF64_EHDR_SIZE + 2 * usize::from(ELF64_PHENTSIZE);
    let dyn_off = u64::from_le_bytes(gnu_hash_so[dyn_phdr + 8..dyn_phdr + 16].try_into().expect("8")) as usize;
    let dyn_sz = u64::from_le_bytes(gnu_hash_so[dyn_phdr + 32..dyn_phdr + 40].try_into().expect("8")) as usize;
    // Grow PT_DYNAMIC + RO PT_LOAD by 16 bytes to append DT_GNU_HASH before DT_NULL, plus a shadowed dynsym entry
    let new_dyn_sz = (dyn_sz + 16) as u64;
    gnu_hash_so[dyn_phdr + 32..dyn_phdr + 40].copy_from_slice(&new_dyn_sz.to_le_bytes());
    gnu_hash_so[dyn_phdr + 40..dyn_phdr + 48].copy_from_slice(&new_dyn_sz.to_le_bytes());
    let ro_phdr = ELF64_EHDR_SIZE;
    let new_ro_sz = (dyn_off + dyn_sz + 40) as u64;
    gnu_hash_so[ro_phdr + 32..ro_phdr + 40].copy_from_slice(&new_ro_sz.to_le_bytes());
    gnu_hash_so[ro_phdr + 40..ro_phdr + 48].copy_from_slice(&new_ro_sz.to_le_bytes());
    // Overwrite old DT_NULL at dyn_off + dyn_sz - 16 with DT_GNU_HASH (0x6ffffef5)
    let gnu_hash_slot = dyn_off + dyn_sz - 16;
    let dt_gnu_hash_tag: i64 = 0x6fff_fef5;
    gnu_hash_so[gnu_hash_slot..gnu_hash_slot + 8].copy_from_slice(&dt_gnu_hash_tag.to_le_bytes());
    gnu_hash_so[gnu_hash_slot + 8..gnu_hash_slot + 16].copy_from_slice(&0x200u64.to_le_bytes());
    // Write new DT_NULL right after
    gnu_hash_so[gnu_hash_slot + 16..gnu_hash_slot + 32].fill(0);
    // Write a shadowed dynsym[nchain] STT_GNU_IFUNC entry immediately after PT_DYNAMIC inside RO page
    let shadow_off = dyn_off + dyn_sz + 16;
    gnu_hash_so[shadow_off + 4] = 0x1a; // STB_GLOBAL | STT_GNU_IFUNC
    let env_gnu = serde_json::to_string(&sign_boundary_lms_envelope(&signer, 1, &gnu_hash_so, &base_text, rcpt, claim, cert)).expect("json");
    assert_eq!(
        verify_package_so_bytes(&gnu_hash_so, &env_gnu, &pubkey, None)
            .expect_err("DT_GNU_HASH + shadowed IFUNC must be rejected by strict allowlist")
            .code,
        "E_WITNESS_ELF_DYNAMIC_FORBIDDEN"
    );

    // (b) Patch dynsym[1].st_shndx to SHN_ABS (0xfff1 >= SHN_LORESERVE 0xff00) -> E_WITNESS_ELF_SYMBOL_BOUNDS!
    let mut shn_abs_so = base_so;
    let mut dynsym_off = 0usize;
    for i in 0..(dyn_sz / 16) {
        let p = dyn_off + i * 16;
        let tag = i64::from_le_bytes(shn_abs_so[p..p + 8].try_into().expect("8"));
        let val = u64::from_le_bytes(shn_abs_so[p + 8..p + 16].try_into().expect("8"));
        if tag == 6 { dynsym_off = val as usize; break; }
    }
    assert!(dynsym_off > 0);
    shn_abs_so[dynsym_off + 24 + 6..dynsym_off + 24 + 8].copy_from_slice(&0xfff1u16.to_le_bytes());
    let env_abs = serde_json::to_string(&sign_boundary_lms_envelope(&signer, 2, &shn_abs_so, &base_text, rcpt, claim, cert)).expect("json");
    assert_eq!(
        verify_package_so_bytes(&shn_abs_so, &env_abs, &pubkey, None)
            .expect_err("SHN_ABS st_shndx >= 0xff00 must fail closed")
            .code,
        "E_WITNESS_ELF_SYMBOL_BOUNDS"
    );
}

fn format_lean_byte_list(bytes: &[u8]) -> String {
    let items: Vec<String> = bytes.iter().map(|b| format!("0x{b:02x}")).collect();
    format!("[{}]", items.join(", "))
}

fn export_real_lean_store_world_optb_ndjson(
    base_olean_dir: &Path,
    work_dir: &Path,
    mod_name: &str,
    lean_src: &str,
    roots: &[&str],
) -> Vec<u8> {
    let lean_path = work_dir.join(format!("{mod_name}.lean"));
    let olean_path = work_dir.join(format!("{mod_name}.olean"));
    fs::write(&lean_path, lean_src).expect("write StoreWorld lean src");
    let lean_dir = Path::new(DEFAULT_LEAN_BIN).parent().expect("lean parent");
    let leanexport_bin = lean_dir.join("leanexport");
    let combined_lean_path = format!("{}:{}", work_dir.display(), base_olean_dir.display());
    let st = Command::new(DEFAULT_LEAN_BIN)
        .env("LEAN_PATH", &combined_lean_path)
        .arg("-R")
        .arg(work_dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&lean_path)
        .output()
        .expect("run lean 4.35 on StoreWorld module");
    assert!(
        st.status.success(),
        "lean failed on {mod_name}: {}\n{}",
        String::from_utf8_lossy(&st.stdout),
        String::from_utf8_lossy(&st.stderr)
    );
    let mut cmd = Command::new(&leanexport_bin);
    cmd.env("LEAN_PATH", &combined_lean_path).arg(mod_name).arg("--");
    for r in roots {
        cmd.arg(r);
    }
    let exp = cmd.output().expect("run leanexport on StoreWorld module");
    assert!(
        exp.status.success(),
        "leanexport failed on {mod_name}: {}",
        String::from_utf8_lossy(&exp.stderr)
    );
    exp.stdout
}

#[test]
fn c1_redefined_prog_backdoor_rejected_fail_closed() {
    use noble_pcc::release::option_b_sandbox::{
        E_OPTB_EXPECTED_DEF_VALUE_MISMATCH, E_OPTB_SPEC_BINDING_DISCONNECTED,
        E_OPTB_SPEC_VERIFICATION_REQUIRED, E_OPTB_UNBOUND_NONBASE_CONST,
    };
    use noble_ssa_ast::{parse_store_world_ssa_with_resolver, BuiltinCalleeResolver};
    use noble_witness_check::WitnessVerificationDepth;

    // 1. Stage pinned X86_64StoreWorldSem base .oleans into a closure-keyed temp cache dir
    //    (zero .oleans ever written into repo; parallel wave compilation on cold cache).
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root");
    let proof_dir = repo_root.join("verification/gpu-lower/proofs");
    let sw_closure = OptionBPinnedBaseClosure::compiled_in_store_world().closure_blake3();
    let closure_tag = &encode_hex(&sw_closure)[..16];
    let base_dir = std::env::temp_dir().join(format!("noble-witness-sw-base-cache-{closure_tag}"));
    fs::create_dir_all(&base_dir).expect("mkdir sw_base cache");
    let dir = TempDir::new("c1-h1-optb");
    let work_dir = dir.path.join("work");
    fs::create_dir_all(&work_dir).expect("mkdir work");
    let compile_one = |module: &str, base: &Path, proofs: &Path| {
        let out = base.join(format!("{module}.olean"));
        if out.exists() {
            return;
        }
        let tmp_out = base.join(format!("{module}.{}.tmp.olean", std::process::id()));
        let src = proofs.join(format!("{module}.lean"));
        let st = Command::new(DEFAULT_LEAN_BIN)
            .env("LEAN_PATH", base)
            .arg("-R")
            .arg(proofs)
            .arg("-o")
            .arg(&tmp_out)
            .arg(&src)
            .output()
            .expect("compile base module");
        assert!(
            st.status.success(),
            "base module `{module}` failed: {}",
            String::from_utf8_lossy(&st.stderr)
        );
        let _ = fs::rename(&tmp_out, &out);
    };
    for module in [
        "NobleMemSem",
        "X86_64MemSem",
        "X86_64LoopInv",
        "X86_64Avx2Sem",
        "X86_64Fnv1aSem",
        "X86_64MemEqSem",
        "X86_64CksumSem",
        "X86_64RespIndexSem",
        "X86_64CallLinkSem",
        "X86_64StoreWorldSem",
    ] {
        compile_one(module, &base_dir, &proof_dir);
    }

    // 2. Parse a genuine .nssa program to derive its alpha-normalized candidate_ssa_blake3
    //    and exact StoreWorldProg fields (`num_slots`, `frame_bytes`, `ret_slot`).
    let ssa_src = concat!(
        "@pre writable_const 0 64\n",
        "fn c1_demo_kernel(buf.u8 %dst, %a: i64, %b: i64, %c: i64) -> i64 {\n",
        "  %k = const 42\n",
        "  %r = i64.add %a, %k\n",
        "  ret %r\n",
        "}\n",
    );
    let ssa_path = dir.write("c1_demo_kernel.nssa", ssa_src.as_bytes());
    let parsed = parse_store_world_ssa_with_resolver(
        ssa_src,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .expect("parse c1_demo_kernel.nssa");
    let genuine_ssa_hex = parsed.ssa_blake3().to_string();
    let has_world_lean = if parsed.entry_pre().has_world_token { "Bool.true" } else { "Bool.false" };

    let artifact_bytes: &[u8] = &[0x48, 0x31, 0xC0, 0xC3];
    let artifact_hex = encode_hex(blake3::hash(artifact_bytes).as_bytes());
    let signer = TestLmsSigner::from_seed([0xC1u8; 16], *blake3::hash(b"c1-h1-signer").as_bytes());
    let pubkey = signer.public_key();
    let pk_hex = pubkey.to_hex();
    let spec_id_hex = encode_hex(blake3::hash(b"witness-test-spec-id").as_bytes());
    let contract_id_hex = encode_hex(blake3::hash(b"witness-test-contract-id").as_bytes());
    let abi_id_hex = encode_hex(blake3::hash(b"witness-test-abi-id").as_bytes());

    let anchor_roots = [
        "X86_64StoreWorldSem.StoreWorldProg",
        "X86_64StoreWorldSem.StoreWorldStmt",
        "X86_64StoreWorldSem.StoreWorldEntryPre",
        "X86_64StoreWorldSem.SWEntryPreSat",
        "X86_64StoreWorldSem.evalStoreWorldProg",
        "X86_64StoreWorldSem.ExecStoreWorldLinked",
        "X86_64StoreWorldSem.swStepBound",
        "X86_64CallLinkSem.CallLinkState",
        "X86_64CallLinkSem.LinkedCallee",
        "X86_64CallLinkSem.initCallLinkState",
        "X86_64CallLinkSem.CallerSavedHavoc",
        "X86_64CallLinkSem.StackMemDisjoint",
        "X86_64MemSem.MemAbiInitState",
        "NobleMemSem.memFramePreserved",
        "NobleMemSem.MemRange",
        "NobleMemSem.Mem",
    ];
    let binding_defs_lean = format!(
        concat!(
            "def noble_optb_spec_id : String := \"{spec}\"\n",
            "def noble_optb_contract_id : String := \"{contract}\"\n",
            "def noble_optb_abi_id : String := \"{abi}\"\n",
            "def noble_optb_candidate_ssa_blake3 : String := \"{ssa}\"\n",
            "def noble_optb_artifact_blake3 : String := \"{art}\"\n",
            "def demoBytes : List UInt8 := {bytes}\n",
            "def demoEntryPre : X86_64StoreWorldSem.StoreWorldEntryPre :=\n",
            "  X86_64StoreWorldSem.StoreWorldEntryPre.mk [] [(0, 64)] [] [] [] {hw}\n",
        ),
        spec = spec_id_hex,
        contract = contract_id_hex,
        abi = abi_id_hex,
        ssa = genuine_ssa_hex,
        art = artifact_hex,
        bytes = format_lean_byte_list(artifact_bytes),
        hw = has_world_lean,
    );

    // 3. Export A (C1 ATTACK): genuine candidate_ssa_blake3 string, but `demoProg` is REDEFINED
    //    to backdoored `.nop` body! Target theorem references `demoProg`, `demoEntryPre`, `demoBytes`.
    let backdoored_lean = format!(
        concat!(
            "import X86_64StoreWorldSem\n",
            "{binding_defs}\n",
            "def demoProg : X86_64StoreWorldSem.StoreWorldProg :=\n",
            "  X86_64StoreWorldSem.StoreWorldProg.mk {ns} {fb} X86_64StoreWorldSem.StoreWorldStmt.nop {rs} {hw}\n",
            "theorem demo_sw_thm :\n",
            "    (demoProg = demoProg) ∧ (demoEntryPre = demoEntryPre) ∧ (demoBytes = demoBytes) :=\n",
            "  ⟨rfl, rfl, rfl⟩\n",
        ),
        binding_defs = binding_defs_lean,
        ns = parsed.num_slots(),
        fb = parsed.frame_bytes(),
        rs = parsed.ret_slot(),
        hw = has_world_lean,
    );
    let mut backdoor_roots = vec![
        "demo_sw_thm",
        "demoBytes",
        "demoProg",
        "demoEntryPre",
        "noble_optb_spec_id",
        "noble_optb_contract_id",
        "noble_optb_abi_id",
        "noble_optb_candidate_ssa_blake3",
        "noble_optb_artifact_blake3",
    ];
    backdoor_roots.extend_from_slice(&anchor_roots);
    let backdoor_ndjson = export_real_lean_store_world_optb_ndjson(
        &base_dir, &work_dir, "C1BackdoorMod", &backdoored_lean, &backdoor_roots,
    );
    let backdoor_ast_b3 = compute_optb_theorem_ast_blake3_from_ndjson(&backdoor_ndjson, "demo_sw_thm")
        .expect("backdoor stmt ast");
    let manifest_backdoor = sign_spec_manifest(&signer, 11, sw_closure, backdoor_ast_b3);
    let manifest_backdoor_str = serde_json::to_string_pretty(&manifest_backdoor).expect("json");
    let backdoor_nd_path = dir.write("backdoor.ndjson", &backdoor_ndjson);
    let backdoor_mf_path = dir.write("backdoor.manifest.json", manifest_backdoor_str.as_bytes());

    // 3a. C1 Attack WITHOUT `--ssa` -> MUST FAIL CLOSED (`E_OPTB_UNBOUND_NONBASE_CONST`) in BOTH library & CLI!
    let err_lib_no_ssa = verify_option_b_export_standalone(&OptionBStandaloneRequest {
        raw_ndjson: &backdoor_ndjson,
        manifest_json: &manifest_backdoor_str,
        pubkey: &pubkey,
        resolved_sw_imports: &[],
        target_theorem: "demo_sw_thm",
        artifact_def_name: "demoBytes",
        artifact_len: artifact_bytes.len(),
        artifact_chunked: false,
        expected_candidate_ssa_blake3: &genuine_ssa_hex,
        expected_artifact_blake3: &artifact_hex,
        expected_prop_merkle_blake3: None,
        ssa_source: None,
        prog_def_name: None,
        entry_pre_def_name: None,
        spec_def_name: None,
        spec_ast_blake3: None,
        require_spec_verified: false,
        live_replay: None,
    })
    .expect_err("C1 backdoor without --ssa MUST fail closed");
    assert_eq!(err_lib_no_ssa.code, E_OPTB_UNBOUND_NONBASE_CONST, "err={err_lib_no_ssa}");

    let cli_no_ssa = run_cli(&[
        "verify-option-b-export",
        "--ndjson", backdoor_nd_path.to_str().expect("utf8"),
        "--manifest", backdoor_mf_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
        "--target-theorem", "demo_sw_thm",
        "--artifact-def", "demoBytes",
        "--artifact-len", "4",
        "--artifact-blake3", &artifact_hex,
        "--candidate-ssa-blake3", &genuine_ssa_hex,
    ]);
    assert_eq!(cli_no_ssa.status.code(), Some(1));
    assert_eq!(parse_stdout_json(&cli_no_ssa)["error_code"], E_OPTB_UNBOUND_NONBASE_CONST);

    // 3b. C1 Attack WITH `--ssa <c1_demo_kernel.nssa>` -> MUST FAIL CLOSED (`E_OPTB_EXPECTED_DEF_VALUE_MISMATCH`)
    //     because the export redefined `demoProg` to `.nop` instead of the parsed `.nssa` body!
    let cli_with_ssa_backdoor = run_cli(&[
        "verify-option-b-export",
        "--ndjson", backdoor_nd_path.to_str().expect("utf8"),
        "--manifest", backdoor_mf_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
        "--target-theorem", "demo_sw_thm",
        "--artifact-def", "demoBytes",
        "--artifact-len", "4",
        "--artifact-blake3", &artifact_hex,
        "--candidate-ssa-blake3", &genuine_ssa_hex,
        "--ssa", ssa_path.to_str().expect("utf8"),
    ]);
    assert_eq!(cli_with_ssa_backdoor.status.code(), Some(1));
    assert_eq!(
        parse_stdout_json(&cli_with_ssa_backdoor)["error_code"],
        E_OPTB_EXPECTED_DEF_VALUE_MISMATCH
    );

    // 4. Export B (GENUINE PROGRAM + BEHAVIORAL SPEC): `demoProg` matches `c1_demo_kernel.nssa`
    //    exact `StoreWorldProg`, plus connected behavioral spec theorem `demo_behavioral_spec_thm`
    //    and disconnected def `unrelated_spec_def`.
    fn render_small_sw_stmt(s: &noble_ssa_ast::StoreWorldStmt) -> String {
        use noble_ssa_ast::{ScalarBinOp, StoreWorldStmt};
        match s {
            StoreWorldStmt::Nop => "X86_64StoreWorldSem.StoreWorldStmt.nop".to_string(),
            StoreWorldStmt::SetConst { dst, imm } => format!(
                "(X86_64StoreWorldSem.StoreWorldStmt.setConst {dst} (BitVec.ofNat 64 {imm}))"
            ),
            StoreWorldStmt::Copy { dst, src } => {
                format!("(X86_64StoreWorldSem.StoreWorldStmt.copy {dst} {src})")
            }
            StoreWorldStmt::BinOp { op: ScalarBinOp::Add, dst, lhs, rhs } => format!(
                "(X86_64StoreWorldSem.StoreWorldStmt.binOp X86_64CallLinkSem.ScalarBinOp.add {dst} {lhs} {rhs})"
            ),
            StoreWorldStmt::Pair(a, b) => format!(
                "(X86_64StoreWorldSem.StoreWorldStmt.pair {} {})",
                render_small_sw_stmt(a),
                render_small_sw_stmt(b)
            ),
            other => panic!("unexpected stmt in tiny c1 demo kernel: {other:?}"),
        }
    }
    let genuine_body_lean = render_small_sw_stmt(parsed.body());
    let genuine_lean = format!(
        concat!(
            "import X86_64StoreWorldSem\n",
            "{binding_defs}\n",
            "def demoProg : X86_64StoreWorldSem.StoreWorldProg :=\n",
            "  X86_64StoreWorldSem.StoreWorldProg.mk {ns} {fb} {body} {rs} {hw}\n",
            "theorem demo_sw_thm :\n",
            "    (demoProg = demoProg) ∧ (demoEntryPre = demoEntryPre) ∧ (demoBytes = demoBytes) :=\n",
            "  ⟨rfl, rfl, rfl⟩\n",
            "theorem demo_behavioral_spec_thm : demoBytes = demoBytes := rfl\n",
            "def unrelated_spec_def : Nat := 0\n",
        ),
        binding_defs = binding_defs_lean,
        ns = parsed.num_slots(),
        fb = parsed.frame_bytes(),
        body = genuine_body_lean,
        rs = parsed.ret_slot(),
        hw = has_world_lean,
    );
    let mut genuine_roots = backdoor_roots;
    genuine_roots.push("demo_behavioral_spec_thm");
    genuine_roots.push("unrelated_spec_def");
    let genuine_ndjson = export_real_lean_store_world_optb_ndjson(
        &base_dir, &work_dir, "C1GenuineMod", &genuine_lean, &genuine_roots,
    );
    let genuine_ast_b3 = compute_optb_theorem_ast_blake3_from_ndjson(&genuine_ndjson, "demo_sw_thm")
        .expect("genuine stmt ast");
    let spec_thm_ast_b3 =
        compute_optb_theorem_ast_blake3_from_ndjson(&genuine_ndjson, "demo_behavioral_spec_thm")
            .expect("behavioral spec thm ast");
    let spec_thm_ast_hex = encode_hex(&spec_thm_ast_b3);
    let manifest_genuine = sign_spec_manifest(&signer, 12, sw_closure, genuine_ast_b3);
    let manifest_genuine_str = serde_json::to_string_pretty(&manifest_genuine).expect("json");
    let genuine_nd_path = dir.write("genuine.ndjson", &genuine_ndjson);
    let genuine_mf_path = dir.write("genuine.manifest.json", manifest_genuine_str.as_bytes());

    // Matching SSA data in a self-equality does not establish translation.
    let cli_comp = run_cli(&[
        "verify-option-b-export",
        "--ndjson", genuine_nd_path.to_str().expect("utf8"),
        "--manifest", genuine_mf_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
        "--target-theorem", "demo_sw_thm",
        "--artifact-def", "demoBytes",
        "--artifact-len", "4",
        "--artifact-blake3", &artifact_hex,
        "--candidate-ssa-blake3", &genuine_ssa_hex,
        "--ssa", ssa_path.to_str().expect("utf8"),
    ]);
    assert_eq!(
        cli_comp.status.code(),
        Some(0),
        "genuine --ssa export must pass: {}",
        String::from_utf8_lossy(&cli_comp.stdout)
    );
    let comp_json = parse_stdout_json(&cli_comp);
    assert_eq!(comp_json["verification_depth"], "statement_checked");
    assert_eq!(comp_json["admitted"], false);
    let rejected = run_cli(&[
        "verify-option-b-export", "--live-replay",
        "--ndjson", genuine_nd_path.to_str().expect("utf8"),
        "--manifest", genuine_mf_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex, "--target-theorem", "demo_sw_thm",
        "--artifact-def", "demoBytes", "--artifact-len", "4", "--artifact-blake3", &artifact_hex,
        "--candidate-ssa-blake3", &genuine_ssa_hex, "--ssa", ssa_path.to_str().expect("utf8"),
        "--prog-def", "demoProg", "--entry-pre-def", "demoEntryPre",
        "--nonvacuous-theorem", "demo_behavioral_spec_thm",
    ]);
    assert_eq!(rejected.status.code(), Some(1));
    assert_eq!(parse_stdout_json(&rejected)["error_code"], "E_OPTB_TARGET_THEOREM_AST_MISMATCH");

    // 4b. H1 Negative Control: claiming `--require-spec-verified` without `--spec-def` FAILS CLOSED!
    let cli_req_spec_fail = run_cli(&[
        "verify-option-b-export",
        "--ndjson", genuine_nd_path.to_str().expect("utf8"),
        "--manifest", genuine_mf_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
        "--target-theorem", "demo_sw_thm",
        "--artifact-def", "demoBytes",
        "--artifact-len", "4",
        "--artifact-blake3", &artifact_hex,
        "--candidate-ssa-blake3", &genuine_ssa_hex,
        "--ssa", ssa_path.to_str().expect("utf8"),
        "--require-spec-verified",
    ]);
    assert_eq!(cli_req_spec_fail.status.code(), Some(1));
    assert_eq!(
        parse_stdout_json(&cli_req_spec_fail)["error_code"],
        E_OPTB_SPEC_VERIFICATION_REQUIRED
    );

    // 4c. H1 Negative Control: tampered `--spec-ast-blake3` FAILS CLOSED!
    let wrong_spec_hex = encode_hex(blake3::hash(b"wrong-spec-ast").as_bytes());
    let cli_wrong_spec = run_cli(&[
        "verify-option-b-export",
        "--ndjson", genuine_nd_path.to_str().expect("utf8"),
        "--manifest", genuine_mf_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
        "--target-theorem", "demo_sw_thm",
        "--artifact-def", "demoBytes",
        "--artifact-len", "4",
        "--artifact-blake3", &artifact_hex,
        "--candidate-ssa-blake3", &genuine_ssa_hex,
        "--ssa", ssa_path.to_str().expect("utf8"),
        "--spec-def", "demo_behavioral_spec_thm",
        "--spec-ast-blake3", &wrong_spec_hex,
        "--require-spec-verified",
    ]);
    assert_eq!(cli_wrong_spec.status.code(), Some(1));
    assert_eq!(
        parse_stdout_json(&cli_wrong_spec)["error_code"],
        E_OPTB_EXPECTED_DEF_VALUE_MISMATCH
    );

    // Even with a matching companion digest, byte self-equality is not refinement.
    let cli_spec_denied = run_cli(&[
        "verify-option-b-export",
        "--ndjson", genuine_nd_path.to_str().expect("utf8"),
        "--manifest", genuine_mf_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
        "--target-theorem", "demo_sw_thm",
        "--artifact-def", "demoBytes",
        "--artifact-len", "4",
        "--artifact-blake3", &artifact_hex,
        "--candidate-ssa-blake3", &genuine_ssa_hex,
        "--ssa", ssa_path.to_str().expect("utf8"),
        "--spec-def", "demo_behavioral_spec_thm",
        "--spec-ast-blake3", &spec_thm_ast_hex,
        "--require-spec-verified",
    ]);
    assert_eq!(cli_spec_denied.status.code(), Some(1));
    assert_eq!(parse_stdout_json(&cli_spec_denied)["error_code"], E_OPTB_SPEC_VERIFICATION_REQUIRED);

    // Data-binding diagnostics remain available without promotion.
    let lib_spec_ok = verify_option_b_export_standalone(&OptionBStandaloneRequest {
        raw_ndjson: &genuine_ndjson,
        manifest_json: &manifest_genuine_str,
        pubkey: &pubkey,
        resolved_sw_imports: &[],
        target_theorem: "demo_sw_thm",
        artifact_def_name: "demoBytes",
        artifact_len: artifact_bytes.len(),
        artifact_chunked: false,
        expected_candidate_ssa_blake3: &genuine_ssa_hex,
        expected_artifact_blake3: &artifact_hex,
        expected_prop_merkle_blake3: None,
        ssa_source: Some(ssa_src),
        prog_def_name: None,
        entry_pre_def_name: None,
        spec_def_name: Some("demo_behavioral_spec_thm"),
        spec_ast_blake3: Some(&spec_thm_ast_hex),
        require_spec_verified: false,
        live_replay: None,
    })
    .expect("statement pins match");
    assert_eq!(lib_spec_ok.verification_depth(), WitnessVerificationDepth::StatementChecked);
    assert!(!lib_spec_ok.admitted());

    let err_disconn = verify_option_b_export_standalone(&OptionBStandaloneRequest {
        raw_ndjson: &genuine_ndjson,
        manifest_json: &manifest_genuine_str,
        pubkey: &pubkey,
        resolved_sw_imports: &[],
        target_theorem: "demo_sw_thm",
        artifact_def_name: "demoBytes",
        artifact_len: artifact_bytes.len(),
        artifact_chunked: false,
        expected_candidate_ssa_blake3: &genuine_ssa_hex,
        expected_artifact_blake3: &artifact_hex,
        expected_prop_merkle_blake3: None,
        ssa_source: Some(ssa_src),
        prog_def_name: None,
        entry_pre_def_name: None,
        spec_def_name: Some("unrelated_spec_def"),
        spec_ast_blake3: Some(&encode_hex(
            &noble_pcc::release::option_b_sandbox::compute_pinned_base_decl_digest(
                &genuine_ndjson,
                "unrelated_spec_def",
            )
            .expect("unrelated_spec_def digest"),
        )),
        require_spec_verified: true,
        live_replay: None,
    })
    .expect_err("disconnected spec def must fail closed");
    assert!(
        err_disconn.code == E_OPTB_SPEC_BINDING_DISCONNECTED
            || err_disconn.code == E_OPTB_EXPECTED_DEF_VALUE_MISMATCH,
        "err={err_disconn}"
    );

    // 5. Gate P1-1 attack regressions:
    //    (a) Inlining StoreWorldProg/StoreWorldEntryPre (zero referenced StoreWorldProg defs)
    //        with `--ssa` auto-detect MUST fail closed with E_OPTB_BINDING_MISMATCH!
    //    (b) Passing an explicit `--prog-def` / `--entry-pre-def` NOT referenced by the target
    //        theorem MUST fail closed with E_OPTB_BINDING_MISMATCH!
    let err_inlined = verify_option_b_export_standalone(&OptionBStandaloneRequest {
        raw_ndjson: &genuine_ndjson,
        manifest_json: &manifest_genuine_str,
        pubkey: &pubkey,
        resolved_sw_imports: &[],
        target_theorem: "demo_behavioral_spec_thm",
        artifact_def_name: "demoBytes",
        artifact_len: artifact_bytes.len(),
        artifact_chunked: false,
        expected_candidate_ssa_blake3: &genuine_ssa_hex,
        expected_artifact_blake3: &artifact_hex,
        expected_prop_merkle_blake3: None,
        ssa_source: Some(ssa_src),
        prog_def_name: None,
        entry_pre_def_name: None,
        spec_def_name: None,
        spec_ast_blake3: None,
        require_spec_verified: false,
        live_replay: None,
    })
    .expect_err("target theorem referencing zero StoreWorldProg defs with --ssa MUST fail closed");
    assert_eq!(err_inlined.code, "E_OPTB_BINDING_MISMATCH", "err={err_inlined}");

    let err_unused_prog_def = verify_option_b_export_standalone(&OptionBStandaloneRequest {
        raw_ndjson: &genuine_ndjson,
        manifest_json: &manifest_genuine_str,
        pubkey: &pubkey,
        resolved_sw_imports: &[],
        target_theorem: "demo_behavioral_spec_thm",
        artifact_def_name: "demoBytes",
        artifact_len: artifact_bytes.len(),
        artifact_chunked: false,
        expected_candidate_ssa_blake3: &genuine_ssa_hex,
        expected_artifact_blake3: &artifact_hex,
        expected_prop_merkle_blake3: None,
        ssa_source: Some(ssa_src),
        prog_def_name: Some("demoProg"),
        entry_pre_def_name: Some("demoEntryPre"),
        spec_def_name: None,
        spec_ast_blake3: None,
        require_spec_verified: false,
        live_replay: None,
    })
    .expect_err("unreferenced explicit --prog-def with --ssa MUST fail closed");
    assert_eq!(err_unused_prog_def.code, "E_OPTB_BINDING_MISMATCH", "err={err_unused_prog_def}");
}
