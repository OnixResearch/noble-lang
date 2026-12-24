#![forbid(unsafe_code)]
//! Comprehensive unit & CLI positive/negative-control test suite for `noble-witness-check`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_pcc::pcc_elf::{
    DEFAULT_LEAN_BIN, PINNED_CON_RON_435_SHA256, PINNED_LEANCHECKER_PARANOID_435_SHA256,
    PINNED_LEAN_435_BINARY_SHA256, PINNED_NANODA_435_SHA256,
};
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
    compute_obligation_expr_blake3, compute_spec_profile_manifest_blake3,
    verify_spec_profile_manifest, BoundObligationSexp, HardeningPolicy, ObligationClauseSexp,
    ObligationExprSexp, SpecProfileIdentityInput, UntrustedSpecProfileManifest,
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
    canonical_boundary_package_signing_message, canonical_symbol_receipt_bundle_signing_message,
    compute_impl_cert_blake3, compute_optb_theorem_ast_blake3_from_ndjson,
    compute_symbol_receipt_bundle_blake3, parse_lms_pubkey_json, self_disclosure,
    verify_lms_manifest_json, verify_npkg_bytes, verify_option_b_export_standalone,
    verify_option_b_export_with_binding, verify_package_so_bytes,
    verify_package_so_with_live_replay, verify_package_so_with_receipts, verify_receipt_json,
    BoundaryPackageSigningInputs, NpkgReplayPolicy, NpkgVerifyRequest, OptionBStandaloneRequest,
    PackageSoLiveReplayConfig, ReceiptCheckOptions, ReplayRequirement,
    SymbolReceiptBundleSigningInputs,
    SymbolReceiptDigestInput, UntrustedBoundaryPackageLmsEnvelope,
    BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA, BOUNDARY_PACKAGE_SCHEMA, FLAG_ELF_DYN,
    FLAG_HAS_APPROVAL, FLAG_HAS_EXEC_TEXT, FLAG_HAS_WITNESS, LIVE_OPTION_B_DUAL_KERNEL_MODE,
    STATEMENT_CHECKED_UNADMITTED_STATUS, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE,
    NPKG_LIVE_REPLAYED_STATUS, NPKG_MAGIC, NPKG_PAGE_SIZE, NPKG_STATIC_UNREPLAYED_STATUS,
    NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION, NPKG_WITNESS_SCHEMA, OFFLINE_FORMAT_VALIDATED_STATUS,
    OFFLINE_STRUCTURAL_MODE, OFFLINE_SYMBOL_RECEIPTS_MODE, SELF_DISCLOSURE_SCHEMA,
    SYMBOL_RECEIPTS_AUTHENTICATED_STATUS, SYMBOL_RECEIPT_BUNDLE_SCHEMA, TRIPLE_KERNEL_ADMITTED_STATUS,
    UNVERIFIED_BUILD_ARTIFACT_STATUS,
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
    let ast_b3 = compute_obligation_expr_blake3(&ObligationExprSexp::Bool(true));
    let manifest = sign_spec_manifest(&signer, 1, sem_b3, ast_b3);
    let raw_json = serde_json::to_string_pretty(&manifest).expect("serialize manifest");

    // 1. Positive library + CLI check
    let w = verify_lms_manifest_json(&raw_json, &pubkey, &[], None).expect("valid manifest");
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

    // 2. Positive with canonical S-expr obligation
    let verified_m = verify_spec_profile_manifest(&manifest, &pubkey, &[]).expect("verified");
    let ob = BoundObligationSexp::from_verified_manifest(
        &verified_m,
        *blake3::hash(b"art-b3").as_bytes(),
        vec![ObligationClauseSexp::TheoremTarget {
            ast_blake3: ast_b3,
            expr: ObligationExprSexp::Bool(true),
        }],
    )
    .expect("valid obligation");
    let sexp_path = dir.write("ob.sexp", ob.to_canonical_sexp().as_bytes());
    let out_sexp = run_cli(&[
        "verify-lms-manifest",
        "--manifest", m_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
        "--obligation-sexp", sexp_path.to_str().expect("utf8"),
    ]);
    assert_eq!(out_sexp.status.code(), Some(0));
    assert_eq!(parse_stdout_json(&out_sexp)["obligations_count"], 1);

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
        None,
    )
    .expect_err("tampered manifest must fail closed");
    assert_eq!(err_tamper.code, "E_MANIFEST_DIGEST_MISMATCH");

    // 5. Duplicate JSON key -> E_MANIFEST_DUPLICATE_JSON_KEY
    let dup_json = raw_json.replacen("\"max_stack_bytes\": 1024,", "\"max_stack_bytes\": 1024, \"max_stack_bytes\": 1024,", 1);
    let err_dup = verify_lms_manifest_json(&dup_json, &pubkey, &[], None)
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
        obligation_sexp: None,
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
        obligation_sexp: None,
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
        obligation_sexp: None,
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
        obligation_sexp: None,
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
        obligation_sexp: None,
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
        obligation_sexp: None,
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
    let ast_b3 = compute_obligation_expr_blake3(&ObligationExprSexp::Bool(true));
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
        obligation_sexp: None,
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

    // 5. Verified `BoundObligationSexp` cross-check rejects mismatched `--artifact-blake3`
    let verified_m = verify_spec_profile_manifest(&manifest, &pubkey, &[]).expect("verified manifest");
    let ob = BoundObligationSexp::from_verified_manifest(
        &verified_m,
        real_art_b3,
        vec![ObligationClauseSexp::TheoremTarget {
            ast_blake3: ast_b3,
            expr: ObligationExprSexp::Bool(true),
        }],
    )
    .expect("valid obligation");
    let ob_sexp = ob.to_canonical_sexp();
    let err_ob = verify_option_b_export_standalone(&OptionBStandaloneRequest {
        raw_ndjson: decoy_ndjson.as_bytes(),
        manifest_json: &manifest_str,
        pubkey: &pubkey,
        resolved_sw_imports: &[],
        target_theorem: "T",
        artifact_def_name: "realBytes",
        artifact_len: 4,
        artifact_chunked: false,
        expected_candidate_ssa_blake3: &spoofed_ssa_hex,
        expected_artifact_blake3: &spoofed_art_hex,
        expected_prop_merkle_blake3: None,
        obligation_sexp: Some(&ob_sexp),
        ssa_source: None,
        prog_def_name: None,
        entry_pre_def_name: None,
        spec_def_name: None,
        spec_ast_blake3: None,
        require_spec_verified: false,
        live_replay: None,
    })
    .expect_err("artifact_blake3 disagreeing with obligation-sexp must fail closed");
    assert_eq!(err_ob.code, "E_OPTB_BINDING_MISMATCH");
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

fn hex_to_arr32(hex: &str) -> [u8; 32] {
    assert_eq!(hex.len(), 64);
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex byte");
    }
    out
}

fn build_signed_symbol_receipt_bundle(
    signer: &TestLmsSigner,
    leaf_q: u32,
    env: &UntrustedBoundaryPackageLmsEnvelope,
    so_bytes: &[u8],
    entries: Vec<serde_json::Value>,
) -> serde_json::Value {
    sign_symbol_entries(signer, leaf_q, (&env.spec_id, &env.contract_id, &env.abi_id), so_bytes, entries)
}

fn sign_symbol_entries(
    signer: &TestLmsSigner,
    leaf_q: u32,
    (spec, contract, abi): (&str, &str, &str),
    so_bytes: &[u8],
    entries: Vec<serde_json::Value>,
) -> serde_json::Value {
    let so_hex = encode_hex(blake3::hash(so_bytes).as_bytes());
    let digest_inputs: Vec<SymbolReceiptDigestInput<'_>> = entries
        .iter()
        .map(|e| SymbolReceiptDigestInput {
            symbol_name: e["symbol_name"].as_str().expect("symbol_name"),
            spec_id: e["spec_id"].as_str().expect("spec_id"),
            abi_id: e["abi_id"].as_str().expect("abi_id"),
            artifact_blake3: e["artifact_blake3"].as_str().expect("artifact_blake3"),
            stmt_blake3: e["stmt_blake3"].as_str().expect("stmt_blake3"),
            claim_id: e["claim_id"].as_str().expect("claim_id"),
            independent_kernel_verified: e["independent_kernel_verified"].as_bool().expect("ind_ok"),
            release_receipt_blake3: e["release_receipt_blake3"].as_str().expect("rcpt_b3"),
            lms_receipt_signature_hex: e["lms_receipt_signature_hex"].as_str(),
        })
        .collect();
    let bundle_b3_hex = compute_symbol_receipt_bundle_blake3(
        SYMBOL_RECEIPT_BUNDLE_SCHEMA,
        spec,
        contract,
        abi,
        &so_hex,
        &digest_inputs,
    );
    let sign_inputs = SymbolReceiptBundleSigningInputs {
        spec_id: hex_to_arr32(spec),
        contract_id: hex_to_arr32(contract),
        abi_id: hex_to_arr32(abi),
        so_blake3: *blake3::hash(so_bytes).as_bytes(),
        bundle_blake3: hex_to_arr32(&bundle_b3_hex),
        symbol_count: entries.len() as u64,
    };
    let sig = signer.sign(
        leaf_q,
        [u8::try_from(leaf_q & 0xff).expect("u8"); 32],
        &canonical_symbol_receipt_bundle_signing_message(&sign_inputs),
    );
    serde_json::json!({
        "schema": SYMBOL_RECEIPT_BUNDLE_SCHEMA,
        "spec_id": spec,
        "contract_id": contract,
        "abi_id": abi,
        "so_blake3": so_hex,
        "bundle_blake3": bundle_b3_hex,
        "signature_kind": LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
        "lms_signature_hex": sig.to_hex(),
        "symbols": entries,
    })
}

fn make_symbol_receipt_entry(
    name: &str,
    code: &[u8],
    abi_hex: &str,
    signer_for_per_sym: Option<(&TestLmsSigner, u32)>,
) -> serde_json::Value {
    let art_b3 = *blake3::hash(code).as_bytes();
    let claim_b3 = *blake3::hash(format!("claim:{name}").as_bytes()).as_bytes();
    let closure = *blake3::hash(format!("closure:{name}").as_bytes()).as_bytes();
    let rcpt = build_valid_v2_receipt_json("store_world", art_b3, claim_b3, closure, closure);
    let rcpt_b3_hex = rcpt["receipt_blake3"].as_str().expect("rcpt_blake3").to_string();
    let per_sym_sig = signer_for_per_sym.map(|(s, q)| {
        let msg = canonical_receipt_signing_message(&hex_to_arr32(&rcpt_b3_hex), &art_b3, &claim_b3);
        s.sign(q, [0x77u8; 32], &msg).to_hex()
    });
    serde_json::json!({
        "symbol_name": name,
        "spec_id": encode_hex(blake3::hash(format!("spec:{name}").as_bytes()).as_bytes()),
        "abi_id": abi_hex,
        "artifact_blake3": encode_hex(&art_b3),
        "stmt_blake3": encode_hex(blake3::hash(format!("stmt:{name}").as_bytes()).as_bytes()),
        "claim_id": encode_hex(&claim_b3),
        "independent_kernel_verified": true,
        "release_receipt_blake3": rcpt_b3_hex,
        "release_receipt": rcpt,
        "lms_receipt_signature_hex": per_sym_sig,
    })
}

#[test]
fn multisymbol_so_symbol_receipts_positive_and_fail_closed_controls() {
    let signer = TestLmsSigner::from_seed([0xa1u8; 16], *blake3::hash(b"multisym-kp").as_bytes());
    let wrong_signer = TestLmsSigner::from_seed([0xa2u8; 16], *blake3::hash(b"multisym-wrong-kp").as_bytes());
    let pubkey = signer.public_key();
    let pk_hex = pubkey.to_hex();
    let claim = *blake3::hash(b"multisym-claim").as_bytes();
    let rcpt_root = *blake3::hash(b"multisym-rcpt").as_bytes();
    let cert_root = *blake3::hash(b"multisym-cert").as_bytes();

    let code_a: &[u8] = &[0x48, 0x31, 0xC0, 0xC3];
    let code_b: &[u8] = &[0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3];
    let code_c: &[u8] = &[0x48, 0x89, 0xF8, 0x48, 0x01, 0xF0, 0xC3];

    let (so_bytes, text_bytes) = build_multisymbol_so(
        &[("fn_alpha", code_a, 0x12, None), ("fn_beta", code_b, 0x12, None), ("fn_gamma", code_c, 0x12, None)],
        &[],
    );
    let env = sign_boundary_lms_envelope(&signer, 0, &so_bytes, &text_bytes, rcpt_root, claim, cert_root);
    let env_json = serde_json::to_string_pretty(&env).expect("env json");

    let e_a = make_symbol_receipt_entry("fn_alpha", code_a, &env.abi_id, Some((&signer, 1)));
    let e_b = make_symbol_receipt_entry("fn_beta", code_b, &env.abi_id, None);
    let e_c = make_symbol_receipt_entry("fn_gamma", code_c, &env.abi_id, None);
    let bundle = build_signed_symbol_receipt_bundle(&signer, 2, &env, &so_bytes, vec![e_a.clone(), e_b.clone(), e_c.clone()]);
    let bundle_json = serde_json::to_string_pretty(&bundle).expect("bundle json");

    // 1. Positive control (library + CLI): offline --symbol-receipts stays honestly admitted=false, verified=false, live_replayed=false
    let w = verify_package_so_with_receipts(&so_bytes, &env_json, &pubkey, None, Some(&bundle_json), ReplayRequirement::AllowOfflineStructural)
        .expect("valid multi-symbol receipts");
    assert_eq!(
        verify_package_so_with_receipts(&so_bytes, &env_json, &pubkey, None, Some(&bundle_json), ReplayRequirement::RequireLiveReplayed)
            .expect_err("RequireLiveReplayed without export config must fail closed")
            .code,
        "E_WITNESS_LIVE_REPLAY_REQUIRED"
    );
    assert_eq!(w.status(), SYMBOL_RECEIPTS_AUTHENTICATED_STATUS);
    assert_eq!(w.status(), "authenticated_unreplayed");
    assert!(w.authenticated());
    assert!(!w.admitted());
    assert!(!w.verified());
    assert!(!w.live_replayed());
    assert_eq!(w.verified_symbol_count(), 0);
    assert_eq!(w.unverified_text_bytes(), text_bytes.len() as u64);
    let summary = w.symbol_receipts().expect("symbol_receipts summary present");
    assert_eq!(summary.exported_symbol_count(), 3);
    assert_eq!(summary.receipt_bound_symbol_count(), 3);
    assert_eq!(summary.replayed_symbol_count(), 0);
    assert!(!summary.replay_is_diagnostic_only());
    assert!(summary.all_exported_symbols_bound());
    assert!(summary.symbols()[0].per_symbol_lms_authenticated());

    let dir = TempDir::new("multisym-rcpts");
    let so_path = dir.write("libmulti.so", &so_bytes);
    let env_path = dir.write("env.json", env_json.as_bytes());
    let rcpts_path = dir.write("symbol-receipts.json", bundle_json.as_bytes());
    let cli_ok = run_cli(&[
        "verify-package-so",
        "--so", so_path.to_str().expect("utf8"),
        "--manifest", env_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
        "--symbol-receipts", rcpts_path.to_str().expect("utf8"),
    ]);
    assert_eq!(cli_ok.status.code(), Some(0), "CLI failed: {}", String::from_utf8_lossy(&cli_ok.stdout));
    let j = parse_stdout_json(&cli_ok);
    assert_eq!(j["status"], "authenticated_unreplayed");
    assert_eq!(j["authenticated"], true);
    assert_eq!(j["admitted"], false);
    assert_eq!(j["verified"], false);
    assert_eq!(j["verification_mode"], OFFLINE_SYMBOL_RECEIPTS_MODE);
    assert_eq!(j["live_replayed"], false);
    assert_eq!(j["independent_kernel_verified"], false);
    assert_eq!(j["unverified_text_bytes"], text_bytes.len());
    assert_eq!(j["symbol_receipts"]["receipt_bound_symbol_count"], 3);
    assert_eq!(j["symbol_receipts"]["replayed_symbol_count"], 0);
    assert_eq!(j["symbol_receipts"]["replay_is_diagnostic_only"], false);
    assert_eq!(j["verified_symbol_count"], 0);
    assert_eq!(j["symbol_receipts"]["all_exported_symbols_bound"], true);
    assert_eq!(j["symbol_receipts"]["nanoda_stack_size_bytes"], 8_388_608);

    // 2. Without --symbol-receipts, detached envelope stays honestly admitted=false, verified=false
    let cli_detached = run_cli(&[
        "verify-package-so",
        "--so", so_path.to_str().expect("utf8"),
        "--manifest", env_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
    ]);
    assert_eq!(cli_detached.status.code(), Some(0));
    let jd = parse_stdout_json(&cli_detached);
    assert_eq!(jd["status"], AUTHENTICATED_UNREPLAYED_STATUS);
    assert_eq!(jd["authenticated"], true);
    assert_eq!(jd["admitted"], false);
    assert_eq!(jd["verified"], false);
    assert!(jd.get("symbol_receipts").is_none());

    // 3. --require-replayed MUST fail closed (verify-package-so never fabricates live_replayed=true)
    let cli_replay = run_cli(&[
        "verify-package-so",
        "--so", so_path.to_str().expect("utf8"),
        "--manifest", env_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
        "--symbol-receipts", rcpts_path.to_str().expect("utf8"),
        "--require-replayed",
    ]);
    assert_eq!(cli_replay.status.code(), Some(1));
    assert_eq!(parse_stdout_json(&cli_replay)["error_code"], "E_WITNESS_LIVE_REPLAY_REQUIRED");

    // 4a. Missing symbol receipt (only 2 of 3 symbols) -> E_WITNESS_SYMBOL_RECEIPT_MISSING
    let missing_bundle = build_signed_symbol_receipt_bundle(&signer, 3, &env, &so_bytes, vec![e_a.clone(), e_b.clone()]);
    assert_eq!(
        verify_package_so_with_receipts(&so_bytes, &env_json, &pubkey, None, Some(&missing_bundle.to_string()), ReplayRequirement::AllowOfflineStructural)
            .expect_err("missing symbol receipt")
            .code,
        "E_WITNESS_SYMBOL_RECEIPT_MISSING"
    );

    // 4b. Extra symbol receipt -> E_WITNESS_SYMBOL_RECEIPT_EXTRA; duplicate -> E_WITNESS_SYMBOL_RECEIPT_DUPLICATE
    let extra_e = make_symbol_receipt_entry("fn_phantom", &[0xC3], &env.abi_id, None);
    let extra_bundle = build_signed_symbol_receipt_bundle(&signer, 4, &env, &so_bytes, vec![e_a.clone(), e_b.clone(), e_c.clone(), extra_e]);
    assert_eq!(
        verify_package_so_with_receipts(&so_bytes, &env_json, &pubkey, None, Some(&extra_bundle.to_string()), ReplayRequirement::AllowOfflineStructural)
            .expect_err("extra symbol receipt")
            .code,
        "E_WITNESS_SYMBOL_RECEIPT_EXTRA"
    );
    let dup_bundle = build_signed_symbol_receipt_bundle(&signer, 5, &env, &so_bytes, vec![e_a.clone(), e_a.clone(), e_b.clone(), e_c.clone()]);
    assert_eq!(
        verify_package_so_with_receipts(&so_bytes, &env_json, &pubkey, None, Some(&dup_bundle.to_string()), ReplayRequirement::AllowOfflineStructural)
            .expect_err("duplicate symbol receipt")
            .code,
        "E_WITNESS_SYMBOL_RECEIPT_DUPLICATE"
    );

    // 5a. 1-bit tamper on symbol PF_X bytes (un-resigned) -> E_WITNESS_SO_DIGEST_MISMATCH
    let mut tampered_so = so_bytes.clone();
    tampered_so[0x1000 + code_a.len()] ^= 0x01; // flip 1 bit inside fn_beta
    assert_eq!(
        verify_package_so_with_receipts(&tampered_so, &env_json, &pubkey, None, Some(&bundle_json), ReplayRequirement::AllowOfflineStructural)
            .expect_err("1-bit PF_X tamper")
            .code,
        "E_WITNESS_SO_DIGEST_MISMATCH"
    );

    // 5b. 1-bit tamper on symbol PF_X bytes EVEN IF outer envelope & bundle header are re-signed
    //     -> E_WITNESS_SYMBOL_RECEIPT_MISMATCH (per-symbol PF_X slice BLAKE3 catches it!)
    let mut tampered_text = text_bytes.clone();
    tampered_text[code_a.len()] ^= 0x01;
    let env_tampered = sign_boundary_lms_envelope(&signer, 6, &tampered_so, &tampered_text, rcpt_root, claim, cert_root);
    let bundle_resigned_old_rcpt = build_signed_symbol_receipt_bundle(
        &signer, 7, &env_tampered, &tampered_so, vec![e_a.clone(), e_b.clone(), e_c.clone()],
    );
    assert_eq!(
        verify_package_so_with_receipts(
            &tampered_so,
            &serde_json::to_string(&env_tampered).expect("json"),
            &pubkey,
            None,
            Some(&bundle_resigned_old_rcpt.to_string()),
            ReplayRequirement::AllowOfflineStructural,
        )
        .expect_err("re-signed tampered symbol slice vs old ReleaseReceipt")
        .code,
        "E_WITNESS_SYMBOL_RECEIPT_MISMATCH"
    );

    // 6a. Receipt with nanoda_stack_size_bytes != 8_388_608 -> E_RELEASE_RECEIPT_STACK_LIMIT
    let mut e_bad_stack = e_b.clone();
    e_bad_stack["release_receipt"]["nanoda_stack_size_bytes"] = serde_json::json!(4_194_304);
    let bad_stack_digest = compute_v2_receipt_digest(&e_bad_stack["release_receipt"]);
    e_bad_stack["release_receipt"]["receipt_blake3"] = serde_json::json!(bad_stack_digest);
    e_bad_stack["release_receipt_blake3"] = serde_json::json!(bad_stack_digest);
    let bad_stack_bundle = build_signed_symbol_receipt_bundle(&signer, 8, &env, &so_bytes, vec![e_a.clone(), e_bad_stack, e_c.clone()]);
    assert_eq!(
        verify_package_so_with_receipts(&so_bytes, &env_json, &pubkey, None, Some(&bad_stack_bundle.to_string()), ReplayRequirement::AllowOfflineStructural)
            .expect_err("nanoda stack != 8 MiB")
            .code,
        "E_RELEASE_RECEIPT_STACK_LIMIT"
    );

    // 6b. Receipt with independent_kernel_verified == false -> E_WITNESS_SYMBOL_RECEIPT_UNVERIFIED
    let mut e_unver = e_b.clone();
    e_unver["independent_kernel_verified"] = serde_json::json!(false);
    let unver_bundle = build_signed_symbol_receipt_bundle(&signer, 9, &env, &so_bytes, vec![e_a.clone(), e_unver, e_c.clone()]);
    assert_eq!(
        verify_package_so_with_receipts(&so_bytes, &env_json, &pubkey, None, Some(&unver_bundle.to_string()), ReplayRequirement::AllowOfflineStructural)
            .expect_err("independent_kernel_verified == false")
            .code,
        "E_WITNESS_SYMBOL_RECEIPT_UNVERIFIED"
    );

    // 6c. Receipt with wrong trust_model -> E_RELEASE_RECEIPT_TRUST_MODEL
    let mut e_bad_trust = e_b.clone();
    e_bad_trust["release_receipt"]["trust_model"] = serde_json::json!(LEGACY_DUAL_KERNEL_TRUST_MODEL);
    let bad_trust_digest = compute_v2_receipt_digest(&e_bad_trust["release_receipt"]);
    e_bad_trust["release_receipt"]["receipt_blake3"] = serde_json::json!(bad_trust_digest);
    e_bad_trust["release_receipt_blake3"] = serde_json::json!(bad_trust_digest);
    let bad_trust_bundle = build_signed_symbol_receipt_bundle(&signer, 10, &env, &so_bytes, vec![e_a.clone(), e_bad_trust, e_c.clone()]);
    assert_eq!(
        verify_package_so_with_receipts(&so_bytes, &env_json, &pubkey, None, Some(&bad_trust_bundle.to_string()), ReplayRequirement::AllowOfflineStructural)
            .expect_err("wrong trust_model")
            .code,
        "E_RELEASE_RECEIPT_TRUST_MODEL"
    );

    // 6d. Receipt with forbidden sorryAx -> E_RELEASE_RECEIPT_FORBIDDEN_AXIOM
    let mut e_sorry = e_b.clone();
    e_sorry["release_receipt"]["axioms"] = serde_json::json!(["propext", "sorryAx"]);
    let sorry_digest = compute_v2_receipt_digest(&e_sorry["release_receipt"]);
    e_sorry["release_receipt"]["receipt_blake3"] = serde_json::json!(sorry_digest);
    e_sorry["release_receipt_blake3"] = serde_json::json!(sorry_digest);
    let sorry_bundle = build_signed_symbol_receipt_bundle(&signer, 11, &env, &so_bytes, vec![e_a.clone(), e_sorry, e_c.clone()]);
    assert_eq!(
        verify_package_so_with_receipts(&so_bytes, &env_json, &pubkey, None, Some(&sorry_bundle.to_string()), ReplayRequirement::AllowOfflineStructural)
            .expect_err("sorryAx")
            .code,
        "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM"
    );

    // 6e. Wrong LMS signer on receipt bundle -> E_LMS_ROOT_MISMATCH
    let wrong_sig_bundle = build_signed_symbol_receipt_bundle(&wrong_signer, 12, &env, &so_bytes, vec![e_a.clone(), e_b.clone(), e_c.clone()]);
    assert_eq!(
        verify_package_so_with_receipts(&so_bytes, &env_json, &pubkey, None, Some(&wrong_sig_bundle.to_string()), ReplayRequirement::AllowOfflineStructural)
            .expect_err("wrong LMS signer on bundle")
            .code,
        "E_LMS_ROOT_MISMATCH"
    );

    // 7. STT_GNU_IFUNC in .dynsym -> E_WITNESS_ELF_IFUNC_FORBIDDEN
    let (ifunc_so, ifunc_text) = build_multisymbol_so(
        &[("fn_alpha", code_a, 0x12, None), ("fn_beta", code_b, 0x1A, None)],
        &[],
    );
    let env_ifunc = sign_boundary_lms_envelope(&signer, 13, &ifunc_so, &ifunc_text, rcpt_root, claim, cert_root);
    let ifunc_bundle = build_signed_symbol_receipt_bundle(&signer, 14, &env_ifunc, &ifunc_so, vec![e_a.clone(), e_b.clone()]);
    assert_eq!(
        verify_package_so_with_receipts(
            &ifunc_so,
            &serde_json::to_string(&env_ifunc).expect("json"),
            &pubkey,
            None,
            Some(&ifunc_bundle.to_string()),
            ReplayRequirement::AllowOfflineStructural,
        )
        .expect_err("IFUNC with symbol receipts")
        .code,
        "E_WITNESS_ELF_IFUNC_FORBIDDEN"
    );

    // 8. Extra unverified RX bytes (non-padding 0xC3 in gap) -> E_WITNESS_UNVERIFIED_EXEC_BYTES
    let (gap_so, gap_text) = build_multisymbol_so(
        &[("fn_alpha", code_a, 0x12, None), ("fn_beta", code_b, 0x12, None)],
        &[0xCC, 0xC3],
    );
    let env_gap = sign_boundary_lms_envelope(&signer, 15, &gap_so, &gap_text, rcpt_root, claim, cert_root);
    let gap_bundle = build_signed_symbol_receipt_bundle(&signer, 16, &env_gap, &gap_so, vec![e_a.clone(), e_b.clone()]);
    assert_eq!(
        verify_package_so_with_receipts(
            &gap_so,
            &serde_json::to_string(&env_gap).expect("json"),
            &pubkey,
            None,
            Some(&gap_bundle.to_string()),
            ReplayRequirement::AllowOfflineStructural,
        )
        .expect_err("unverified RX gap with symbol receipts")
        .code,
        "E_WITNESS_UNVERIFIED_EXEC_BYTES"
    );

    // 9. audit-w13 P1-1: mismatched entry.abi_id != env.abi_id -> E_WITNESS_SYMBOL_RECEIPT_MISMATCH
    let mut e_bad_abi = e_b.clone();
    e_bad_abi["abi_id"] = serde_json::json!(encode_hex(blake3::hash(b"wrong-per-symbol-abi").as_bytes()));
    let bad_abi_bundle = build_signed_symbol_receipt_bundle(&signer, 17, &env, &so_bytes, vec![e_a.clone(), e_bad_abi, e_c.clone()]);
    assert_eq!(
        verify_package_so_with_receipts(&so_bytes, &env_json, &pubkey, None, Some(&bad_abi_bundle.to_string()), ReplayRequirement::AllowOfflineStructural)
            .expect_err("entry.abi_id != env.abi_id must fail closed")
            .code,
        "E_WITNESS_SYMBOL_RECEIPT_MISMATCH"
    );

    // 10. audit-w13 P2-1: stripping per-symbol lms_receipt_signature_hex from a signed bundle -> E_WITNESS_SYMBOL_RECEIPT_TAMPERED
    let mut stripped_bundle = bundle.clone();
    stripped_bundle["symbols"][0]["lms_receipt_signature_hex"] = serde_json::Value::Null;
    assert_eq!(
        verify_package_so_with_receipts(&so_bytes, &env_json, &pubkey, None, Some(&stripped_bundle.to_string()), ReplayRequirement::AllowOfflineStructural)
            .expect_err("stripping lms_receipt_signature_hex must break bundle_blake3")
            .code,
        "E_WITNESS_SYMBOL_RECEIPT_TAMPERED"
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

fn export_real_lean_optb_ndjson(
    work_dir: &Path,
    mod_name: &str,
    lean_source: &str,
    roots: &[&str],
) -> Vec<u8> {
    let lean_bin = Path::new(DEFAULT_LEAN_BIN);
    let lean_dir = lean_bin.parent().expect("lean parent dir");
    let leanexport_bin = lean_dir.join("leanexport");
    let src_path = work_dir.join(format!("{mod_name}.lean"));
    let olean_path = work_dir.join(format!("{mod_name}.olean"));
    fs::write(&src_path, lean_source).expect("write lean source");

    let cur_path = std::env::var("PATH").unwrap_or_default();
    let full_path = format!("{}:{cur_path}", lean_dir.display());
    let lean_out = Command::new(lean_bin)
        .env("PATH", &full_path)
        .arg("-R")
        .arg(work_dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&src_path)
        .output()
        .expect("spawn pinned lean");
    assert!(
        lean_out.status.success(),
        "pinned lean failed for `{mod_name}`:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&lean_out.stdout),
        String::from_utf8_lossy(&lean_out.stderr)
    );

    let mut exp_cmd = Command::new(&leanexport_bin);
    exp_cmd
        .env("PATH", &full_path)
        .env("LEAN_PATH", work_dir)
        .arg("--format=ndjson")
        .arg(mod_name)
        .arg("--");
    for root in roots {
        exp_cmd.arg(root);
    }
    let exp_out = exp_cmd.output().expect("spawn pinned leanexport");
    assert!(
        exp_out.status.success(),
        "pinned leanexport failed for `{mod_name}`:\nstderr={}",
        String::from_utf8_lossy(&exp_out.stderr)
    );
    assert!(!exp_out.stdout.is_empty(), "empty NDJSON from leanexport");
    exp_out.stdout
}

fn format_lean_byte_list(bytes: &[u8]) -> String {
    let items: Vec<String> = bytes.iter().map(|b| format!("0x{b:02x}")).collect();
    format!("[{}]", items.join(", "))
}

#[test]
fn live_option_b_replay_multisymbol_so_positive_and_all_tamper_controls() {
    let signer = TestLmsSigner::from_seed([0xb3u8; 16], *blake3::hash(b"live-replay-so-kp").as_bytes());
    let pubkey = signer.public_key();
    let pk_hex = pubkey.to_hex();
    let claim_root = *blake3::hash(b"live-replay-claim-root").as_bytes();
    let rcpt_root = *blake3::hash(b"live-replay-rcpt-root").as_bytes();
    let cert_root = *blake3::hash(b"live-replay-cert-root").as_bytes();

    let code_alpha: &[u8] = &[0x48, 0x31, 0xC0, 0xC3]; // xor rax, rax; ret
    let code_beta: &[u8] = &[0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3]; // mov eax, 42; ret
    let (so_bytes, text_bytes) = build_multisymbol_so(
        &[("sym_alpha", code_alpha, 0x12, None), ("sym_beta", code_beta, 0x12, None)],
        &[],
    );
    let env = sign_boundary_lms_envelope(&signer, 0, &so_bytes, &text_bytes, rcpt_root, claim_root, cert_root);
    let env_json = serde_json::to_string_pretty(&env).expect("env json");

    let dir = TempDir::new("live-replay-so");
    let lean_work = dir.path.join("lean_work");
    let exports_dir = dir.path.join("exports");
    fs::create_dir_all(&lean_work).expect("mkdir lean_work");
    fs::create_dir_all(&exports_dir).expect("mkdir exports");

    let spec_alpha = encode_hex(blake3::hash(b"spec:sym_alpha").as_bytes());
    let spec_beta = encode_hex(blake3::hash(b"spec:sym_beta").as_bytes());
    let ssa_alpha = encode_hex(blake3::hash(b"ssa:sym_alpha").as_bytes());
    let ssa_beta = encode_hex(blake3::hash(b"ssa:sym_beta").as_bytes());
    let art_alpha_b3 = *blake3::hash(code_alpha).as_bytes();
    let art_beta_b3 = *blake3::hash(code_beta).as_bytes();
    let art_alpha_hex = encode_hex(&art_alpha_b3);
    let art_beta_hex = encode_hex(&art_beta_b3);

    // 1. Export real Lean 4.35 NDJSON for sym_alpha (flat List UInt8) & sym_beta (chunked List (List UInt8))
    let lean_alpha = format!(
        concat!(
            "def noble_optb_spec_id : String := \"{spec}\"\n",
            "def noble_optb_contract_id : String := \"{contract}\"\n",
            "def noble_optb_abi_id : String := \"{abi}\"\n",
            "def noble_optb_candidate_ssa_blake3 : String := \"{ssa}\"\n",
            "def noble_optb_artifact_blake3 : String := \"{art}\"\n",
            "def alphaBytes : List UInt8 := {bytes}\n",
            "theorem alpha_bytes_sound : alphaBytes = alphaBytes := rfl\n"
        ),
        spec = spec_alpha,
        contract = env.contract_id,
        abi = env.abi_id,
        ssa = ssa_alpha,
        art = art_alpha_hex,
        bytes = format_lean_byte_list(code_alpha),
    );
    let ndjson_alpha = export_real_lean_optb_ndjson(
        &lean_work,
        "SymAlphaOptB",
        &lean_alpha,
        &[
            "alpha_bytes_sound",
            "alphaBytes",
            "noble_optb_spec_id",
            "noble_optb_contract_id",
            "noble_optb_abi_id",
            "noble_optb_candidate_ssa_blake3",
            "noble_optb_artifact_blake3",
        ],
    );
    fs::write(exports_dir.join("sym_alpha.ndjson"), &ndjson_alpha).expect("write sym_alpha.ndjson");

    let lean_beta = format!(
        concat!(
            "def noble_optb_spec_id : String := \"{spec}\"\n",
            "def noble_optb_contract_id : String := \"{contract}\"\n",
            "def noble_optb_abi_id : String := \"{abi}\"\n",
            "def noble_optb_candidate_ssa_blake3 : String := \"{ssa}\"\n",
            "def noble_optb_artifact_blake3 : String := \"{art}\"\n",
            "def betaChunk0 : List UInt8 := {c0}\n",
            "def betaChunk1 : List UInt8 := {c1}\n",
            "def betaChunks : List (List UInt8) := [betaChunk0, betaChunk1]\n",
            "theorem beta_bytes_sound : betaChunks = betaChunks := rfl\n"
        ),
        spec = spec_beta,
        contract = env.contract_id,
        abi = env.abi_id,
        ssa = ssa_beta,
        art = art_beta_hex,
        c0 = format_lean_byte_list(&code_beta[..3]),
        c1 = format_lean_byte_list(&code_beta[3..]),
    );
    let ndjson_beta = export_real_lean_optb_ndjson(
        &lean_work,
        "SymBetaOptB",
        &lean_beta,
        &[
            "beta_bytes_sound",
            "betaChunks",
            "noble_optb_spec_id",
            "noble_optb_contract_id",
            "noble_optb_abi_id",
            "noble_optb_candidate_ssa_blake3",
            "noble_optb_artifact_blake3",
        ],
    );
    fs::write(exports_dir.join("sym_beta.ndjson"), &ndjson_beta).expect("write sym_beta.ndjson");

    let stmt_alpha = encode_hex(
        &compute_optb_theorem_ast_blake3_from_ndjson(&ndjson_alpha, "alpha_bytes_sound")
            .expect("alpha stmt ast digest"),
    );
    let stmt_beta = encode_hex(
        &compute_optb_theorem_ast_blake3_from_ndjson(&ndjson_beta, "beta_bytes_sound")
            .expect("beta stmt ast digest"),
    );

    let make_live_entry = |sym: &str,
                           code: &[u8],
                           spec: &str,
                           stmt: &str,
                           ssa: &str,
                           ndjson: &[u8],
                           ndjson_rel: &str,
                           thm: &str,
                           art_def: &str,
                           chunked: bool| {
        let art_b3 = *blake3::hash(code).as_bytes();
        let claim_b3 = *blake3::hash(format!("live-claim:{sym}").as_bytes()).as_bytes();
        let closure = *blake3::hash(format!("live-closure:{sym}").as_bytes()).as_bytes();
        let mut rcpt = build_valid_v2_receipt_json("option_b_verified_export", art_b3, claim_b3, closure, closure);
        rcpt["export_blake3"] = serde_json::json!(encode_hex(blake3::hash(ndjson).as_bytes()));
        let rcpt_b3 = compute_v2_receipt_digest(&rcpt);
        rcpt["receipt_blake3"] = serde_json::json!(rcpt_b3);
        serde_json::json!({
            "symbol_name": sym,
            "spec_id": spec,
            "abi_id": env.abi_id,
            "artifact_blake3": encode_hex(&art_b3),
            "stmt_blake3": stmt,
            "claim_id": encode_hex(&claim_b3),
            "independent_kernel_verified": true,
            "release_receipt_blake3": rcpt_b3,
            "release_receipt": rcpt,
            "lms_receipt_signature_hex": null,
            "option_b_export": {
                "ndjson_path": ndjson_rel,
                "target_theorem": thm,
                "artifact_def": art_def,
                "artifact_chunked": chunked,
                "candidate_ssa_blake3": ssa,
            }
        })
    };

    let e_alpha = make_live_entry(
        "sym_alpha", code_alpha, &spec_alpha, &stmt_alpha, &ssa_alpha,
        &ndjson_alpha, "sym_alpha.ndjson", "alpha_bytes_sound", "alphaBytes", false,
    );
    let e_beta = make_live_entry(
        "sym_beta", code_beta, &spec_beta, &stmt_beta, &ssa_beta,
        &ndjson_beta, "sym_beta.ndjson", "beta_bytes_sound", "betaChunks", true,
    );
    let bundle = build_signed_symbol_receipt_bundle(&signer, 1, &env, &so_bytes, vec![e_alpha.clone(), e_beta.clone()]);
    let bundle_json = serde_json::to_string_pretty(&bundle).expect("bundle json");

    let so_path = dir.write("liblive.so", &so_bytes);
    let env_path = dir.write("env.json", env_json.as_bytes());
    let bundle_path = dir.write("symbol-receipts.json", bundle_json.as_bytes());

    // 2. POSITIVE CONTROL (library + CLI): real live nanoda 8 MiB + con-ron --verified --jobs=1 + leanchecker-paranoid
    let live_cfg = PackageSoLiveReplayConfig::pinned_default(Some(exports_dir.clone()), 60_000);
    let w = verify_package_so_with_live_replay(
        &so_bytes,
        &env_json,
        &pubkey,
        None,
        Some(&bundle_json),
        Some(&live_cfg),
    )
    .expect("live option-b replay positive control MUST pass");
    assert_eq!(w.status(), STATEMENT_CHECKED_UNADMITTED_STATUS);
    assert_eq!(w.status(), "statement_checked_unadmitted");
    assert!(w.authenticated());
    assert!(!w.admitted(), "generic export replay must never admit a proof");
    assert!(!w.verified(), "generic export replay must never mark verified");
    assert!(w.live_replayed());
    assert!(w.independent_kernel_verified());
    assert_eq!(w.replayed_symbol_count(), 2);
    assert_eq!(w.verified_symbol_count(), 0);
    assert_eq!(w.verification_mode(), LIVE_OPTION_B_DUAL_KERNEL_MODE);
    assert_eq!(w.unverified_text_bytes(), text_bytes.len() as u64);
    let sr = w.symbol_receipts().expect("symbol_receipts present");
    assert!(sr.live_replayed());
    assert!(sr.replay_is_diagnostic_only());
    assert_eq!(sr.receipt_bound_symbol_count(), 2);
    assert_eq!(sr.replayed_symbol_count(), 2);
    let pins = sr.pinned_kernel_sha256s().expect("pinned kernel sha256s present");
    assert_eq!(pins.lean_binary_sha256(), PINNED_LEAN_435_BINARY_SHA256);
    assert_eq!(pins.nanoda_sha256(), PINNED_NANODA_435_SHA256);
    assert_eq!(pins.con_ron_sha256(), PINNED_CON_RON_435_SHA256);
    assert_eq!(pins.leanchecker_paranoid_sha256(), PINNED_LEANCHECKER_PARANOID_435_SHA256);
    for sym in sr.symbols() {
        assert!(sym.live_replayed());
        assert!(sym.con_ron_declarations_checked() > 0);
        assert!(sym.nanoda_declarations_checked().expect("nanoda decls") > 0);
    }

    let cli_live = run_cli(&[
        "verify-package-so",
        "--so", so_path.to_str().expect("utf8"),
        "--manifest", env_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
        "--symbol-receipts", bundle_path.to_str().expect("utf8"),
        "--symbol-exports-dir", exports_dir.to_str().expect("utf8"),
        "--require-replayed",
    ]);
    assert_eq!(
        cli_live.status.code(),
        Some(0),
        "CLI live replay failed: stdout={} stderr={}",
        String::from_utf8_lossy(&cli_live.stdout),
        String::from_utf8_lossy(&cli_live.stderr)
    );
    let j = parse_stdout_json(&cli_live);
    assert_eq!(j["status"], "statement_checked_unadmitted");
    assert_eq!(j["authenticated"], true);
    assert_eq!(j["admitted"], false);
    assert_eq!(j["verified"], false);
    assert_eq!(j["live_replayed"], true);
    assert_eq!(j["independent_kernel_verified"], true);
    assert_eq!(j["replayed_symbol_count"], 2);
    assert_eq!(j["verified_symbol_count"], 0);
    assert_eq!(j["symbol_receipts"]["replay_is_diagnostic_only"], true);
    assert_eq!(j["symbol_receipts"]["replayed_symbol_count"], 2);
    assert_eq!(j["verification_mode"], "live_option_b_dual_kernel_replayed");
    assert_eq!(j["unverified_text_bytes"], text_bytes.len());
    assert_eq!(j["wx_clean"], true);
    assert_eq!(j["dt_needed_count"], 0);
    assert_eq!(j["symbol_receipts"]["nanoda_stack_size_bytes"], 8_388_608);
    assert_eq!(j["symbol_receipts"]["pinned_kernel_sha256s"]["nanoda_sha256"], PINNED_NANODA_435_SHA256);
    assert_eq!(j["symbol_receipts"]["pinned_kernel_sha256s"]["con_ron_sha256"], PINNED_CON_RON_435_SHA256);

    // 2b. Sidecar `<symbol>.binding.json` resolution via --symbol-exports-dir when option_b_export omitted
    let mut e_alpha_side = e_alpha.clone();
    let mut e_beta_side = e_beta.clone();
    e_alpha_side.as_object_mut().expect("obj").remove("option_b_export");
    e_beta_side.as_object_mut().expect("obj").remove("option_b_export");
    fs::write(
        exports_dir.join("sym_alpha.binding.json"),
        serde_json::json!({
            "target_theorem": "alpha_bytes_sound",
            "artifact_def": "alphaBytes",
            "artifact_chunked": false,
            "candidate_ssa_blake3": ssa_alpha,
        })
        .to_string(),
    )
    .expect("write alpha sidecar");
    fs::write(
        exports_dir.join("sym_beta.binding.json"),
        serde_json::json!({
            "target_theorem": "beta_bytes_sound",
            "artifact_def": "betaChunks",
            "artifact_chunked": true,
            "candidate_ssa_blake3": ssa_beta,
        })
        .to_string(),
    )
    .expect("write beta sidecar");
    let side_bundle = build_signed_symbol_receipt_bundle(&signer, 2, &env, &so_bytes, vec![e_alpha_side, e_beta_side]);
    let w_side = verify_package_so_with_live_replay(
        &so_bytes,
        &env_json,
        &pubkey,
        None,
        Some(&side_bundle.to_string()),
        Some(&live_cfg),
    )
    .expect("sidecar binding live replay must pass");
    assert!(w_side.live_replayed());
    assert!(w_side.authenticated());
    assert!(!w_side.admitted());
    assert!(!w_side.verified());

    // 3. Offline honesty: without --require-replayed, same bundle returns live_replayed=false!
    let cli_offline = run_cli(&[
        "verify-package-so",
        "--so", so_path.to_str().expect("utf8"),
        "--manifest", env_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
        "--symbol-receipts", bundle_path.to_str().expect("utf8"),
    ]);
    assert_eq!(cli_offline.status.code(), Some(0));
    let jo = parse_stdout_json(&cli_offline);
    assert_eq!(jo["status"], "authenticated_unreplayed");
    assert_eq!(jo["authenticated"], true);
    assert_eq!(jo["admitted"], false);
    assert_eq!(jo["verified"], false);
    assert_eq!(jo["live_replayed"], false);
    assert_eq!(jo["independent_kernel_verified"], false);

    // 4. NEGATIVE CONTROL A: missing export file / --require-replayed without exports -> E_WITNESS_LIVE_REPLAY_REQUIRED
    let empty_dir = dir.path.join("empty_exports");
    fs::create_dir_all(&empty_dir).expect("mkdir empty_exports");
    let cli_missing = run_cli(&[
        "verify-package-so",
        "--so", so_path.to_str().expect("utf8"),
        "--manifest", env_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
        "--symbol-receipts", bundle_path.to_str().expect("utf8"),
        "--symbol-exports-dir", empty_dir.to_str().expect("utf8"),
        "--require-replayed",
    ]);
    assert_eq!(cli_missing.status.code(), Some(1));
    assert_eq!(parse_stdout_json(&cli_missing)["error_code"], "E_WITNESS_LIVE_REPLAY_REQUIRED");

    let cli_no_rcpts = run_cli(&[
        "verify-package-so",
        "--so", so_path.to_str().expect("utf8"),
        "--manifest", env_path.to_str().expect("utf8"),
        "--lms-pubkey-hex", &pk_hex,
        "--require-replayed",
    ]);
    assert_eq!(cli_no_rcpts.status.code(), Some(1));
    assert_eq!(parse_stdout_json(&cli_no_rcpts)["error_code"], "E_WITNESS_LIVE_REPLAY_REQUIRED");

    // 5. NEGATIVE CONTROL B: path traversal `..` and symlink -> E_WITNESS_EXPORT_PATH_FORBIDDEN
    let mut e_trav = e_alpha.clone();
    e_trav["option_b_export"]["ndjson_path"] = serde_json::json!("../exports/sym_alpha.ndjson");
    let trav_bundle = build_signed_symbol_receipt_bundle(&signer, 3, &env, &so_bytes, vec![e_trav, e_beta.clone()]);
    assert_eq!(
        verify_package_so_with_live_replay(
            &so_bytes, &env_json, &pubkey, None, Some(&trav_bundle.to_string()), Some(&live_cfg),
        )
        .expect_err("path traversal must fail closed")
        .code,
        "E_WITNESS_EXPORT_PATH_FORBIDDEN"
    );

    let sym_link_path = exports_dir.join("sym_alpha_link.ndjson");
    std::os::unix::fs::symlink(exports_dir.join("sym_alpha.ndjson"), &sym_link_path).expect("create symlink");
    let mut e_symlink = e_alpha.clone();
    e_symlink["option_b_export"]["ndjson_path"] = serde_json::json!("sym_alpha_link.ndjson");
    let symlink_bundle = build_signed_symbol_receipt_bundle(&signer, 4, &env, &so_bytes, vec![e_symlink, e_beta.clone()]);
    assert_eq!(
        verify_package_so_with_live_replay(
            &so_bytes, &env_json, &pubkey, None, Some(&symlink_bundle.to_string()), Some(&live_cfg),
        )
        .expect_err("symlink export must fail closed")
        .code,
        "E_WITNESS_EXPORT_PATH_FORBIDDEN"
    );

    // 6. NEGATIVE CONTROL C: 1-bit tamper in .so PF_X bytes:
    //    (a) un-resigned -> E_WITNESS_SO_DIGEST_MISMATCH
    let mut tampered_so = so_bytes.clone();
    tampered_so[0x1000] ^= 0x01;
    assert_eq!(
        verify_package_so_with_live_replay(
            &tampered_so, &env_json, &pubkey, None, Some(&bundle_json), Some(&live_cfg),
        )
        .expect_err("1-bit .so PF_X tamper")
        .code,
        "E_WITNESS_SO_DIGEST_MISMATCH"
    );
    //    (b) EVEN IF outer envelope AND symbol receipt bundle are re-signed with tampered artifact_blake3
    //        while keeping the original Lean NDJSON export -> E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH!
    let mut tampered_text = text_bytes.clone();
    tampered_text[0] ^= 0x01;
    let tampered_code_alpha = &tampered_text[..code_alpha.len()];
    let env_tampered = sign_boundary_lms_envelope(&signer, 5, &tampered_so, &tampered_text, rcpt_root, claim_root, cert_root);
    let e_alpha_resigned = make_live_entry(
        "sym_alpha", tampered_code_alpha, &spec_alpha, &stmt_alpha, &ssa_alpha,
        &ndjson_alpha, "sym_alpha.ndjson", "alpha_bytes_sound", "alphaBytes", false,
    );
    let bundle_tampered_resigned = build_signed_symbol_receipt_bundle(
        &signer, 6, &env_tampered, &tampered_so, vec![e_alpha_resigned, e_beta.clone()],
    );
    assert_eq!(
        verify_package_so_with_live_replay(
            &tampered_so,
            &serde_json::to_string(&env_tampered).expect("json"),
            &pubkey,
            None,
            Some(&bundle_tampered_resigned.to_string()),
            Some(&live_cfg),
        )
        .expect_err("re-signed 1-bit .so tamper vs original NDJSON must fail binding")
        .code,
        "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH"
    );

    // 7. NEGATIVE CONTROL D: 1-bit tamper in NDJSON export / spoofed theorem / sorryAx -> E_WITNESS_LIVE_REPLAY_FAILED
    let mut bad_ndjson = ndjson_alpha.clone();
    bad_ndjson[10] ^= 0x01;
    fs::write(exports_dir.join("sym_alpha_tampered.ndjson"), &bad_ndjson).expect("write tampered ndjson");
    let mut e_tampered_nd = e_alpha.clone();
    e_tampered_nd["option_b_export"]["ndjson_path"] = serde_json::json!("sym_alpha_tampered.ndjson");
    let bad_nd_bundle = build_signed_symbol_receipt_bundle(&signer, 7, &env, &so_bytes, vec![e_tampered_nd, e_beta.clone()]);
    assert_eq!(
        verify_package_so_with_live_replay(
            &so_bytes, &env_json, &pubkey, None, Some(&bad_nd_bundle.to_string()), Some(&live_cfg),
        )
        .expect_err("1-bit NDJSON tamper")
        .code,
        "E_WITNESS_LIVE_REPLAY_FAILED"
    );

    let mut e_spoof_thm = e_alpha.clone();
    e_spoof_thm["option_b_export"]["target_theorem"] = serde_json::json!("spoofed_nonexistent_thm");
    let spoof_thm_bundle = build_signed_symbol_receipt_bundle(&signer, 8, &env, &so_bytes, vec![e_spoof_thm, e_beta.clone()]);
    assert_eq!(
        verify_package_so_with_live_replay(
            &so_bytes, &env_json, &pubkey, None, Some(&spoof_thm_bundle.to_string()), Some(&live_cfg),
        )
        .expect_err("spoofed theorem name")
        .code,
        "E_WITNESS_LIVE_REPLAY_FAILED"
    );

    // Real Lean export containing `sorryAx` (even with matching export_blake3 & stmt_blake3!)
    let lean_sorry = format!(
        concat!(
            "def noble_optb_spec_id : String := \"{spec}\"\n",
            "def noble_optb_contract_id : String := \"{contract}\"\n",
            "def noble_optb_abi_id : String := \"{abi}\"\n",
            "def noble_optb_candidate_ssa_blake3 : String := \"{ssa}\"\n",
            "def noble_optb_artifact_blake3 : String := \"{art}\"\n",
            "def alphaBytes : List UInt8 := {bytes}\n",
            "theorem alpha_sorry_sound : alphaBytes = alphaBytes := sorry\n"
        ),
        spec = spec_alpha,
        contract = env.contract_id,
        abi = env.abi_id,
        ssa = ssa_alpha,
        art = art_alpha_hex,
        bytes = format_lean_byte_list(code_alpha),
    );
    let ndjson_sorry = export_real_lean_optb_ndjson(
        &lean_work,
        "SymAlphaSorry",
        &lean_sorry,
        &[
            "alpha_sorry_sound",
            "alphaBytes",
            "noble_optb_spec_id",
            "noble_optb_contract_id",
            "noble_optb_abi_id",
            "noble_optb_candidate_ssa_blake3",
            "noble_optb_artifact_blake3",
        ],
    );
    fs::write(exports_dir.join("sym_alpha_sorry.ndjson"), &ndjson_sorry).expect("write sorry ndjson");
    let stmt_sorry = encode_hex(
        &compute_optb_theorem_ast_blake3_from_ndjson(&ndjson_sorry, "alpha_sorry_sound")
            .expect("sorry stmt ast"),
    );
    let e_sorry = make_live_entry(
        "sym_alpha", code_alpha, &spec_alpha, &stmt_sorry, &ssa_alpha,
        &ndjson_sorry, "sym_alpha_sorry.ndjson", "alpha_sorry_sound", "alphaBytes", false,
    );
    let sorry_bundle = build_signed_symbol_receipt_bundle(&signer, 9, &env, &so_bytes, vec![e_sorry, e_beta]);
    assert_eq!(
        verify_package_so_with_live_replay(
            &so_bytes, &env_json, &pubkey, None, Some(&sorry_bundle.to_string()), Some(&live_cfg),
        )
        .expect_err("sorryAx in NDJSON must fail closed")
        .code,
        "E_WITNESS_LIVE_REPLAY_FAILED"
    );

    // 8. NEGATIVE CONTROL E: Unpinned kernel binaries (--nanoda-bin / --con-ron-bin) -> E_WITNESS_UNPINNED_KERNEL
    let lean_dir = Path::new(DEFAULT_LEAN_BIN).parent().expect("lean parent");
    let fake_bin = dir.write("fake_kernel.sh", b"#!/bin/sh\nexit 0\n");
    for (flag, bad_path, label) in [
        ("--nanoda-bin", fake_bin.to_str().expect("utf8"), "non-nix fake nanoda"),
        ("--nanoda-bin", lean_dir.join("con-ron").to_str().expect("utf8").to_string().leak(), "wrong nix binary for nanoda"),
        ("--con-ron-bin", lean_dir.join("nanoda_bin").to_str().expect("utf8").to_string().leak(), "wrong nix binary for con-ron"),
    ] {
        let cli_unpinned = run_cli(&[
            "verify-package-so",
            "--so", so_path.to_str().expect("utf8"),
            "--manifest", env_path.to_str().expect("utf8"),
            "--lms-pubkey-hex", &pk_hex,
            "--symbol-receipts", bundle_path.to_str().expect("utf8"),
            "--symbol-exports-dir", exports_dir.to_str().expect("utf8"),
            flag, bad_path,
            "--require-replayed",
        ]);
        assert_eq!(cli_unpinned.status.code(), Some(1), "case `{label}` must fail closed");
    assert_eq!(
        parse_stdout_json(&cli_unpinned)["error_code"],
        "E_WITNESS_UNPINNED_KERNEL",
        "case `{label}`"
    );
    }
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
        obligation_sexp: None,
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
        obligation_sexp: None,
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
        obligation_sexp: None,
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
        obligation_sexp: None,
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
        obligation_sexp: None,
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

// ============================================================================
// Trusted `.npkg` Container Verification Tests (`verify-npkg`)
// ============================================================================

struct TestNpkgSymSpec<'a> {
    name: &'a str,
    offset: u32,
    size: u32,
    stack_bound: u32,
    isa: &'a str,
}

struct TestNpkgLayout {
    symtab_off: usize,
    symtab_len: usize,
    metadata_off: usize,
    metadata_len: usize,
    exec_text_off: usize,
    exec_text_len: usize,
    payload_off: usize,
    witness_off: usize,
    approval_off: usize,
}

fn align_up_test(val: usize, align: usize) -> usize {
    let rem = val % align;
    if rem == 0 { val } else { val + (align - rem) }
}

fn decode_hex32_test(hex: &str) -> [u8; 32] {
    assert_eq!(hex.len(), 64);
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = u8::from_str_radix(&hex[i * 2..i * 2 + 2], 16).expect("valid hex");
    }
    out
}

fn rehash_npkg_header(buf: &mut [u8]) {
    let h = blake3::hash(&buf[0..NPKG_HEADER_HASH_COVERED]);
    buf[480..512].copy_from_slice(h.as_bytes());
}

fn build_test_npkg(
    (spec_id_hex, contract_id_hex, abi_id_hex): (&str, &str, &str),
    text_vaddr: u64,
    exec_text: &[u8],
    payload: &[u8],
    syms: &[TestNpkgSymSpec<'_>],
    witness_bytes: Option<&[u8]>,
    approval_bytes: Option<&[u8]>,
) -> (Vec<u8>, TestNpkgLayout) {
    let mut symtab_bytes = Vec::with_capacity(syms.len() * NPKG_SYMTAB_ENTRY_SIZE);
    let mut meta_syms = Vec::with_capacity(syms.len());
    for s in syms {
        let mut entry = [0u8; NPKG_SYMTAB_ENTRY_SIZE];
        entry[..s.name.len()].copy_from_slice(s.name.as_bytes());
        entry[64..68].copy_from_slice(&s.offset.to_le_bytes());
        entry[68..72].copy_from_slice(&s.size.to_le_bytes());
        entry[72..76].copy_from_slice(&s.stack_bound.to_le_bytes());
        entry[80..80 + s.isa.len()].copy_from_slice(s.isa.as_bytes());
        symtab_bytes.extend_from_slice(&entry);
        meta_syms.push(serde_json::json!({
            "name": s.name,
            "vaddr": text_vaddr + u64::from(s.offset),
            "exec_offset": s.offset,
            "size_bytes": s.size,
            "stack_bound_bytes": s.stack_bound,
            "isa_required": s.isa,
        }));
    }

    let metadata_json = serde_json::json!({
        "schema": "npkg-metadata/v1",
        "package_name": "test_verified.so",
        "verification_tier": "T1_NATIVE_BYTES",
        "isa_required": "x86_64",
        "spec_id": spec_id_hex,
        "contract_id": contract_id_hex,
        "abi_id": abi_id_hex,
        "text_vaddr": text_vaddr,
        "symbols": meta_syms,
    });
    let metadata_bytes = serde_json::to_vec(&metadata_json).expect("serialize npkg metadata");

    let witness_slice = witness_bytes.unwrap_or(&[]);
    let approval_slice = approval_bytes.unwrap_or(&[]);

    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = if symtab_bytes.is_empty() {
        0usize
    } else {
        let off = out.len();
        out.extend_from_slice(&symtab_bytes);
        off
    };

    let metadata_off = align_up_test(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(&metadata_bytes);

    let page_sz = usize::try_from(NPKG_PAGE_SIZE).expect("page size");
    let exec_text_off = align_up_test(out.len(), page_sz);
    out.resize(exec_text_off, 0);
    out.extend_from_slice(exec_text);

    let payload_off = align_up_test(out.len(), page_sz);
    out.resize(payload_off, 0);
    out.extend_from_slice(payload);

    let witness_off = if witness_slice.is_empty() {
        0usize
    } else {
        let off = align_up_test(out.len(), 8);
        out.resize(off, 0);
        out.extend_from_slice(witness_slice);
        off
    };

    let approval_off = if approval_slice.is_empty() {
        0usize
    } else {
        let off = align_up_test(out.len(), 8);
        out.resize(off, 0);
        out.extend_from_slice(approval_slice);
        off
    };

    let mut flags = FLAG_HAS_EXEC_TEXT | FLAG_ELF_DYN;
    if !witness_slice.is_empty() {
        flags |= FLAG_HAS_WITNESS;
    }
    if !approval_slice.is_empty() {
        flags |= FLAG_HAS_APPROVAL;
    }

    let symtab_b3 = *blake3::hash(&symtab_bytes).as_bytes();
    let metadata_b3 = *blake3::hash(&metadata_bytes).as_bytes();
    let payload_b3 = *blake3::hash(payload).as_bytes();
    let exec_text_b3 = *blake3::hash(exec_text).as_bytes();
    let witness_b3 = *blake3::hash(witness_slice).as_bytes();
    let approval_b3 = *blake3::hash(approval_slice).as_bytes();

    out[0..8].copy_from_slice(&NPKG_MAGIC);
    out[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&decode_hex32_test(spec_id_hex));
    out[48..80].copy_from_slice(&decode_hex32_test(contract_id_hex));
    out[80..112].copy_from_slice(&decode_hex32_test(abi_id_hex));
    out[112..144].copy_from_slice(&payload_b3);
    out[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
    out[152..156].copy_from_slice(&u32::try_from(syms.len()).expect("u32").to_le_bytes());
    out[156..160].copy_from_slice(&u32::try_from(NPKG_SYMTAB_ENTRY_SIZE).expect("u32").to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(metadata_bytes.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(payload.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    out[208..216].copy_from_slice(&(witness_off as u64).to_le_bytes());
    out[216..224].copy_from_slice(&(witness_slice.len() as u64).to_le_bytes());
    out[224..232].copy_from_slice(&(approval_off as u64).to_le_bytes());
    out[232..240].copy_from_slice(&(approval_slice.len() as u64).to_le_bytes());
    let total_len_u64 = out.len() as u64;
    out[240..248].copy_from_slice(&total_len_u64.to_le_bytes());
    // [248..256] reserved_zero = 0
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&metadata_b3);
    out[320..352].copy_from_slice(&payload_b3);
    out[352..384].copy_from_slice(&exec_text_b3);
    out[384..416].copy_from_slice(&witness_b3);
    out[416..448].copy_from_slice(&approval_b3);
    // [448..480] padding_zero = 0
    rehash_npkg_header(&mut out);

    let layout = TestNpkgLayout {
        symtab_off,
        symtab_len: symtab_bytes.len(),
        metadata_off,
        metadata_len: metadata_bytes.len(),
        exec_text_off,
        exec_text_len: exec_text.len(),
        payload_off,
        witness_off,
        approval_off,
    };
    (out, layout)
}

/// Positive control: same `.npkg`, signed bytes, exact machine theorem and issued receipt.
/// Recheck the export against independently parsed source instead of trusting the bundle.
#[test]
#[ignore = "elaborates 4,226-byte ChaCha20 Lean proof (~55s); fast non-ignored live round-trip runs in p1_2_bound_committed_option_b_receipt_so_npkg_round_trip_and_tamper_kills"]
fn live_certified_symbol_round_trip_requires_receipt_export_and_entry_witness() {
    use noble_pcc::pcc_elf::LeanTrustOptions;
    use noble_pcc::release::{BaseOleanCachePolicy, BaseOleanClosure, PinnedToolchain, VerificationDepth, VerifiedBaseOleanStage};
    use noble_ssa_ast::{parse_store_world_ssa_with_resolver, BuiltinCalleeResolver};
    use noble_witness_check::option_b::{certify_npkg_store_world, certify_store_world_export, LiveReplayConfig, StoreWorldSymbolRequest};
    use std::collections::BTreeMap;

    const THM: &str = "noble_optb_chacha20_sw_pcc_sound_hardened";
    const ENTRY: &str = "NobleRfc8439LoopByteProof.chacha20Block_entry_pre_nonvacuous";
    const BYTES: &str = "NobleRfc8439LoopByteProof.chacha20BlockChunks";
    const NAME: &str = "chacha20_block";
    const STACK: u32 = 1032;
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let proofs = root.join("verification/gpu-lower/proofs");
    let ssa = fs::read_to_string(root.join("kernels/crypto/chacha20_block.nssa")).expect("ssa");
    let parsed = parse_store_world_ssa_with_resolver(&ssa, &BuiltinCalleeResolver::with_builtin_proved_kernels()).expect("parse");
    let dir = TempDir::new("consumer-chacha");
    let chain = PinnedToolchain::verify(Path::new(DEFAULT_LEAN_BIN), &LeanTrustOptions::default()).expect("pins");
    let staged = VerifiedBaseOleanStage::load_or_build(
        &chain, &proofs, BaseOleanClosure::StoreWorldRfc8439,
        BaseOleanCachePolicy::PrebuiltOrCacheRoot {
            prebuilt_root: std::env::var_os(noble_pcc::release::ENV_NOBLE_PCC_BASE_OLEANS_DIR)
                .filter(|v| !v.is_empty())
                .map(PathBuf::from),
            cache_root: std::env::temp_dir().join("noble-witness-rfc8439-base-cache"),
        },
    ).expect("pinned semantics");
    let mut src = fs::read_to_string(proofs.join("NobleRfc8439LoopByteProof.lean")).expect("source");
    let chunks = src.split_once("def chacha20BlockChunks").expect("chunks").1.split_once("])").expect("end").0;
    let code: Vec<u8> = chunks.split("0x").skip(1).map(|v| u8::from_str_radix(&v[..2], 16).expect("byte")).collect();
    assert_eq!(code.len(), 4226);
    let artifact = encode_hex(blake3::hash(&code).as_bytes());
    let signer = TestLmsSigner::from_seed([0xc5; 16], *blake3::hash(b"live-package-fixture").as_bytes());
    let pk = signer.public_key();
    let (so, text) = build_multisymbol_so(&[(NAME, &code, 0x12, None)], &[]);
    let env = sign_boundary_lms_envelope_v2(&signer, 0, &so, &text, u64::from(STACK));
    let approval = serde_json::to_vec(&env).expect("approval");
    let bindings = [
        ("noble_optb_spec_id", env.spec_id.as_str()),
        ("noble_optb_contract_id", env.contract_id.as_str()),
        ("noble_optb_abi_id", env.abi_id.as_str()),
        ("noble_optb_candidate_ssa_blake3", parsed.ssa_blake3()),
        ("noble_optb_artifact_blake3", artifact.as_str()),
    ];
    let mut roots = vec![THM, ENTRY, BYTES];
    for (name, value) in bindings {
        src.push_str(&format!("\ndef {name} : String := \"{value}\"\n"));
        roots.push(name);
    }
    src.push_str(&format!(
        "\ntheorem {THM} :\n\
         \x20\x20X86_64StoreWorldSem.validateStoreWorldLinked NobleRfc8439LoopByteProof.chacha20BlockProg []\n\
         \x20\x20\x20\x20NobleRfc8439LoopByteProof.chacha20BlockChunks NobleRfc8439LoopByteProof.chacha20BlockChunks = true ∧\n\
         \x20\x20(∀ (init : X86_64MemSem.MemAbiInitState) (writable : List NobleMemSem.MemRange) (stackLimit : Nat)\n\
         \x20\x20\x20\x20(stackMem0 : NobleMemSem.Mem)\n\
         \x20\x20\x20\x20(halign : init.rsp0.toNat % 16 = 8)\n\
         \x20\x20\x20\x20(hstack : 1032 ≤ stackLimit)\n\
         \x20\x20\x20\x20(hdisj : X86_64CallLinkSem.StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n\
         \x20\x20\x20\x20(hpre : X86_64StoreWorldSem.SWEntryPreSat NobleRfc8439LoopByteProof.chacha20BlockEntryPre init writable),\n\
         \x20\x20\x20\x20let spec := X86_64StoreWorldSem.evalStoreWorldProg NobleRfc8439LoopByteProof.chacha20BlockProg []\n\
         \x20\x20\x20\x20\x20\x20init.rdi init.rsi init.rdx init.rcx init.mem0\n\
         \x20\x20\x20\x20∀ (havoc : Nat → X86_64CallLinkSem.CallerSavedHavoc),\n\
         \x20\x20\x20\x20\x20\x20∃ (steps : Nat) (post : X86_64CallLinkSem.CallLinkState),\n\
         \x20\x20\x20\x20\x20\x20\x20\x20X86_64StoreWorldSem.ExecStoreWorldLinked NobleRfc8439LoopByteProof.chacha20BlockChunks.flatten []\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20havoc steps (X86_64CallLinkSem.initCallLinkState init writable stackLimit stackMem0) post ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20steps ≤ X86_64StoreWorldSem.swStepBound NobleRfc8439LoopByteProof.chacha20BlockProg [] init ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.rax = spec.1 ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20NobleMemSem.memFramePreserved init.mem0 post.mem writable ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ 1032) :=\n\
         \x20\x20⟨NobleRfc8439LoopByteProof.chacha20Block_validate_linked, NobleRfc8439LoopByteProof.sw_store_world_pcc_sound⟩\n"
    ));
    let export = export_real_lean_store_world_optb_ndjson(staged.path(), &dir.path, "NobleRfc8439LoopByteProof", &src, &roots);
    let ast = compute_optb_theorem_ast_blake3_from_ndjson(&export, THM).expect("translation AST");
    let profile = sign_profile(&signer, 1, SpecProfileIdentityInput {
        spec_id: hex_to_arr32(&env.spec_id), contract_id: hex_to_arr32(&env.contract_id), abi_id: hex_to_arr32(&env.abi_id),
        semantics_closure_blake3: OptionBPinnedBaseClosure::compiled_in_store_world().closure_blake3(),
        target_theorem_ast_blake3: ast, allowed_sw_imports: Vec::new(), max_stack_bytes: u64::from(STACK),
        max_unverified_rx_bytes: 0, hardening_policy: HardeningPolicy::strict_all(),
    });
    let manifest = serde_json::to_string(&profile).expect("profile");
    let cfg = LiveReplayConfig::pinned_default(180_000);
    let request = OptionBStandaloneRequest {
        raw_ndjson: &export, manifest_json: &manifest, pubkey: &pk, resolved_sw_imports: &[],
        target_theorem: THM, artifact_def_name: BYTES, artifact_len: code.len(), artifact_chunked: true,
        expected_candidate_ssa_blake3: parsed.ssa_blake3(), expected_artifact_blake3: &artifact,
        expected_prop_merkle_blake3: Some(&profile.target_theorem_ast_blake3), obligation_sexp: None,
        ssa_source: Some(&ssa), prog_def_name: Some("NobleRfc8439LoopByteProof.chacha20BlockProg"),
        entry_pre_def_name: Some("NobleRfc8439LoopByteProof.chacha20BlockEntryPre"),
        spec_def_name: None, spec_ast_blake3: None, require_spec_verified: false, live_replay: Some(&cfg),
    };
    let issued = certify_store_world_export(&request, ENTRY).expect("consumer certification");
    assert_eq!(issued.verification_depth(), VerificationDepth::CompilationVerified);
    assert!(issued.certified_bound_blake3().is_some(), "live consumer Option B receipt must commit certified_bound_blake3");
    assert_eq!(issued.export_blake3(), encode_hex(blake3::hash(&export).as_bytes()));
    let entry = serde_json::json!({
        "symbol_name": NAME, "spec_id": env.spec_id, "abi_id": env.abi_id, "artifact_blake3": artifact,
        "stmt_blake3": profile.target_theorem_ast_blake3, "claim_id": issued.claim_id(),
        "independent_kernel_verified": issued.con_ron_declarations_checked() > 0,
        "release_receipt_blake3": issued.receipt_blake3(), "release_receipt": issued,
    });
    let bundle = sign_symbol_entries(&signer, 2, (&env.spec_id, &env.contract_id, &env.abi_id), &so, vec![entry]);
    let witness = serde_json::to_vec(&bundle).expect("bundle");
    let authenticate = |receipt: Option<&[u8]>| {
        let sym = TestNpkgSymSpec { name: NAME, offset: 0, size: 4226, stack_bound: STACK, isa: "x86_64" };
        let (pkg, _) = build_test_npkg((&env.spec_id, &env.contract_id, &env.abi_id), 0x1000, &text, &so, &[sym], receipt, Some(&approval));
        verify_npkg_bytes(&NpkgVerifyRequest {
            npkg_bytes: &pkg, pubkey: &pk, manifest_override_json: None,
            symbol_receipts_override_json: None, replay_policy: NpkgReplayPolicy::StaticUnreplayed,
        }).expect("signed bytes")
    };
    let mut inputs = BTreeMap::from([(NAME.to_owned(), StoreWorldSymbolRequest { request, nonvacuous_theorem: ENTRY })]);
    let pkg = authenticate(Some(&witness));
    assert!(!pkg.admitted());
    let checked = certify_npkg_store_world(&pkg, &inputs).expect("recertify from source and exact bytes");
    assert_eq!(checked.npkg_blake3(), pkg.npkg_blake3());
    assert_eq!(checked.receipts()[NAME].receipt_blake3(), issued.receipt_blake3());
    assert_eq!(
        checked.proven_execution_bounds()[NAME].certified_bound_blake3(),
        issued.certified_bound_blake3().expect("bound committed")
    );
    let bare = authenticate(None);
    assert!(bare.authenticated() && !bare.admitted());
    assert_eq!(certify_npkg_store_world(&bare, &inputs).expect_err("missing receipt").code, "E_NPKG_PROOF_COVERAGE");
    inputs.get_mut(NAME).expect("input").nonvacuous_theorem = THM;
    assert!(certify_npkg_store_world(&pkg, &inputs).is_err(), "translation is not an entry witness");
    let input = inputs.get_mut(NAME).expect("input");
    input.nonvacuous_theorem = ENTRY;
    input.request.raw_ndjson = &[];
    assert!(certify_npkg_store_world(&pkg, &inputs).is_err(), "no proof without export");
}

#[test]
fn verify_npkg_positive_static_and_live_triple_kernel_replay_plus_all_tamper_controls() {
    let signer = TestLmsSigner::from_seed([0xd4u8; 16], *blake3::hash(b"npkg-tcb-kp").as_bytes());
    let pubkey = signer.public_key();
    let pk_hex = pubkey.to_hex();
    let claim_root = *blake3::hash(b"npkg-claim-root").as_bytes();
    let rcpt_root = *blake3::hash(b"npkg-rcpt-root").as_bytes();
    let cert_root = *blake3::hash(b"npkg-cert-root").as_bytes();

    let code_alpha: &[u8] = &[0x48, 0x31, 0xC0, 0xC3]; // xor rax, rax; ret (4 B @ offset 0)
    let code_beta: &[u8] = &[0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3]; // mov eax, 42; ret (6 B @ offset 4)
    let (so_bytes, text_bytes) = build_multisymbol_so(
        &[("sym_alpha", code_alpha, 0x12, None), ("sym_beta", code_beta, 0x12, None)],
        &[],
    );
    let env = sign_boundary_lms_envelope(&signer, 0, &so_bytes, &text_bytes, rcpt_root, claim_root, cert_root);
    let env_json = serde_json::to_string_pretty(&env).expect("env json");

    let dir = TempDir::new("verify-npkg");
    let lean_work = dir.path.join("lean_work");
    let exports_dir = dir.path.join("exports");
    fs::create_dir_all(&lean_work).expect("mkdir lean_work");
    fs::create_dir_all(&exports_dir).expect("mkdir exports");

    let spec_alpha = encode_hex(blake3::hash(b"npkg:spec:sym_alpha").as_bytes());
    let spec_beta = encode_hex(blake3::hash(b"npkg:spec:sym_beta").as_bytes());
    let ssa_alpha = encode_hex(blake3::hash(b"npkg:ssa:sym_alpha").as_bytes());
    let ssa_beta = encode_hex(blake3::hash(b"npkg:ssa:sym_beta").as_bytes());
    let art_alpha_hex = encode_hex(blake3::hash(code_alpha).as_bytes());
    let art_beta_hex = encode_hex(blake3::hash(code_beta).as_bytes());

    let lean_alpha = format!(
        concat!(
            "def noble_optb_spec_id : String := \"{spec}\"\n",
            "def noble_optb_contract_id : String := \"{contract}\"\n",
            "def noble_optb_abi_id : String := \"{abi}\"\n",
            "def noble_optb_candidate_ssa_blake3 : String := \"{ssa}\"\n",
            "def noble_optb_artifact_blake3 : String := \"{art}\"\n",
            "def alphaBytes : List UInt8 := {bytes}\n",
            "theorem alpha_bytes_sound : alphaBytes = alphaBytes := rfl\n"
        ),
        spec = spec_alpha,
        contract = env.contract_id,
        abi = env.abi_id,
        ssa = ssa_alpha,
        art = art_alpha_hex,
        bytes = format_lean_byte_list(code_alpha),
    );
    let ndjson_alpha = export_real_lean_optb_ndjson(
        &lean_work,
        "NpkgAlphaOptB",
        &lean_alpha,
        &[
            "alpha_bytes_sound",
            "alphaBytes",
            "noble_optb_spec_id",
            "noble_optb_contract_id",
            "noble_optb_abi_id",
            "noble_optb_candidate_ssa_blake3",
            "noble_optb_artifact_blake3",
        ],
    );
    fs::write(exports_dir.join("sym_alpha.ndjson"), &ndjson_alpha).expect("write sym_alpha.ndjson");
    // Also place copies next to the .npkg in `dir.path` to test default parent-dir resolution!
    dir.write("sym_alpha.ndjson", &ndjson_alpha);

    let lean_beta = format!(
        concat!(
            "def noble_optb_spec_id : String := \"{spec}\"\n",
            "def noble_optb_contract_id : String := \"{contract}\"\n",
            "def noble_optb_abi_id : String := \"{abi}\"\n",
            "def noble_optb_candidate_ssa_blake3 : String := \"{ssa}\"\n",
            "def noble_optb_artifact_blake3 : String := \"{art}\"\n",
            "def betaChunk0 : List UInt8 := {c0}\n",
            "def betaChunk1 : List UInt8 := {c1}\n",
            "def betaChunks : List (List UInt8) := [betaChunk0, betaChunk1]\n",
            "theorem beta_bytes_sound : betaChunks = betaChunks := rfl\n"
        ),
        spec = spec_beta,
        contract = env.contract_id,
        abi = env.abi_id,
        ssa = ssa_beta,
        art = art_beta_hex,
        c0 = format_lean_byte_list(&code_beta[..3]),
        c1 = format_lean_byte_list(&code_beta[3..]),
    );
    let ndjson_beta = export_real_lean_optb_ndjson(
        &lean_work,
        "NpkgBetaOptB",
        &lean_beta,
        &[
            "beta_bytes_sound",
            "betaChunks",
            "noble_optb_spec_id",
            "noble_optb_contract_id",
            "noble_optb_abi_id",
            "noble_optb_candidate_ssa_blake3",
            "noble_optb_artifact_blake3",
        ],
    );
    fs::write(exports_dir.join("sym_beta.ndjson"), &ndjson_beta).expect("write sym_beta.ndjson");
    dir.write("sym_beta.ndjson", &ndjson_beta);

    let stmt_alpha = encode_hex(
        &compute_optb_theorem_ast_blake3_from_ndjson(&ndjson_alpha, "alpha_bytes_sound")
            .expect("alpha stmt"),
    );
    let stmt_beta = encode_hex(
        &compute_optb_theorem_ast_blake3_from_ndjson(&ndjson_beta, "beta_bytes_sound")
            .expect("beta stmt"),
    );

    let make_entry = |sym: &str,
                      code: &[u8],
                      spec: &str,
                      stmt: &str,
                      ssa: &str,
                      ndjson: &[u8],
                      ndjson_rel: &str,
                      thm: &str,
                      art_def: &str,
                      chunked: bool| {
        let art_b3 = *blake3::hash(code).as_bytes();
        let claim_b3 = *blake3::hash(format!("npkg-claim:{sym}").as_bytes()).as_bytes();
        let closure = *blake3::hash(format!("npkg-closure:{sym}").as_bytes()).as_bytes();
        let mut rcpt = build_valid_v2_receipt_json("option_b_verified_export", art_b3, claim_b3, closure, closure);
        rcpt["export_blake3"] = serde_json::json!(encode_hex(blake3::hash(ndjson).as_bytes()));
        let rcpt_b3 = compute_v2_receipt_digest(&rcpt);
        rcpt["receipt_blake3"] = serde_json::json!(rcpt_b3);
        serde_json::json!({
            "symbol_name": sym,
            "spec_id": spec,
            "abi_id": env.abi_id,
            "artifact_blake3": encode_hex(&art_b3),
            "stmt_blake3": stmt,
            "claim_id": encode_hex(&claim_b3),
            "independent_kernel_verified": true,
            "release_receipt_blake3": rcpt_b3,
            "release_receipt": rcpt,
            "lms_receipt_signature_hex": null,
            "option_b_export": {
                "ndjson_path": ndjson_rel,
                "target_theorem": thm,
                "artifact_def": art_def,
                "artifact_chunked": chunked,
                "candidate_ssa_blake3": ssa,
            }
        })
    };

    let e_alpha = make_entry(
        "sym_alpha", code_alpha, &spec_alpha, &stmt_alpha, &ssa_alpha,
        &ndjson_alpha, "sym_alpha.ndjson", "alpha_bytes_sound", "alphaBytes", false,
    );
    let e_beta = make_entry(
        "sym_beta", code_beta, &spec_beta, &stmt_beta, &ssa_beta,
        &ndjson_beta, "sym_beta.ndjson", "beta_bytes_sound", "betaChunks", true,
    );
    let bundle = build_signed_symbol_receipt_bundle(&signer, 1, &env, &so_bytes, vec![e_alpha, e_beta]);
    let bundle_json = serde_json::to_string_pretty(&bundle).expect("bundle json");

    let syms = [
        TestNpkgSymSpec { name: "sym_alpha", offset: 0, size: 4, stack_bound: 16, isa: "x86_64" },
        TestNpkgSymSpec { name: "sym_beta", offset: 4, size: 6, stack_bound: 32, isa: "x86_64" },
    ];
    let (npkg_bytes, layout) = build_test_npkg(
        (&env.spec_id, &env.contract_id, &env.abi_id),
        0x1000,
        &text_bytes,
        &so_bytes,
        &syms,
        Some(bundle_json.as_bytes()),
        Some(env_json.as_bytes()),
    );
    let npkg_path = dir.write("self_contained.npkg", &npkg_bytes);
    let pubkey_json_path = dir.write(
        "pubkey.json",
        serde_json::json!({ "lms_pubkey_hex": pk_hex }).to_string().as_bytes(),
    );

    // 1. POSITIVE CONTROL A: Self-contained `.npkg` static verification (library + CLI with --pubkey-json & --pubkey-hex)
    let w_static = verify_npkg_bytes(&NpkgVerifyRequest {
        npkg_bytes: &npkg_bytes,
        pubkey: &pubkey,
        manifest_override_json: None,
        symbol_receipts_override_json: None,
        replay_policy: NpkgReplayPolicy::StaticUnreplayed,
    })
    .expect("self-contained static .npkg MUST admit");
    assert_eq!(w_static.schema(), NPKG_WITNESS_SCHEMA);
    assert_eq!(w_static.status(), NPKG_STATIC_UNREPLAYED_STATUS);
    assert_eq!(w_static.status(), "authenticated_unreplayed");
    assert!(w_static.authenticated());
    assert!(!w_static.admitted(), "static authentication must not admit a proof");
    assert_eq!(noble_witness_check::option_b::certify_npkg_store_world(&w_static, &Default::default())
        .expect_err("a complete signed bundle is not a consumer program").code, "E_NPKG_PROOF_COVERAGE");
    assert!(!w_static.verified(), "static authentication must not mark verified");
    assert!(!w_static.live_replayed());
    assert!(!w_static.independent_kernel_verified());
    assert_eq!(w_static.unverified_text_bytes(), w_static.exec_text_len());
    assert_eq!(w_static.uncovered_text_bytes(), 0);
    assert!(w_static.wx_clean());
    assert_eq!(w_static.npkg_blake3(), encode_hex(blake3::hash(&npkg_bytes).as_bytes()));
    assert_eq!(w_static.artifact_blake3(), w_static.so_blake3());
    assert_eq!(w_static.exec_text_off(), layout.exec_text_off as u64);
    assert_eq!(w_static.exec_text_len(), text_bytes.len() as u64);
    assert_eq!(w_static.exported_symbol_count(), 2);
    assert_eq!(w_static.authenticated_symbol_count(), 2);
    assert_eq!(w_static.replayed_symbol_count(), 0);
    assert_eq!(w_static.verified_symbol_count(), 0);
    assert_eq!(w_static.symbols().len(), 2);
    assert_eq!(w_static.symbols()[0].name(), "sym_alpha");
    assert_eq!(w_static.symbols()[1].name(), "sym_beta");

    let cli_static = run_cli(&[
        "verify-npkg",
        "--npkg", npkg_path.to_str().expect("utf8"),
        "--pubkey-json", pubkey_json_path.to_str().expect("utf8"),
    ]);
    assert_eq!(
        cli_static.status.code(),
        Some(0),
        "CLI static verify-npkg failed: {}",
        String::from_utf8_lossy(&cli_static.stdout)
    );
    let js = parse_stdout_json(&cli_static);
    assert_eq!(js["schema"], "noble-witness-check-npkg/v1");
    assert_eq!(js["status"], "authenticated_unreplayed");
    assert_eq!(js["authenticated"], true);
    assert_eq!(js["admitted"], false);
    assert_eq!(js["verified"], false);
    assert_eq!(js["live_replayed"], false);
    assert_eq!(js["independent_kernel_verified"], false);
    assert_eq!(js["unverified_text_bytes"], js["exec_text_len"]);
    assert_eq!(js["uncovered_text_bytes"], 0);
    assert_eq!(js["wx_clean"], true);
    assert_eq!(js["npkg_blake3"], encode_hex(blake3::hash(&npkg_bytes).as_bytes()));
    assert_eq!(js["spec_id"], env.spec_id);
    assert_eq!(js["contract_id"], env.contract_id);
    assert_eq!(js["abi_id"], env.abi_id);
    assert_eq!(js["exported_symbol_count"], 2);
    assert_eq!(js["authenticated_symbol_count"], 2);
    assert_eq!(js["replayed_symbol_count"], 0);
    assert_eq!(js["verified_symbol_count"], 0);
    assert!(js["symbol_receipts"].is_object());

    let cli_hex = run_cli(&[
        "verify-npkg",
        "--npkg", npkg_path.to_str().expect("utf8"),
        "--pubkey-hex", &pk_hex,
    ]);
    assert_eq!(cli_hex.status.code(), Some(0));

    // 2. POSITIVE CONTROL B: Self-contained `.npkg` LIVE triple-kernel replay (`--require-replayed`)
    //    (Both default parent-dir export resolution AND explicit `--symbol-exports-dir`)
    let cli_live_default_dir = run_cli(&[
        "verify-npkg",
        "--npkg", npkg_path.to_str().expect("utf8"),
        "--pubkey-json", pubkey_json_path.to_str().expect("utf8"),
        "--require-replayed",
    ]);
    assert_eq!(
        cli_live_default_dir.status.code(),
        Some(0),
        "CLI live verify-npkg failed: {}",
        String::from_utf8_lossy(&cli_live_default_dir.stdout)
    );
    let jl = parse_stdout_json(&cli_live_default_dir);
    assert_eq!(jl["schema"], "noble-witness-check-npkg/v1");
    assert_eq!(jl["status"], NPKG_LIVE_REPLAYED_STATUS);
    assert_eq!(jl["status"], "statement_checked_unadmitted");
    assert_eq!(jl["authenticated"], true);
    assert_eq!(jl["admitted"], false);
    assert_eq!(jl["verified"], false);
    assert_eq!(jl["live_replayed"], true);
    assert_eq!(jl["independent_kernel_verified"], true);
    assert_eq!(jl["unverified_text_bytes"], jl["exec_text_len"]);
    assert_eq!(jl["uncovered_text_bytes"], 0);
    assert_eq!(jl["wx_clean"], true);
    assert_eq!(jl["exported_symbol_count"], 2);
    assert_eq!(jl["authenticated_symbol_count"], 2);
    assert_eq!(jl["replayed_symbol_count"], 2);
    assert_eq!(jl["verified_symbol_count"], 0);
    assert_eq!(jl["symbol_receipts"]["live_replayed"], true);
    assert_eq!(jl["symbol_receipts"]["replay_is_diagnostic_only"], true);
    assert_eq!(jl["symbol_receipts"]["replayed_symbol_count"], 2);
    assert_eq!(jl["symbol_receipts"]["nanoda_stack_size_bytes"], 8_388_608);
    assert_eq!(jl["symbol_receipts"]["pinned_kernel_sha256s"]["nanoda_sha256"], PINNED_NANODA_435_SHA256);
    assert_eq!(jl["symbol_receipts"]["pinned_kernel_sha256s"]["con_ron_sha256"], PINNED_CON_RON_435_SHA256);
    assert_eq!(
        jl["symbol_receipts"]["pinned_kernel_sha256s"]["leanchecker_paranoid_sha256"],
        PINNED_LEANCHECKER_PARANOID_435_SHA256
    );

    let live_cfg = PackageSoLiveReplayConfig::pinned_default(Some(exports_dir.clone()), 60_000);
    let w_live = verify_npkg_bytes(&NpkgVerifyRequest {
        npkg_bytes: &npkg_bytes,
        pubkey: &pubkey,
        manifest_override_json: None,
        symbol_receipts_override_json: None,
        replay_policy: NpkgReplayPolicy::RequireLiveReplay(&live_cfg),
    })
    .expect("library live replay MUST pass");
    assert_eq!(w_live.status(), NPKG_LIVE_REPLAYED_STATUS);
    assert!(w_live.authenticated());
    assert!(!w_live.admitted());
    assert!(!w_live.verified());
    assert!(w_live.live_replayed());
    assert!(w_live.independent_kernel_verified());
    assert_eq!(w_live.replayed_symbol_count(), 2);
    assert_eq!(w_live.verified_symbol_count(), 0);

    // 3. NEGATIVE CONTROLS: 1-bit tamper in EVERY section + header + zero-padding gap!
    let check_npkg_err = |mutated: &[u8], expected_code: &str, label: &str| {
        let err = verify_npkg_bytes(&NpkgVerifyRequest {
            npkg_bytes: mutated,
            pubkey: &pubkey,
            manifest_override_json: None,
            symbol_receipts_override_json: None,
            replay_policy: NpkgReplayPolicy::StaticUnreplayed,
        })
        .expect_err(&format!("case `{label}` MUST fail closed"));
        assert_eq!(err.code, expected_code, "case `{label}` got unexpected error: {err}");
    };

    // 3a. 1-bit tamper in header (spec_id byte) -> E_NPKG_HEADER_HASH_MISMATCH
    let mut bad_hdr = npkg_bytes.clone();
    bad_hdr[20] ^= 0x01;
    check_npkg_err(&bad_hdr, "E_NPKG_HEADER_HASH_MISMATCH", "1-bit header tamper");

    // 3b. 1-bit tamper in symtab -> E_NPKG_SECTION_HASH_MISMATCH
    let mut bad_sym = npkg_bytes.clone();
    bad_sym[layout.symtab_off + 1] ^= 0x01;
    check_npkg_err(&bad_sym, "E_NPKG_SECTION_HASH_MISMATCH", "1-bit symtab tamper");

    // 3c. 1-bit tamper in metadata -> E_NPKG_SECTION_HASH_MISMATCH
    let mut bad_meta = npkg_bytes.clone();
    bad_meta[layout.metadata_off + 5] ^= 0x01;
    check_npkg_err(&bad_meta, "E_NPKG_SECTION_HASH_MISMATCH", "1-bit metadata tamper");

    // 3d. 1-bit tamper in exec_text -> E_NPKG_SECTION_HASH_MISMATCH
    let mut bad_exec = npkg_bytes.clone();
    bad_exec[layout.exec_text_off] ^= 0x01;
    check_npkg_err(&bad_exec, "E_NPKG_SECTION_HASH_MISMATCH", "1-bit exec_text tamper");

    // 3e. 1-bit tamper in payload -> E_NPKG_SECTION_HASH_MISMATCH
    let mut bad_pay = npkg_bytes.clone();
    bad_pay[layout.payload_off + 0x1000] ^= 0x01;
    check_npkg_err(&bad_pay, "E_NPKG_SECTION_HASH_MISMATCH", "1-bit payload tamper");

    // 3f. 1-bit tamper in witness -> E_NPKG_SECTION_HASH_MISMATCH
    let mut bad_wit = npkg_bytes.clone();
    bad_wit[layout.witness_off + 4] ^= 0x01;
    check_npkg_err(&bad_wit, "E_NPKG_SECTION_HASH_MISMATCH", "1-bit witness tamper");

    // 3g. 1-bit tamper in approval -> E_NPKG_SECTION_HASH_MISMATCH
    let mut bad_app = npkg_bytes.clone();
    bad_app[layout.approval_off + 4] ^= 0x01;
    check_npkg_err(&bad_app, "E_NPKG_SECTION_HASH_MISMATCH", "1-bit approval tamper");

    // 3h. 1-bit tamper in inter-section zero-padding gap -> E_NPKG_NONZERO_PADDING
    let gap_idx = layout.metadata_off + layout.metadata_len + 1;
    assert!(gap_idx < layout.exec_text_off, "expected non-empty alignment gap before exec_text");
    let mut bad_pad = npkg_bytes.clone();
    bad_pad[gap_idx] = 0x01;
    check_npkg_err(&bad_pad, "E_NPKG_NONZERO_PADDING", "1-bit zero-padding gap tamper");

    // 3i. Non-zero trailing padding byte (with updated total_file_len + rehashed header) -> E_NPKG_NONZERO_PADDING
    let mut bad_trail = npkg_bytes.clone();
    bad_trail.push(0x42);
    let new_len = bad_trail.len() as u64;
    bad_trail[240..248].copy_from_slice(&new_len.to_le_bytes());
    rehash_npkg_header(&mut bad_trail);
    check_npkg_err(&bad_trail, "E_NPKG_NONZERO_PADDING", "trailing nonzero byte");

    // 3j. Structural header attacks: bad magic, unknown flags, non-zero reserved, unaligned exec_text_off
    let mut bad_magic = npkg_bytes.clone();
    bad_magic[0] = b'X';
    check_npkg_err(&bad_magic, "E_NPKG_BAD_MAGIC", "bad magic");

    let mut bad_flags = npkg_bytes.clone();
    let bogus_flags: u32 = FLAG_HAS_EXEC_TEXT | FLAG_ELF_DYN | FLAG_HAS_WITNESS | FLAG_HAS_APPROVAL | (1 << 31);
    bad_flags[12..16].copy_from_slice(&bogus_flags.to_le_bytes());
    rehash_npkg_header(&mut bad_flags);
    check_npkg_err(&bad_flags, "E_NPKG_UNKNOWN_FLAGS", "unknown flag bits");

    let mut bad_reserved = npkg_bytes.clone();
    bad_reserved[248] = 1;
    rehash_npkg_header(&mut bad_reserved);
    check_npkg_err(&bad_reserved, "E_NPKG_NONZERO_RESERVED", "non-zero reserved_zero");

    let mut bad_align = npkg_bytes.clone();
    let unaligned_exec = (layout.exec_text_off as u64) + 16;
    bad_align[192..200].copy_from_slice(&unaligned_exec.to_le_bytes());
    rehash_npkg_header(&mut bad_align);
    check_npkg_err(&bad_align, "E_NPKG_UNALIGNED_SECTION", "unaligned exec_text_off");

    let mut truncated = npkg_bytes.clone();
    truncated.pop();
    check_npkg_err(&truncated, "E_NPKG_LENGTH_MISMATCH", "truncated file");

    // 4. SEMANTIC ATTACK A: Re-hashed `exec_text` diverging from ELF64 `PF_X` -> E_NPKG_EXEC_TEXT_MISMATCH
    let mut diverge_exec = npkg_bytes.clone();
    diverge_exec[layout.exec_text_off] ^= 0x01;
    let new_exec_b3 = blake3::hash(&diverge_exec[layout.exec_text_off..layout.exec_text_off + layout.exec_text_len]);
    diverge_exec[352..384].copy_from_slice(new_exec_b3.as_bytes());
    rehash_npkg_header(&mut diverge_exec);
    check_npkg_err(&diverge_exec, "E_NPKG_EXEC_TEXT_MISMATCH", "re-hashed exec_text vs ELF64 PF_X");

    // 5. SEMANTIC ATTACK B: Re-hashed symtab offset tampering -> E_NPKG_SYMTAB_MISMATCH
    let mut tamper_sym_off = npkg_bytes.clone();
    // Shift sym_alpha offset from 0 -> 1 (still inside 10-byte exec_text: 1+4 <= 10!)
    tamper_sym_off[layout.symtab_off + 64..layout.symtab_off + 68].copy_from_slice(&1u32.to_le_bytes());
    let new_sym_b3 = blake3::hash(&tamper_sym_off[layout.symtab_off..layout.symtab_off + layout.symtab_len]);
    tamper_sym_off[256..288].copy_from_slice(new_sym_b3.as_bytes());
    rehash_npkg_header(&mut tamper_sym_off);
    check_npkg_err(&tamper_sym_off, "E_NPKG_SYMTAB_MISMATCH", "re-hashed symtab offset tamper");

    // 6. SEMANTIC ATTACK C: Re-hashed symtab with non-zero byte after NUL -> E_NPKG_BAD_SYMBOL
    let mut bad_nul = npkg_bytes.clone();
    bad_nul[layout.symtab_off + 60] = 0x55;
    let bad_nul_b3 = blake3::hash(&bad_nul[layout.symtab_off..layout.symtab_off + layout.symtab_len]);
    bad_nul[256..288].copy_from_slice(bad_nul_b3.as_bytes());
    rehash_npkg_header(&mut bad_nul);
    check_npkg_err(&bad_nul, "E_NPKG_BAD_SYMBOL", "non-zero byte after NUL in symtab name");

    // 7. SEMANTIC ATTACK D: Header identity (`spec_id`) diverging from verified LMS approval -> E_NPKG_IDENTITY_MISMATCH
    let spoof_spec = encode_hex(blake3::hash(b"spoofed-spec-id").as_bytes());
    let (bad_id_npkg, _) = build_test_npkg(
        (&spoof_spec, &env.contract_id, &env.abi_id),
        0x1000,
        &text_bytes,
        &so_bytes,
        &syms,
        Some(bundle_json.as_bytes()),
        Some(env_json.as_bytes()),
    );
    check_npkg_err(&bad_id_npkg, "E_NPKG_IDENTITY_MISMATCH", "header spec_id vs LMS approval");

    // 8. NEGATIVE CONTROL E: Missing live replay under `--require-replayed` -> E_WITNESS_LIVE_REPLAY_REQUIRED
    //    (a) .npkg without embedded witness under --require-replayed
    let (no_wit_npkg, _) = build_test_npkg(
        (&env.spec_id, &env.contract_id, &env.abi_id),
        0x1000,
        &text_bytes,
        &so_bytes,
        &syms,
        None,
        Some(env_json.as_bytes()),
    );
    let no_wit_path = dir.write("no_witness.npkg", &no_wit_npkg);
    let cli_no_wit = run_cli(&[
        "verify-npkg",
        "--npkg", no_wit_path.to_str().expect("utf8"),
        "--pubkey-json", pubkey_json_path.to_str().expect("utf8"),
        "--require-replayed",
    ]);
    assert_eq!(cli_no_wit.status.code(), Some(1));
    assert_eq!(parse_stdout_json(&cli_no_wit)["error_code"], "E_WITNESS_LIVE_REPLAY_REQUIRED");

    //    (b) Self-contained .npkg with empty exports dir -> E_WITNESS_LIVE_REPLAY_REQUIRED
    let empty_dir = dir.path.join("empty_npkg_exports");
    fs::create_dir_all(&empty_dir).expect("mkdir empty_npkg_exports");
    let cli_empty_exports = run_cli(&[
        "verify-npkg",
        "--npkg", npkg_path.to_str().expect("utf8"),
        "--pubkey-json", pubkey_json_path.to_str().expect("utf8"),
        "--symbol-exports-dir", empty_dir.to_str().expect("utf8"),
        "--require-replayed",
    ]);
    assert_eq!(cli_empty_exports.status.code(), Some(1));
    assert_eq!(parse_stdout_json(&cli_empty_exports)["error_code"], "E_WITNESS_LIVE_REPLAY_REQUIRED");

    // 9. NEGATIVE CONTROL F: Missing approval & disagreeing CLI --manifest / --symbol-receipts overrides
    let (bare_npkg, _) = build_test_npkg(
        (&env.spec_id, &env.contract_id, &env.abi_id),
        0x1000,
        &text_bytes,
        &so_bytes,
        &syms,
        None,
        None,
    );
    check_npkg_err(&bare_npkg, "E_NPKG_MISSING_APPROVAL", "missing approval and --manifest");

    // Detached override on bare .npkg succeeds!
    let w_detached = verify_npkg_bytes(&NpkgVerifyRequest {
        npkg_bytes: &bare_npkg,
        pubkey: &pubkey,
        manifest_override_json: Some(&env_json),
        symbol_receipts_override_json: Some(&bundle_json),
        replay_policy: NpkgReplayPolicy::StaticUnreplayed,
    })
    .expect("detached --manifest + --symbol-receipts on bare .npkg MUST pass");
    assert!(w_detached.authenticated());
    assert!(!w_detached.admitted());
    assert!(!w_detached.verified());
    assert_eq!(w_detached.authenticated_symbol_count(), 2);
    assert_eq!(w_detached.verified_symbol_count(), 0);

    // Detached override WITHOUT receipts authenticates bytes but claims no symbol proofs.
    let w_detached_no_rcpts = verify_npkg_bytes(&NpkgVerifyRequest {
        npkg_bytes: &bare_npkg,
        pubkey: &pubkey,
        manifest_override_json: Some(&env_json),
        symbol_receipts_override_json: None,
        replay_policy: NpkgReplayPolicy::StaticUnreplayed,
    })
    .expect("detached --manifest alone on bare .npkg MUST authenticate");
    assert!(w_detached_no_rcpts.authenticated());
    assert!(!w_detached_no_rcpts.admitted());
    assert_eq!(noble_witness_check::option_b::certify_npkg_store_world(&w_detached_no_rcpts, &Default::default())
        .expect_err("detached envelope cannot supply proof receipts").code, "E_NPKG_PROOF_COVERAGE");
    assert!(!w_detached_no_rcpts.verified());
    assert!(w_detached_no_rcpts.symbol_receipts().is_none());
    assert_eq!(w_detached_no_rcpts.verified_symbol_count(), 0);

    // Disagreeing --manifest against embedded approval fails closed!
    let other_env = sign_boundary_lms_envelope(&signer, 2, &so_bytes, &text_bytes, rcpt_root, claim_root, cert_root);
    let other_env_json = serde_json::to_string(&other_env).expect("other env");
    let err_ov_app = verify_npkg_bytes(&NpkgVerifyRequest {
        npkg_bytes: &npkg_bytes,
        pubkey: &pubkey,
        manifest_override_json: Some(&other_env_json),
        symbol_receipts_override_json: None,
        replay_policy: NpkgReplayPolicy::StaticUnreplayed,
    })
    .expect_err("disagreeing --manifest override must fail closed");
    assert_eq!(err_ov_app.code, "E_NPKG_APPROVAL_MISMATCH");

    // 10. Pubkey JSON parsing & CLI mutex checks
    assert_eq!(
        parse_lms_pubkey_json(&serde_json::json!({ "pubkey_hex": pk_hex }).to_string())
            .expect("pubkey_hex alias")
            .to_hex(),
        pk_hex
    );
    assert_eq!(
        parse_lms_pubkey_json(&format!("{{\"lms_pubkey_hex\":\"{pk_hex}\",\"pubkey_hex\":\"{}\"}}", "00".repeat(56)))
            .expect_err("disagreeing pubkey aliases")
            .code,
        "E_WITNESS_INVALID_PUBKEY_JSON"
    );
    let cli_both_pk = run_cli(&[
        "verify-npkg",
        "--npkg", npkg_path.to_str().expect("utf8"),
        "--pubkey-json", pubkey_json_path.to_str().expect("utf8"),
        "--pubkey-hex", &pk_hex,
    ]);
    assert_eq!(cli_both_pk.status.code(), Some(2));
    assert_eq!(parse_stdout_json(&cli_both_pk)["error_code"], "E_USAGE");

    // 11. Keyless consumer-pinned `--pinned-spec-manifest` (`noble-pinned-spec-manifest/v2`) mode
    assert_eq!(w_static.auth_mode(), "lms_pubkey");
    assert_eq!(js["auth_mode"], "lms_pubkey");

    let mut keyless_bundle = bundle.clone();
    keyless_bundle["signature_kind"] = serde_json::json!("none");
    keyless_bundle["lms_signature_hex"] = serde_json::json!("");
    let keyless_bundle_json = serde_json::to_string_pretty(&keyless_bundle).expect("keyless bundle json");
    let (keyless_npkg_bytes, _) = build_test_npkg(
        (&env.spec_id, &env.contract_id, &env.abi_id),
        0x1000,
        &text_bytes,
        &so_bytes,
        &syms,
        Some(keyless_bundle_json.as_bytes()),
        Some(env_json.as_bytes()),
    );
    let keyless_npkg_path = dir.write("self_contained_keyless.npkg", &keyless_npkg_bytes);
    let npkg_path = keyless_npkg_path;

    let pin = |spec: &str, art: &str, off: u32| {
        let stmt = if spec == spec_alpha {
            stmt_alpha.clone()
        } else if spec == spec_beta {
            stmt_beta.clone()
        } else {
            "00".repeat(32)
        };
        serde_json::json!({
            "spec_id": spec,
            "stmt_blake3": stmt,
            "artifact_blake3": art,
            "exec_offset": off,
        })
    };
    let spec_manifest_json = serde_json::json!({
        "schema": "noble-pinned-spec-manifest/v2",
        "abi_id": env.abi_id,
        "contract_id": env.contract_id,
        "symbols": {
            "sym_alpha": pin(&spec_alpha, &art_alpha_hex, 0),
            "sym_beta": pin(&spec_beta, &art_beta_hex, 4),
        }
    });
    let spec_manifest_path = dir.write(
        "spec_pins.json",
        serde_json::to_string_pretty(&spec_manifest_json).expect("spec pins json").as_bytes(),
    );

    // 11a. Positive keyless static `--pinned-spec-manifest`
    let cli_keyless_static = run_cli(&[
        "verify-npkg",
        "--npkg", npkg_path.to_str().expect("utf8"),
        "--pinned-spec-manifest", spec_manifest_path.to_str().expect("utf8"),
    ]);
    assert!(
        cli_keyless_static.status.success(),
        "keyless static verify-npkg failed: {}",
        String::from_utf8_lossy(&cli_keyless_static.stdout)
    );
    let jks = parse_stdout_json(&cli_keyless_static);
    assert_eq!(jks["auth_mode"], "pinned_spec_id_zero_key");
    assert_eq!(jks["status"], "authenticated_unreplayed");
    assert_eq!(jks["authenticated"], true);
    assert_eq!(jks["admitted"], false);
    assert_eq!(jks["verified"], false);
    assert_eq!(jks["live_replayed"], false);
    assert_eq!(jks["exported_symbol_count"], 2);
    assert_eq!(jks["authenticated_symbol_count"], 2);
    assert_eq!(jks["replayed_symbol_count"], 0);
    assert_eq!(jks["verified_symbol_count"], 0);
    assert_eq!(jks["pinned_spec_ids"]["sym_alpha"], spec_alpha);
    assert_eq!(jks["pinned_spec_ids"]["sym_beta"], spec_beta);

    // 11b. Positive keyless LIVE triple-kernel replay (`--pinned-spec-manifest --require-replayed`)
    let cli_keyless_live = run_cli(&[
        "verify-npkg",
        "--npkg", npkg_path.to_str().expect("utf8"),
        "--pinned-spec-manifest", spec_manifest_path.to_str().expect("utf8"),
        "--symbol-exports-dir", exports_dir.to_str().expect("utf8"),
        "--require-replayed",
    ]);
    assert!(
        cli_keyless_live.status.success(),
        "keyless live verify-npkg failed: {}",
        String::from_utf8_lossy(&cli_keyless_live.stdout)
    );
    let jkl = parse_stdout_json(&cli_keyless_live);
    assert_eq!(jkl["auth_mode"], "pinned_spec_id_zero_key");
    assert_eq!(jkl["status"], "statement_checked_unadmitted");
    assert_eq!(jkl["authenticated"], true);
    assert_eq!(jkl["admitted"], false);
    assert_eq!(jkl["verified"], false);
    assert_eq!(jkl["live_replayed"], true);
    assert_eq!(jkl["independent_kernel_verified"], true);
    assert_eq!(jkl["replayed_symbol_count"], 2);
    assert_eq!(jkl["verified_symbol_count"], 0);

    // 11c. Positive keyless v2 manifest on an `.npkg` with NO `approval` section; the removed
    //      spec-only `--pinned-spec-id` flag fails closed with E_USAGE.
    let (zero_approval_npkg, _) = build_test_npkg(
        (&env.spec_id, &env.contract_id, &env.abi_id),
        0x1000,
        &text_bytes,
        &so_bytes,
        &syms,
        Some(keyless_bundle_json.as_bytes()),
        None,
    );
    let zero_approval_path = dir.write("keyless_only.npkg", &zero_approval_npkg);
    let cli_zero_approval = run_cli(&[
        "verify-npkg",
        "--npkg", zero_approval_path.to_str().expect("utf8"),
        "--pinned-spec-manifest", spec_manifest_path.to_str().expect("utf8"),
    ]);
    assert!(
        cli_zero_approval.status.success(),
        "keyless v2 manifest on zero-approval .npkg failed: {}",
        String::from_utf8_lossy(&cli_zero_approval.stdout)
    );
    let jza = parse_stdout_json(&cli_zero_approval);
    assert_eq!(jza["auth_mode"], "pinned_spec_id_zero_key");
    assert_eq!(jza["status"], "authenticated_unreplayed");
    assert_eq!(jza["authenticated"], true);
    assert_eq!(jza["admitted"], false);
    assert_eq!(jza["verified"], false);
    assert_eq!(jza["verified_symbol_count"], 0);
    assert_eq!(jza["pinned_spec_ids"]["sym_alpha"], spec_alpha);

    // 11c-2. Keyless static WITHOUT any witness: authenticate exact pinned bytes and emit no
    //        invented spec map. A missing witness is not a spec-coverage claim.
    let mut bytes_only = spec_manifest_json.clone();
    bytes_only["witness"] = serde_json::json!("none");
    bytes_only["symbol_receipts_blake3"] = serde_json::Value::Null;
    for entry in bytes_only["symbols"].as_object_mut().expect("symbol pins").values_mut() {
        entry["spec_id"] = serde_json::Value::Null;
        entry["stmt_blake3"] = serde_json::Value::Null;
    }
    let bytes_path = dir.write("bytes-only.json", bytes_only.to_string().as_bytes());
    let stripped = run_cli(&[
        "verify-npkg", "--npkg", no_wit_path.to_str().expect("utf8"),
        "--pinned-spec-manifest", spec_manifest_path.to_str().expect("utf8"),
    ]);
    assert_eq!(parse_stdout_json(&stripped)["error_code"], "E_NPKG_PINNED_SPEC_MISSING");
    let cli_keyless_no_witness = run_cli(&[
        "verify-npkg",
        "--npkg", no_wit_path.to_str().expect("utf8"),
        "--pinned-spec-manifest", bytes_path.to_str().expect("utf8"),
    ]);
    assert!(
        cli_keyless_no_witness.status.success(),
        "keyless static without witness failed: {}",
        String::from_utf8_lossy(&cli_keyless_no_witness.stdout)
    );
    let jknw = parse_stdout_json(&cli_keyless_no_witness);
    assert_eq!(jknw["status"], "authenticated_unreplayed");
    assert_eq!(jknw["authenticated"], true);
    assert_eq!(jknw["admitted"], false);
    assert_eq!(jknw["verified"], false);
    assert_eq!(jknw["live_replayed"], false);
    assert_eq!(jknw["authenticated_symbol_count"], 2);
    assert_eq!(jknw["verified_symbol_count"], 0);
    assert!(jknw["pinned_spec_ids"].is_null(), "pins alone must not be reported as a verified spec map");
    assert!(jknw["symbol_receipts"].is_null());

    // 11c-3. A supplied witness that is semantically invalid MUST fail closed, not be ignored.
    let mut e_alpha_bad = make_entry(
        "sym_alpha", code_alpha, &spec_alpha, &stmt_alpha, &ssa_alpha,
        &ndjson_alpha, "sym_alpha.ndjson", "alpha_bytes_sound", "alphaBytes", false,
    );
    e_alpha_bad["independent_kernel_verified"] = serde_json::json!(false);
    let e_beta_ok = make_entry(
        "sym_beta", code_beta, &spec_beta, &stmt_beta, &ssa_beta,
        &ndjson_beta, "sym_beta.ndjson", "beta_bytes_sound", "betaChunks", true,
    );
    let mut bad_witness_bundle = build_signed_symbol_receipt_bundle(
        &signer, 9, &env, &so_bytes, vec![e_alpha_bad, e_beta_ok],
    );
    bad_witness_bundle["signature_kind"] = serde_json::json!("none");
    bad_witness_bundle["lms_signature_hex"] = serde_json::json!("");
    let bad_witness_json = serde_json::to_string(&bad_witness_bundle).expect("bad witness json");
    let (bad_witness_npkg, _) = build_test_npkg(
        (&env.spec_id, &env.contract_id, &env.abi_id),
        0x1000,
        &text_bytes,
        &so_bytes,
        &syms,
        Some(bad_witness_json.as_bytes()),
        Some(env_json.as_bytes()),
    );
    let bad_witness_path = dir.write("invalid_witness.npkg", &bad_witness_npkg);
    let cli_bad_witness = run_cli(&[
        "verify-npkg",
        "--npkg", bad_witness_path.to_str().expect("utf8"),
        "--pinned-spec-manifest", spec_manifest_path.to_str().expect("utf8"),
    ]);
    assert_eq!(cli_bad_witness.status.code(), Some(1));
    assert_eq!(
        parse_stdout_json(&cli_bad_witness)["error_code"],
        "E_WITNESS_SYMBOL_RECEIPT_UNVERIFIED"
    );

    let cli_spec_only_flag = run_cli(&[
        "verify-npkg",
        "--npkg", zero_approval_path.to_str().expect("utf8"),
        "--pinned-spec-id", &format!("sym_alpha={spec_alpha}"),
    ]);
    assert_eq!(cli_spec_only_flag.status.code(), Some(2));
    assert_eq!(parse_stdout_json(&cli_spec_only_flag)["error_code"], "E_USAGE");

    // 11d. Negative: neither --pubkey-* nor --pinned-spec-manifest -> fail closed E_USAGE
    let cli_no_auth = run_cli(&[
        "verify-npkg",
        "--npkg", npkg_path.to_str().expect("utf8"),
    ]);
    assert_eq!(cli_no_auth.status.code(), Some(2));
    assert_eq!(parse_stdout_json(&cli_no_auth)["error_code"], "E_USAGE");

    let flip_last_hex = |hex: &str| {
        let mut out = hex.to_string();
        let last = if out.ends_with('0') { '1' } else { '0' };
        out.pop();
        out.push(last);
        out
    };
    let run_manifest = |name: &str, manifest: serde_json::Value| {
        let path = dir.write(name, manifest.to_string().as_bytes());
        run_cli(&[
            "verify-npkg",
            "--npkg", npkg_path.to_str().expect("utf8"),
            "--pinned-spec-manifest", path.to_str().expect("utf8"),
        ])
    };

    // 11e. Negative: 1-bit tampered spec_id -> E_NPKG_PINNED_SPEC_MISMATCH
    let cli_tampered_spec = run_manifest(
        "spec_pins_tampered.json",
        serde_json::json!({
            "schema": "noble-pinned-spec-manifest/v2",
            "abi_id": env.abi_id,
            "symbols": {
                "sym_alpha": pin(&flip_last_hex(&spec_alpha), &art_alpha_hex, 0),
                "sym_beta": pin(&spec_beta, &art_beta_hex, 4),
            }
        }),
    );
    assert_eq!(cli_tampered_spec.status.code(), Some(1));
    assert_eq!(parse_stdout_json(&cli_tampered_spec)["error_code"], "E_NPKG_PINNED_SPEC_MISMATCH");

    // 11f. Negative: extra unpinned exported symbol in .npkg -> E_NPKG_PINNED_SPEC_MISSING
    let cli_missing_pin = run_manifest(
        "spec_pins_partial.json",
        serde_json::json!({
            "schema": "noble-pinned-spec-manifest/v2",
            "symbols": { "sym_alpha": pin(&spec_alpha, &art_alpha_hex, 0) }
        }),
    );
    assert_eq!(cli_missing_pin.status.code(), Some(1));
    assert_eq!(parse_stdout_json(&cli_missing_pin)["error_code"], "E_NPKG_PINNED_SPEC_MISSING");

    // 11g. Negative: consumer pinned extra symbol not in .npkg -> E_NPKG_PINNED_SPEC_MISSING
    let gamma_hex = encode_hex(blake3::hash(b"npkg:spec:sym_gamma").as_bytes());
    let cli_extra_pin = run_manifest(
        "spec_pins_extra.json",
        serde_json::json!({
            "schema": "noble-pinned-spec-manifest/v2",
            "symbols": {
                "sym_alpha": pin(&spec_alpha, &art_alpha_hex, 0),
                "sym_beta": pin(&spec_beta, &art_beta_hex, 4),
                "sym_gamma": pin(&gamma_hex, &gamma_hex, 10),
            }
        }),
    );
    assert_eq!(cli_extra_pin.status.code(), Some(1));
    assert_eq!(parse_stdout_json(&cli_extra_pin)["error_code"], "E_NPKG_PINNED_SPEC_MISSING");

    // 11h. Negative: tampered abi_id in pinned manifest -> E_NPKG_PINNED_SPEC_MISMATCH
    let cli_bad_abi = run_manifest(
        "spec_pins_bad_abi.json",
        serde_json::json!({
            "schema": "noble-pinned-spec-manifest/v2",
            "abi_id": flip_last_hex(&env.abi_id),
            "symbols": {
                "sym_alpha": pin(&spec_alpha, &art_alpha_hex, 0),
                "sym_beta": pin(&spec_beta, &art_beta_hex, 4),
            }
        }),
    );
    assert_eq!(cli_bad_abi.status.code(), Some(1));
    assert_eq!(parse_stdout_json(&cli_bad_abi)["error_code"], "E_NPKG_PINNED_SPEC_MISMATCH");

    // 11i. Negative: pinned code digest or offset differs from the shipped bytes -> E_NPKG_PINNED_ARTIFACT_MISMATCH
    for (label, alpha_pin) in [
        ("digest", pin(&spec_alpha, &flip_last_hex(&art_alpha_hex), 0)),
        ("offset", pin(&spec_alpha, &art_alpha_hex, 1)),
    ] {
        let cli_bad_art = run_manifest(
            &format!("spec_pins_bad_{label}.json"),
            serde_json::json!({
                "schema": "noble-pinned-spec-manifest/v2",
                "symbols": { "sym_alpha": alpha_pin, "sym_beta": pin(&spec_beta, &art_beta_hex, 4) }
            }),
        );
        assert_eq!(cli_bad_art.status.code(), Some(1), "case {label}");
        assert_eq!(parse_stdout_json(&cli_bad_art)["error_code"], "E_NPKG_PINNED_ARTIFACT_MISMATCH", "case {label}");
    }

    // 11j. Negative: spec-only v1 manifests are rejected outright -> E_NPKG_PINNED_SPEC_V1_REJECTED
    let cli_v1 = run_manifest(
        "spec_pins_v1.json",
        serde_json::json!({
            "schema": "noble-pinned-spec-manifest/v1",
            "symbols": { "sym_alpha": spec_alpha, "sym_beta": spec_beta }
        }),
    );
    assert_eq!(cli_v1.status.code(), Some(1));
    assert_eq!(parse_stdout_json(&cli_v1)["error_code"], "E_NPKG_PINNED_SPEC_V1_REJECTED");
}

/// P1 #2 end-to-end bound commitment round-trip + fail-closed tamper controls (deterministic, non-ignored):
/// Real consumer-owned Option B certification (`ReleaseChecker` -> `ReleaseReceipt::from_evidence_with_bound`)
/// -> `verify_receipt_json`, `certify_option_b_export_witness`, `verify_package_so_with_certified_bound`,
/// `verify_package_so_with_live_replay`, `verify_npkg_bytes(..., RequireLiveReplay)`, and `certify_npkg_store_world`.
#[test]
fn p1_2_bound_committed_option_b_receipt_so_npkg_round_trip_and_tamper_kills() {
    use noble_pcc::pcc_elf::LeanTrustOptions;
    use noble_pcc::release::option_b_sandbox::{
        OPTB_BINDING_DEF_ABI_ID, OPTB_BINDING_DEF_ARTIFACT, OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_CONTRACT_ID, OPTB_BINDING_DEF_SPEC_ID,
    };
    use noble_pcc::release::{
        certify_option_b_export, BaseOleanCachePolicy, BaseOleanClosure, OptionBExportCertifyRequest,
        OptionBStatementAuthority, PinnedToolchain, VerificationDepth, VerifiedBaseOleanStage,
        ENV_NOBLE_PCC_BASE_OLEANS_DIR,
    };
    use noble_ssa_ast::{parse_store_world_ssa_with_resolver, BuiltinCalleeResolver};
    use noble_witness_check::option_b::{
        certify_npkg_store_world, LiveReplayConfig, StoreWorldSymbolRequest,
    };
    use noble_witness_check::{
        certify_option_b_export_witness, derive_bound_theorem_digest, derive_certified_bound_blake3,
        verify_package_so_with_certified_bound, BoundTheoremDigestInputs, CertifiedAccountingRule,
        CertifiedBoundSpec, CertifiedExecutionBound, CertifiedExecutionModel,
        CertifiedResourceUnit,
    };
    use std::collections::BTreeMap;

    const SSA_SRC: &str = "fn cmp_eq_probe(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {\n  %eq = i64.eq %a, %b\n  ret %eq\n}\n";
    const FRAME_BYTES: u32 = 48;
    const STACK_BYTES: u32 = 56;
    const SYM_NAME: &str = "cmp_eq_probe";
    const THM_NAME: &str = "probe_sw_pcc_sound";
    const ENTRY_NAME: &str = "probe_nonvacuous";
    const BYTES_DEF: &str = "probeChunks";

    let mut code = Vec::new();
    let push_store = |out: &mut Vec<u8>, modrm: u8, slot: u32| {
        out.extend_from_slice(&[0x48, 0x89, modrm, 0x24]);
        out.extend_from_slice(&(8 * slot).to_le_bytes());
    };
    let push_load = |out: &mut Vec<u8>, modrm: u8, slot: u32| {
        out.extend_from_slice(&[0x48, 0x8b, modrm, 0x24]);
        out.extend_from_slice(&(8 * slot).to_le_bytes());
    };
    code.extend_from_slice(&[0x53, 0x48, 0x81, 0xec]);
    code.extend_from_slice(&FRAME_BYTES.to_le_bytes());
    push_store(&mut code, 0xbc, 0);
    push_store(&mut code, 0xb4, 1);
    push_store(&mut code, 0x94, 2);
    push_store(&mut code, 0x8c, 3);
    push_load(&mut code, 0x84, 0);
    push_load(&mut code, 0x8c, 1);
    code.extend_from_slice(&[0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]);
    push_store(&mut code, 0x84, 4);
    push_load(&mut code, 0x84, 4);
    code.extend_from_slice(&[0x48, 0x81, 0xc4]);
    code.extend_from_slice(&FRAME_BYTES.to_le_bytes());
    code.extend_from_slice(&[0x5b, 0xc3]);

    let parsed = parse_store_world_ssa_with_resolver(
        SSA_SRC,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .expect("parse cmp_eq_probe");
    let art_b3 = *blake3::hash(&code).as_bytes();
    let art_hex = encode_hex(&art_b3);

    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let proofs = root.join("verification/gpu-lower/proofs");
    let chain = PinnedToolchain::verify(Path::new(DEFAULT_LEAN_BIN), &LeanTrustOptions::default())
        .expect("pinned toolchain");
    let sw_closure = OptionBPinnedBaseClosure::compiled_in_store_world().closure_blake3();
    let closure_tag = &encode_hex(&sw_closure)[..16];
    let prebuilt_sw = std::env::var_os(ENV_NOBLE_PCC_BASE_OLEANS_DIR)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from);
    let sw_cache_dir = std::env::temp_dir().join(format!("noble-witness-sw-base-cache-{closure_tag}"));
    let _staged_guard: Option<VerifiedBaseOleanStage>;
    let base_dir: PathBuf = if sw_cache_dir.join("X86_64StoreWorldSem.olean").is_file() {
        _staged_guard = None;
        sw_cache_dir
    } else {
        let stage = VerifiedBaseOleanStage::load_or_build(
            &chain,
            &proofs,
            BaseOleanClosure::StoreWorldRfc8439,
            BaseOleanCachePolicy::PrebuiltOrCacheRoot {
                prebuilt_root: prebuilt_sw,
                cache_root: std::env::temp_dir().join("noble-witness-rfc8439-base-cache"),
            },
        )
        .expect("stage StoreWorldRfc8439 base oleans");
        let p = stage.path().to_path_buf();
        _staged_guard = Some(stage);
        p
    };

    let signer = TestLmsSigner::from_seed([0x91u8; 16], *blake3::hash(b"p1-2-bound-wire-key").as_bytes());
    let pk = signer.public_key();
    let (so, text) = build_multisymbol_so(&[(SYM_NAME, &code, 0x12, None)], &[]);
    let env = sign_boundary_lms_envelope_v2(&signer, 0, &so, &text, u64::from(STACK_BYTES));
    let env_json = serde_json::to_string_pretty(&env).expect("env json");
    let approval_bytes = env_json.as_bytes();

    let lean_src = format!(
        "import X86_64StoreWorldSem\n\
         open NobleMemSem X86_64MemSem X86_64CallLinkSem X86_64StoreWorldSem\n\n\
         def {OPTB_BINDING_DEF_SPEC_ID} : String := \"{spec}\"\n\
         def {OPTB_BINDING_DEF_CONTRACT_ID} : String := \"{contract}\"\n\
         def {OPTB_BINDING_DEF_ABI_ID} : String := \"{abi}\"\n\
         def {OPTB_BINDING_DEF_CANDIDATE_SSA} : String := \"{ssa}\"\n\
         def {OPTB_BINDING_DEF_ARTIFACT} : String := \"{art}\"\n\n\
         def probeProg : StoreWorldProg := {{\n\
         \x20\x20numSlots := 5, frameBytes := 48,\n\
         \x20\x20body := .binOp .eq 4 0 1, retSlot := 4, requiresWorld := true\n\
         }}\n\
         def probeEntryPre : StoreWorldEntryPre := {{\n\
         \x20\x20readableConst := [], writableConst := [], readableSlices := [],\n\
         \x20\x20writableTables := [], argBounds := [], hasWorldToken := true\n\
         }}\n\
         def {BYTES_DEF} : List (List UInt8) := [{bytes}]\n\n\
         theorem {ENTRY_NAME} :\n\
         \x20\x20∃ (init : MemAbiInitState) (writable : List MemRange),\n\
         \x20\x20\x20\x20init.rsp0.toNat % 16 = 8 ∧\n\
         \x20\x20\x20\x20StackMemDisjoint init.rsp0 {STACK_BYTES} init.readable writable ∧\n\
         \x20\x20\x20\x20SWEntryPreSat probeEntryPre init writable :=\n\
         \x20\x20checkSWEntryPreSat_sound_full probeEntryPre {STACK_BYTES} (by decide) rfl\n\n\
         theorem {THM_NAME} :\n\
         \x20\x20validateStoreWorldLinked probeProg [] {BYTES_DEF} {BYTES_DEF} = true ∧\n\
         \x20\x20(∀ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)\n\
         \x20\x20\x20\x20(stackMem0 : Mem)\n\
         \x20\x20\x20\x20(halign : init.rsp0.toNat % 16 = 8)\n\
         \x20\x20\x20\x20(hstack : {STACK_BYTES} ≤ stackLimit)\n\
         \x20\x20\x20\x20(hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n\
         \x20\x20\x20\x20(hpre : SWEntryPreSat probeEntryPre init writable),\n\
         \x20\x20\x20\x20let spec := evalStoreWorldProg probeProg [] init.rdi init.rsi init.rdx init.rcx init.mem0\n\
         \x20\x20\x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
         \x20\x20\x20\x20\x20\x20∃ (steps : Nat) (post : CallLinkState),\n\
         \x20\x20\x20\x20\x20\x20\x20\x20ExecStoreWorldLinked {BYTES_DEF}.flatten [] havoc steps\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable stackLimit stackMem0) post ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20steps ≤ swStepBound probeProg [] init ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.rax = spec.1 ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ {STACK_BYTES}) := by\n\
         \x20\x20refine ⟨rfl, fun init writable stackLimit stackMem0 halign hstack hdisj _hpre => ?_⟩\n\
         \x20\x20have hsafe : SWProgSafe probeProg [] init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable := ⟨rfl, trivial⟩\n\
         \x20\x20exact validateStoreWorldLinked_sound probeProg [] {BYTES_DEF} {BYTES_DEF} rfl\n\
         \x20\x20\x20\x20(fun _ h => by cases h) init writable stackLimit stackMem0 halign hstack hdisj hsafe\n",
        spec = env.spec_id,
        contract = env.contract_id,
        abi = env.abi_id,
        ssa = parsed.ssa_blake3(),
        art = art_hex,
        bytes = format_lean_byte_list(&code),
    );

    let dir = TempDir::new("p1-2-bound-wire");
    let roots = [
        THM_NAME,
        ENTRY_NAME,
        BYTES_DEF,
        "probeProg",
        "probeEntryPre",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];
    let ndjson = export_real_lean_store_world_optb_ndjson(
        &base_dir,
        &dir.path,
        "BoundWireProbe",
        &lean_src,
        &roots,
    );
    let ast_b3 = compute_optb_theorem_ast_blake3_from_ndjson(&ndjson, THM_NAME).expect("ast b3");
    let profile = sign_profile(
        &signer,
        1,
        SpecProfileIdentityInput {
            spec_id: hex_to_arr32(&env.spec_id),
            contract_id: hex_to_arr32(&env.contract_id),
            abi_id: hex_to_arr32(&env.abi_id),
            semantics_closure_blake3: sw_closure,
            target_theorem_ast_blake3: ast_b3,
            allowed_sw_imports: Vec::new(),
            max_stack_bytes: u64::from(STACK_BYTES),
            max_unverified_rx_bytes: 0,
            hardening_policy: HardeningPolicy::strict_all(),
        },
    );
    let manifest_json = serde_json::to_string(&profile).expect("profile json");
    let live_cfg = LiveReplayConfig::pinned_default(180_000);
    let request = OptionBStandaloneRequest {
        raw_ndjson: &ndjson,
        manifest_json: &manifest_json,
        pubkey: &pk,
        resolved_sw_imports: &[],
        target_theorem: THM_NAME,
        artifact_def_name: BYTES_DEF,
        artifact_len: code.len(),
        artifact_chunked: true,
        expected_candidate_ssa_blake3: parsed.ssa_blake3(),
        expected_artifact_blake3: &art_hex,
        expected_prop_merkle_blake3: Some(&profile.target_theorem_ast_blake3),
        obligation_sexp: None,
        ssa_source: Some(SSA_SRC),
        prog_def_name: Some("probeProg"),
        entry_pre_def_name: Some("probeEntryPre"),
        spec_def_name: None,
        spec_ast_blake3: None,
        require_spec_verified: false,
        live_replay: Some(&live_cfg),
    };

    // 1. Live consumer-owned certification commits `certified_bound_blake3` inside `ReleaseReceipt`
    //    AND populates `proven_execution_bound` on `VerifiedOptionBExportWitness`.
    let (optb_witness, issued) =
        certify_option_b_export_witness(&request, ENTRY_NAME).expect("live consumer certification");
    assert_eq!(issued.verification_depth(), VerificationDepth::CompilationVerified);
    assert_eq!(issued.statement_authority(), Some(OptionBStatementAuthority::ConsumerGenerated));
    let claim_b3 = hex_to_arr32(issued.claim_id());
    let rcpt_b3 = hex_to_arr32(issued.receipt_blake3());
    let expr_56 = CertifiedExecutionBound::const_expr_json(u64::from(STACK_BYTES)).expect("const 56");
    let expected_commit = derive_certified_bound_blake3(
        &claim_b3,
        &art_b3,
        CertifiedResourceUnit::StackBytes,
        CertifiedAccountingRule::StaticPeakStackBytes,
        CertifiedExecutionModel::X86_64StoreWorld,
        &expr_56,
        THM_NAME,
    );
    let expected_commit_hex = encode_hex(&expected_commit);
    assert_eq!(issued.certified_bound_blake3(), Some(expected_commit_hex.as_str()));
    let optb_bound = optb_witness
        .proven_execution_bound()
        .expect("VerifiedOptionBExportWitness must carry proven_execution_bound");
    assert_eq!(optb_bound.certified_bound_blake3(), expected_commit_hex);
    assert_eq!(optb_bound.expr_json(), expr_56);
    assert_eq!(optb_bound.execution_model(), "x86_64_store_world");

    // 2. Offline `verify_receipt_json` surfaces `certified_bound_blake3` and kills tamper/stripping.
    let issued_json = serde_json::to_string_pretty(&issued).expect("receipt json");
    let rcpt_witness = verify_receipt_json(
        &issued_json,
        &ReceiptCheckOptions {
            expected_claim_id_hex: Some(issued.claim_id()),
            expected_artifact_blake3_hex: Some(&art_hex),
            manifest_json: Some(&manifest_json),
            lms_pubkey_hex: Some(&pk.to_hex()),
            resolved_sw_imports: &[],
        },
    )
    .expect("revalidated bound-committed receipt");
    assert_eq!(rcpt_witness.certified_bound_blake3(), Some(expected_commit_hex.as_str()));

    let flip_last_hex = |s: &str| {
        let mut b = s.as_bytes().to_vec();
        if let Some(last) = b.last_mut() {
            *last = if *last == b'0' { b'1' } else { b'0' };
        }
        String::from_utf8(b).expect("hex")
    };
    let mut tampered_rcpt_val: serde_json::Value = serde_json::from_str(&issued_json).expect("val");
    tampered_rcpt_val["certified_bound_blake3"] = serde_json::json!(flip_last_hex(&expected_commit_hex));
    assert_eq!(
        verify_receipt_json(
            &tampered_rcpt_val.to_string(),
            &ReceiptCheckOptions {
                expected_claim_id_hex: Some(issued.claim_id()),
                expected_artifact_blake3_hex: Some(&art_hex),
                manifest_json: None,
                lms_pubkey_hex: None,
                resolved_sw_imports: &[],
            },
        )
        .expect_err("1-bit tampered certified_bound_blake3 must fail")
        .code,
        "E_RELEASE_RECEIPT_TAMPERED"
    );

    let mut stripped_rcpt_val: serde_json::Value = serde_json::from_str(&issued_json).expect("val");
    stripped_rcpt_val.as_object_mut().expect("obj").remove("certified_bound_blake3");
    assert_eq!(
        verify_receipt_json(
            &stripped_rcpt_val.to_string(),
            &ReceiptCheckOptions {
                expected_claim_id_hex: Some(issued.claim_id()),
                expected_artifact_blake3_hex: Some(&art_hex),
                manifest_json: None,
                lms_pubkey_hex: None,
                resolved_sw_imports: &[],
            },
        )
        .expect_err("stripping certified_bound_blake3 must fail")
        .code,
        "E_RELEASE_RECEIPT_TAMPERED"
    );

    // 3. `verify_package_so_with_certified_bound` populates `proven_execution_bound` and NEVER swallows Err(_)!
    let good_spec = CertifiedBoundSpec {
        unit: CertifiedResourceUnit::StackBytes,
        accounting_rule: CertifiedAccountingRule::StaticPeakStackBytes,
        execution_model: CertifiedExecutionModel::X86_64StoreWorld,
        expr_json: expr_56.clone(),
        theorem_ref: THM_NAME.to_string(),
        theorem_digest: derive_bound_theorem_digest(&BoundTheoremDigestInputs {
            receipt_blake3: &rcpt_b3,
            claim_id: &claim_b3,
            artifact_blake3: &art_b3,
            unit: CertifiedResourceUnit::StackBytes,
            accounting_rule: CertifiedAccountingRule::StaticPeakStackBytes,
            execution_model: CertifiedExecutionModel::X86_64StoreWorld,
            expr_json: &expr_56,
            theorem_ref: THM_NAME,
        }),
        expected_receipt_blake3: rcpt_b3,
        expected_claim_id: claim_b3,
        expected_artifact_blake3: art_b3,
    };
    let so_certified = verify_package_so_with_certified_bound(
        &so,
        &env_json,
        &pk,
        None,
        None,
        None,
        (&issued, good_spec.clone()),
    )
    .expect("bound-committed .so witness");
    assert_eq!(so_certified.execution_model(), Some("x86_64_store_world"));
    assert_eq!(
        so_certified
            .proven_execution_bound()
            .expect("so proven_execution_bound")
            .certified_bound_blake3(),
        expected_commit_hex
    );

    // Tampered bound expr_json (56 -> 48) MUST fail closed with E_BOUND_COMMITMENT_MISMATCH (never swallowed!).
    let expr_48 = CertifiedExecutionBound::const_expr_json(48).expect("const 48");
    let bad_spec = CertifiedBoundSpec {
        expr_json: expr_48.clone(),
        theorem_digest: derive_bound_theorem_digest(&BoundTheoremDigestInputs {
            receipt_blake3: &rcpt_b3,
            claim_id: &claim_b3,
            artifact_blake3: &art_b3,
            unit: CertifiedResourceUnit::StackBytes,
            accounting_rule: CertifiedAccountingRule::StaticPeakStackBytes,
            execution_model: CertifiedExecutionModel::X86_64StoreWorld,
            expr_json: &expr_48,
            theorem_ref: THM_NAME,
        }),
        ..good_spec.clone()
    };
    assert_eq!(
        verify_package_so_with_certified_bound(&so, &env_json, &pk, None, None, None, (&issued, bad_spec))
            .expect_err("tampered bound spec must fail closed")
            .code,
        "E_BOUND_COMMITMENT_MISMATCH"
    );

    // Legacy caller-supplied (boundless) receipt MUST fail closed with E_BOUND_NOT_CONSUMER_GENERATED.
    let legacy_built = noble_pcc::release::build_consumer_store_world_obligation(
        &noble_pcc::release::ConsumerStoreWorldSpec {
            parsed_ssa: &parsed,
            spec_id: hex_to_arr32(&env.spec_id),
            contract_id: hex_to_arr32(&env.contract_id),
            abi_id: hex_to_arr32(&env.abi_id),
            artifact_blake3: art_b3,
            artifact_len: code.len(),
            artifact_layout: noble_pcc::release::ArtifactByteListLayout::ChunkedListOfLists,
            theorem_name: THM_NAME,
            artifact_def_name: BYTES_DEF,
            prog_def_name: "probeProg",
            entry_pre_def_name: "probeEntryPre",
            max_stack_bytes: u64::from(STACK_BYTES),
            prog_binding_mode: noble_pcc::release::OptionBProgBindingMode::DirectExactDef,
            nonvacuous_theorem_name: ENTRY_NAME,
            behavioral_spec: None,
        },
    )
    .expect("built obligation");
    let legacy_rcpt = certify_option_b_export(
        chain,
        180_000,
        OptionBExportCertifyRequest {
            raw_ndjson: &ndjson,
            binding: legacy_built.binding(),
            expected_theorem_ast: legacy_built.expected_theorem_ast(),
            pinned_base: &OptionBPinnedBaseClosure::compiled_in_store_world(),
            untrusted_manifest: &profile,
            pinned_lms_pubkey: &pk,
            admitted_sw_imports: &[],
        },
    )
    .expect("legacy boundless receipt");
    assert_eq!(legacy_rcpt.certified_bound_blake3(), None);
    assert_eq!(
        verify_package_so_with_certified_bound(&so, &env_json, &pk, None, None, None, (&legacy_rcpt, good_spec))
            .expect_err("legacy boundless receipt must fail closed")
            .code,
        "E_BOUND_NOT_CONSUMER_GENERATED"
    );

    // 4. Static `.npkg` + `certify_npkg_store_world` with the live bound-committed StoreWorld receipt:
    //    verifies `certified_bound_blake3` in the static witness and populates `proven_execution_bounds` on recertification.
    let entry_json = serde_json::json!({
        "symbol_name": SYM_NAME,
        "spec_id": env.spec_id,
        "abi_id": env.abi_id,
        "artifact_blake3": art_hex,
        "stmt_blake3": profile.target_theorem_ast_blake3,
        "claim_id": issued.claim_id(),
        "independent_kernel_verified": true,
        "release_receipt_blake3": issued.receipt_blake3(),
        "release_receipt": issued,
    });
    let bundle = sign_symbol_entries(
        &signer,
        2,
        (&env.spec_id, &env.contract_id, &env.abi_id),
        &so,
        vec![entry_json],
    );
    let bundle_json = serde_json::to_string_pretty(&bundle).expect("bundle json");
    let mk_sym_spec = |stack_bound: u32| TestNpkgSymSpec {
        name: SYM_NAME,
        offset: 0,
        size: u32::try_from(code.len()).expect("len"),
        stack_bound,
        isa: "x86_64",
    };
    let (npkg_bytes, _) = build_test_npkg(
        (&env.spec_id, &env.contract_id, &env.abi_id),
        0x1000,
        &text,
        &so,
        &[mk_sym_spec(STACK_BYTES)],
        Some(bundle_json.as_bytes()),
        Some(approval_bytes),
    );
    let npkg_static = verify_npkg_bytes(&NpkgVerifyRequest {
        npkg_bytes: &npkg_bytes,
        pubkey: &pk,
        manifest_override_json: None,
        symbol_receipts_override_json: None,
        replay_policy: NpkgReplayPolicy::StaticUnreplayed,
    })
    .expect("static .npkg");
    assert!(npkg_static.proven_execution_bound().is_none(), "static unreplayed .npkg stays None");
    assert_eq!(
        npkg_static
            .symbol_receipts()
            .expect("symbol_receipts")
            .symbols()[0]
            .certified_bound_blake3(),
        Some(expected_commit_hex.as_str())
    );
    let inputs = BTreeMap::from([(
        SYM_NAME.to_string(),
        StoreWorldSymbolRequest { request, nonvacuous_theorem: ENTRY_NAME },
    )]);
    let certified_npkg = certify_npkg_store_world(&npkg_static, &inputs).expect("certify_npkg_store_world");
    assert_eq!(
        certified_npkg.proven_execution_bounds()[SYM_NAME].certified_bound_blake3(),
        expected_commit_hex
    );

    // 5. Live-replayed `.so` AND `.npkg` (`verify_npkg_bytes(..., RequireLiveReplay)` -> `npkg.rs:1821`)
    //    with a bound-committed consumer receipt populate `proven_execution_bound` AND fail closed on tamper!
    let tiny_code: &[u8] = &[0x48, 0x31, 0xC0, 0xC3];
    let tiny_art_b3 = *blake3::hash(tiny_code).as_bytes();
    let tiny_art_hex = encode_hex(&tiny_art_b3);
    let (tiny_so, tiny_text) = build_multisymbol_so(&[("bound_sym", tiny_code, 0x12, None)], &[]);
    let tiny_env = sign_boundary_lms_envelope_v2(&signer, 3, &tiny_so, &tiny_text, u64::from(STACK_BYTES));
    let tiny_env_json = serde_json::to_string_pretty(&tiny_env).expect("tiny env json");
    let tiny_ssa_hex = encode_hex(blake3::hash(b"p1-2:ssa:bound_sym").as_bytes());
    let tiny_lean = format!(
        "def noble_optb_spec_id : String := \"{spec}\"\n\
         def noble_optb_contract_id : String := \"{contract}\"\n\
         def noble_optb_abi_id : String := \"{abi}\"\n\
         def noble_optb_candidate_ssa_blake3 : String := \"{ssa}\"\n\
         def noble_optb_artifact_blake3 : String := \"{art}\"\n\
         def boundSymBytes : List UInt8 := {bytes}\n\
         theorem bound_sym_sound : boundSymBytes = boundSymBytes := rfl\n",
        spec = tiny_env.spec_id,
        contract = tiny_env.contract_id,
        abi = tiny_env.abi_id,
        ssa = tiny_ssa_hex,
        art = tiny_art_hex,
        bytes = format_lean_byte_list(tiny_code),
    );
    let tiny_work = dir.path.join("tiny_work");
    let exports_dir = dir.path.join("exports");
    fs::create_dir_all(&tiny_work).expect("mkdir tiny_work");
    fs::create_dir_all(&exports_dir).expect("mkdir exports");
    let tiny_ndjson = export_real_lean_optb_ndjson(
        &tiny_work,
        "BoundSymOptB",
        &tiny_lean,
        &[
            "bound_sym_sound",
            "boundSymBytes",
            OPTB_BINDING_DEF_SPEC_ID,
            OPTB_BINDING_DEF_CONTRACT_ID,
            OPTB_BINDING_DEF_ABI_ID,
            OPTB_BINDING_DEF_CANDIDATE_SSA,
            OPTB_BINDING_DEF_ARTIFACT,
        ],
    );
    fs::write(exports_dir.join("bound_sym.ndjson"), &tiny_ndjson).expect("write tiny ndjson");
    let tiny_stmt_hex = encode_hex(
        &compute_optb_theorem_ast_blake3_from_ndjson(&tiny_ndjson, "bound_sym_sound").expect("tiny stmt"),
    );
    let tiny_exp_hex = encode_hex(blake3::hash(&tiny_ndjson).as_bytes());
    let tiny_claim_b3 = *blake3::hash(b"p1-2:claim:bound_sym").as_bytes();
    let tiny_claim_hex = encode_hex(&tiny_claim_b3);
    let tiny_closure_hex = encode_hex(&sw_closure);
    let tiny_commit_hex = encode_hex(&derive_certified_bound_blake3(
        &tiny_claim_b3,
        &tiny_art_b3,
        CertifiedResourceUnit::StackBytes,
        CertifiedAccountingRule::StaticPeakStackBytes,
        CertifiedExecutionModel::X86_64StoreWorld,
        &expr_56,
        "bound_sym_sound",
    ));
    let tiny_policy = ReleasePolicy::pinned_435_legacy_compat();
    let tiny_axioms = vec!["propext".to_string()];
    let tiny_rcpt_digest = noble_pcc::release::receipt::compute_receipt_blake3_with_bound(
        noble_pcc::release::receipt::ReceiptDigestInput {
            schema: RELEASE_RECEIPT_SCHEMA,
            subject_kind: "option_b_verified_export",
            trust_model: RELEASE_TRUST_MODEL,
            artifact_blake3: &tiny_art_hex,
            claim_id: &tiny_claim_hex,
            source_closure_blake3: &tiny_closure_hex,
            base_closure_blake3: &tiny_closure_hex,
            export_blake3: &tiny_exp_hex,
            lean_binary_sha256: &tiny_policy.expected_lean_binary_sha256,
            libleanshared_sha256: &tiny_policy.expected_libleanshared_sha256,
            leanexport_sha256: &tiny_policy.expected_leanexport_sha256,
            nanoda_sha256: &tiny_policy.expected_nanoda_sha256,
            nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
            con_ron_sha256: &tiny_policy.expected_con_ron_sha256,
            con_ron_declarations_checked: 8,
            leanchecker_paranoid_sha256: &tiny_policy.expected_leanchecker_paranoid_sha256,
            axioms: &tiny_axioms,
        },
        Some(VerificationDepth::CompilationVerified),
        Some(OptionBStatementAuthority::ConsumerGenerated),
        Some(&tiny_commit_hex),
    );
    let tiny_rcpt_json = serde_json::json!({
        "schema": RELEASE_RECEIPT_SCHEMA,
        "subject_kind": "option_b_verified_export",
        "trust_model": RELEASE_TRUST_MODEL,
        "verification_depth": "compilation_verified",
        "statement_authority": "consumer_generated",
        "certified_bound_blake3": tiny_commit_hex,
        "artifact_blake3": tiny_art_hex,
        "claim_id": tiny_claim_hex,
        "source_closure_blake3": tiny_closure_hex,
        "base_closure_blake3": tiny_closure_hex,
        "export_blake3": tiny_exp_hex,
        "lean_binary_sha256": tiny_policy.expected_lean_binary_sha256,
        "libleanshared_sha256": tiny_policy.expected_libleanshared_sha256,
        "leanexport_sha256": tiny_policy.expected_leanexport_sha256,
        "nanoda_sha256": tiny_policy.expected_nanoda_sha256,
        "nanoda_stack_size_bytes": RELEASE_NANODA_STACK_BYTES,
        "con_ron_sha256": tiny_policy.expected_con_ron_sha256,
        "con_ron_declarations_checked": 8,
        "leanchecker_paranoid_sha256": tiny_policy.expected_leanchecker_paranoid_sha256,
        "axioms": tiny_axioms,
        "receipt_blake3": tiny_rcpt_digest,
    });
    let tiny_entry = serde_json::json!({
        "symbol_name": "bound_sym",
        "spec_id": tiny_env.spec_id,
        "abi_id": tiny_env.abi_id,
        "artifact_blake3": tiny_art_hex,
        "stmt_blake3": tiny_stmt_hex,
        "claim_id": tiny_claim_hex,
        "independent_kernel_verified": true,
        "release_receipt_blake3": tiny_rcpt_digest,
        "release_receipt": tiny_rcpt_json,
        "option_b_export": {
            "ndjson_path": "bound_sym.ndjson",
            "target_theorem": "bound_sym_sound",
            "artifact_def": "boundSymBytes",
            "artifact_chunked": false,
            "candidate_ssa_blake3": tiny_ssa_hex,
        }
    });
    let tiny_bundle = sign_symbol_entries(
        &signer,
        4,
        (&tiny_env.spec_id, &tiny_env.contract_id, &tiny_env.abi_id),
        &tiny_so,
        vec![tiny_entry.clone()],
    );
    let tiny_bundle_json = serde_json::to_string_pretty(&tiny_bundle).expect("tiny bundle json");
    let so_replay_cfg = PackageSoLiveReplayConfig::pinned_default(Some(exports_dir), 180_000);
    let mk_tiny_sym = |stack_bound: u32| TestNpkgSymSpec {
        name: "bound_sym",
        offset: 0,
        size: u32::try_from(tiny_code.len()).expect("len"),
        stack_bound,
        isa: "x86_64",
    };
    let (tiny_npkg, _) = build_test_npkg(
        (&tiny_env.spec_id, &tiny_env.contract_id, &tiny_env.abi_id),
        0x1000,
        &tiny_text,
        &tiny_so,
        &[mk_tiny_sym(STACK_BYTES)],
        Some(tiny_bundle_json.as_bytes()),
        Some(tiny_env_json.as_bytes()),
    );
    let npkg_live = verify_npkg_bytes(&NpkgVerifyRequest {
        npkg_bytes: &tiny_npkg,
        pubkey: &pk,
        manifest_override_json: None,
        symbol_receipts_override_json: None,
        replay_policy: NpkgReplayPolicy::RequireLiveReplay(&so_replay_cfg),
    })
    .expect("live-replayed bound-committed .npkg");
    assert_eq!(npkg_live.execution_model(), Some("x86_64_store_world"));
    let npkg_bound = npkg_live
        .proven_execution_bound()
        .expect("live .npkg must populate proven_execution_bound");
    assert_eq!(npkg_bound.certified_bound_blake3(), tiny_commit_hex);
    assert_eq!(npkg_bound.expr_json(), expr_56);

    // 6. Negative: `.npkg` with mismatched symtab `stack_bound` (56 -> 64) vs receipt's bound commitment
    //    MUST fail closed with `E_BOUND_COMMITMENT_MISMATCH`!
    let (tampered_npkg, _) = build_test_npkg(
        (&tiny_env.spec_id, &tiny_env.contract_id, &tiny_env.abi_id),
        0x1000,
        &tiny_text,
        &tiny_so,
        &[mk_tiny_sym(STACK_BYTES + 8)],
        Some(tiny_bundle_json.as_bytes()),
        Some(tiny_env_json.as_bytes()),
    );
    assert_eq!(
        verify_npkg_bytes(&NpkgVerifyRequest {
            npkg_bytes: &tampered_npkg,
            pubkey: &pk,
            manifest_override_json: None,
            symbol_receipts_override_json: None,
            replay_policy: NpkgReplayPolicy::RequireLiveReplay(&so_replay_cfg),
        })
        .expect_err("tampered .npkg stack_bound vs receipt bound commitment must fail closed")
        .code,
        "E_BOUND_COMMITMENT_MISMATCH"
    );

    // 7. Negative: stripping `certified_bound_blake3` inside `.npkg` witness bundle fails closed with `E_RELEASE_RECEIPT_TAMPERED`!
    let mut stripped_entry = tiny_entry;
    stripped_entry["release_receipt"].as_object_mut().expect("obj").remove("certified_bound_blake3");
    let stripped_bundle = sign_symbol_entries(
        &signer,
        5,
        (&tiny_env.spec_id, &tiny_env.contract_id, &tiny_env.abi_id),
        &tiny_so,
        vec![stripped_entry],
    );
    let stripped_bundle_json = serde_json::to_string_pretty(&stripped_bundle).expect("bundle");
    let (stripped_npkg, _) = build_test_npkg(
        (&tiny_env.spec_id, &tiny_env.contract_id, &tiny_env.abi_id),
        0x1000,
        &tiny_text,
        &tiny_so,
        &[mk_tiny_sym(STACK_BYTES)],
        Some(stripped_bundle_json.as_bytes()),
        Some(tiny_env_json.as_bytes()),
    );
    assert_eq!(
        verify_npkg_bytes(&NpkgVerifyRequest {
            npkg_bytes: &stripped_npkg,
            pubkey: &pk,
            manifest_override_json: None,
            symbol_receipts_override_json: None,
            replay_policy: NpkgReplayPolicy::RequireLiveReplay(&so_replay_cfg),
        })
        .expect_err("stripping certified_bound_blake3 in .npkg witness must fail closed")
        .code,
        "E_RELEASE_RECEIPT_TAMPERED"
    );
}

#[test]
fn w2_t3_certify_npkg_release_bundle_enforces_per_slice_spec_verified_and_universal_tier() {
    use noble_witness_check::option_b::{
        certify_npkg_store_world_release_bundle, ClaimEvidenceTier, ReleaseBundleSymbolRequest,
        StoreWorldSymbolRequest, SymbolSliceKey, E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
        E_RELEASE_MISSING_SPEC_VERIFIED, E_RELEASE_NON_UNIVERSAL_EVIDENCE,
    };
    use std::collections::BTreeMap;

    let signer = TestLmsSigner::from_seed([0x99u8; 16], *blake3::hash(b"w2-t3-bundle-gate").as_bytes());
    let pk = signer.public_key();
    let code: &[u8] = &[0x48, 0x31, 0xC0, 0xC3];
    let art_hex = encode_hex(blake3::hash(code).as_bytes());
    let ssa_hex = encode_hex(blake3::hash(b"w2-t3:ssa:sym_a").as_bytes());
    let (so, text) = build_multisymbol_so(&[("sym_a", code, 0x12, None)], &[]);
    let env = sign_boundary_lms_envelope_v2(&signer, 0, &so, &text, 64);
    let env_json = serde_json::to_string_pretty(&env).expect("env json");
    let entry = make_symbol_receipt_entry("sym_a", code, &env.abi_id, None);
    let bundle = sign_symbol_entries(
        &signer,
        1,
        (&env.spec_id, &env.contract_id, &env.abi_id),
        &so,
        vec![entry],
    );
    let bundle_json = serde_json::to_string_pretty(&bundle).expect("bundle json");
    let sym = TestNpkgSymSpec {
        name: "sym_a",
        offset: 0,
        size: 4,
        stack_bound: 64,
        isa: "x86_64",
    };
    let (npkg_bytes, _) = build_test_npkg(
        (&env.spec_id, &env.contract_id, &env.abi_id),
        0x1000,
        &text,
        &so,
        &[sym],
        Some(bundle_json.as_bytes()),
        Some(env_json.as_bytes()),
    );
    let pkg = verify_npkg_bytes(&NpkgVerifyRequest {
        npkg_bytes: &npkg_bytes,
        pubkey: &pk,
        manifest_override_json: None,
        symbol_receipts_override_json: None,
        replay_policy: NpkgReplayPolicy::StaticUnreplayed,
    })
    .expect("authenticate witnessed npkg");

    let mk_req = |require_spec: bool, spec_hex: Option<&'static str>| OptionBStandaloneRequest {
        raw_ndjson: b"{}",
        manifest_json: "{}",
        pubkey: &pk,
        resolved_sw_imports: &[],
        target_theorem: "sym_a_thm",
        artifact_def_name: "symABytes",
        artifact_len: 4,
        artifact_chunked: false,
        expected_candidate_ssa_blake3: &ssa_hex,
        expected_artifact_blake3: &art_hex,
        expected_prop_merkle_blake3: None,
        obligation_sexp: None,
        ssa_source: None,
        prog_def_name: None,
        entry_pre_def_name: None,
        spec_def_name: None,
        spec_ast_blake3: spec_hex,
        require_spec_verified: require_spec,
        live_replay: None,
    };

    // 1. Cross-ISA credit transfer: supplying an `aarch64` consumer request for an `x86_64` symbol fails closed.
    let mut wrong_isa = BTreeMap::new();
    wrong_isa.insert(
        SymbolSliceKey::new("aarch64", "sym_a"),
        ReleaseBundleSymbolRequest {
            symbol_request: StoreWorldSymbolRequest {
                request: mk_req(true, Some("0000000000000000000000000000000000000000000000000000000000000000")),
                nonvacuous_theorem: "sym_a_nonvacuous",
            },
            target_isa: "aarch64",
            evidence_tier: ClaimEvidenceTier::RelocatableUniversalNative,
        },
    );
    assert_eq!(
        certify_npkg_store_world_release_bundle(&pkg, &wrong_isa)
            .expect_err("cross-ISA credit transfer must fail closed")
            .code,
        E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN
    );

    // 2. Non-universal evidence tiers fail closed with E_RELEASE_NON_UNIVERSAL_EVIDENCE.
    for tier in [
        ClaimEvidenceTier::ConcreteVectorRun,
        ClaimEvidenceTier::AbstractOracleComposition,
        ClaimEvidenceTier::FixedHarnessUniversal,
    ] {
        let mut non_univ = BTreeMap::new();
        non_univ.insert(
            SymbolSliceKey::new("x86_64", "sym_a"),
            ReleaseBundleSymbolRequest {
                symbol_request: StoreWorldSymbolRequest {
                    request: mk_req(true, Some("0000000000000000000000000000000000000000000000000000000000000000")),
                    nonvacuous_theorem: "sym_a_nonvacuous",
                },
                target_isa: "x86_64",
                evidence_tier: tier,
            },
        );
        assert_eq!(
            certify_npkg_store_world_release_bundle(&pkg, &non_univ)
                .expect_err("non-universal evidence tier must fail closed")
                .code,
            E_RELEASE_NON_UNIVERSAL_EVIDENCE
        );
    }

    // 3. Compilation-only / missing pinned spec digest fails closed with E_RELEASE_MISSING_SPEC_VERIFIED.
    let mut comp_only = BTreeMap::new();
    comp_only.insert(
        SymbolSliceKey::new("x86_64", "sym_a"),
        ReleaseBundleSymbolRequest {
            symbol_request: StoreWorldSymbolRequest {
                request: mk_req(false, None),
                nonvacuous_theorem: "sym_a_nonvacuous",
            },
            target_isa: "x86_64",
            evidence_tier: ClaimEvidenceTier::RelocatableUniversalNative,
        },
    );
    assert_eq!(
        certify_npkg_store_world_release_bundle(&pkg, &comp_only)
            .expect_err("compilation_verified-only promotion must fail closed")
            .code,
        E_RELEASE_MISSING_SPEC_VERIFIED
    );
}
