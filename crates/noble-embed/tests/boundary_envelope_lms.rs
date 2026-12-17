#![forbid(unsafe_code)]
//! Regression tests: `EmbedAuthPolicy::PinnedLmsPublicKey` accepts the approval form the release
//! packer writes, a bare `noble-lms-boundary-package-envelope/v1`, with the bindings
//! `noble-witness-check verify-npkg` applies.
//!
//! Before this, `noble-embed` accepted only its own `noble-lms-npkg-envelope/v1` or a full
//! `boundary-package/v1` document, so it refused every signed package the release ships
//! (`E_EMBED_LMS_INVALID_ENVELOPE`). The envelope signs the ELF payload (`so_blake3`), the three
//! identities, the executable text and the static stack bound; the tests below check that each
//! of those is tied to the container and that nothing else can stand in for the pinned key.

use noble_embed::npkg::{
    load_verified_npkg, EmbedAuthPolicy, HostIsaCaps, ELF_MACHINE_X86_64, NPKG_FLAG_ELF_DYN,
    NPKG_FLAG_HAS_APPROVAL, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE,
    NPKG_MAGIC, NPKG_VERSION,
};
use noble_embed::{
    canonical_boundary_package_signing_message, BoundaryPackageSigningInputs,
    BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA,
};
use noble_pcc::pqc_lms::{
    encode_hex, shake256_32, LmsPublicKey, LmsSignature, LmsTreeHeight, LMOTS_SHAKE_N32_W8,
    LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_SHAKE_M32_H10, LMS_SHAKE_M32_H5,
};

const SPEC_ID: [u8; 32] = [0x61u8; 32];
const CONTRACT_ID: [u8; 32] = [0x62u8; 32];
const ABI_ID: [u8; 32] = [0x63u8; 32];
const PAGE: usize = 0x1000;
/// `entry`: `mov eax, 1; ret` (stack 16 B) and `helper`: `mov eax, 42; ret` (stack 48 B).
const SYMBOLS: [(&str, &[u8], u32); 2] = [
    ("entry", &[0xB8, 0x01, 0x00, 0x00, 0x00, 0xC3], 16),
    ("helper", &[0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3], 48),
];
const MAX_STACK: u32 = 48;

fn put(buf: &mut [u8], off: usize, bytes: &[u8]) {
    buf[off..off + bytes.len()].copy_from_slice(bytes);
}

fn align_up(v: usize, a: usize) -> usize {
    v.div_ceil(a) * a
}

fn sysv_hash(name: &[u8]) -> u32 {
    name.iter().fold(0u32, |acc, &b| {
        let h = (acc << 4).wrapping_add(u32::from(b));
        let high = h & 0xf000_0000;
        (h ^ (high >> 24)) & !high
    })
}

/// A minimal LMS-SHAKE signer (4 usable leaves), as in `wave22_redteam_audit.rs`.
struct TestLmsSigner {
    height: LmsTreeHeight,
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: Vec<[u8; 32]>,
}

impl TestLmsSigner {
    fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, cur: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(cur);
        shake256_32(&buf)
    }

    fn derive_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn new(height: LmsTreeHeight, label: &[u8]) -> Self {
        let tree_i = *blake3::hash(label).as_bytes();
        let tree_i: [u8; 16] = tree_i[..16].try_into().expect("16 bytes");
        let seed = *blake3::hash(&[label, b"/seed"].concat()).as_bytes();
        let leaves: usize = match height {
            LmsTreeHeight::H5 => 32,
            LmsTreeHeight::H10 => 1024,
        };
        let mut nodes = vec![[0u8; 32]; leaves * 2];
        for q in 0..leaves {
            let leaf_idx = leaves + q;
            if q < 4 {
                let q_u32 = q as u32;
                let q_be = q_u32.to_be_bytes();
                let mut kc_in = Vec::with_capacity(22 + 34 * 32);
                kc_in.extend_from_slice(&tree_i);
                kc_in.extend_from_slice(&q_be);
                kc_in.extend_from_slice(&[0x80, 0x80]);
                for i in 0..34u16 {
                    let mut tmp = Self::derive_secret(&seed, &tree_i, q_u32, i);
                    for j in 0..255u8 {
                        tmp = Self::chain_step(&tree_i, &q_be, i, j, &tmp);
                    }
                    kc_in.extend_from_slice(&tmp);
                }
                let kc = shake256_32(&kc_in);
                let mut leaf_in = [0u8; 54];
                leaf_in[0..16].copy_from_slice(&tree_i);
                leaf_in[16..20].copy_from_slice(&(leaf_idx as u32).to_be_bytes());
                leaf_in[20..22].copy_from_slice(&[0x82, 0x82]);
                leaf_in[22..54].copy_from_slice(&kc);
                nodes[leaf_idx] = shake256_32(&leaf_in);
            } else {
                let mut stub = [0u8; 40];
                stub[0..32].copy_from_slice(&seed);
                stub[32..40].copy_from_slice(&(q as u64).to_le_bytes());
                nodes[leaf_idx] = shake256_32(&stub);
            }
        }
        for r in (1..leaves).rev() {
            let mut intr = [0u8; 86];
            intr[0..16].copy_from_slice(&tree_i);
            intr[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            intr[20..22].copy_from_slice(&[0x83, 0x83]);
            intr[22..54].copy_from_slice(&nodes[r * 2]);
            intr[54..86].copy_from_slice(&nodes[r * 2 + 1]);
            nodes[r] = shake256_32(&intr);
        }
        Self {
            height,
            tree_i,
            seed,
            nodes,
        }
    }

    fn lms_type(&self) -> (u32, usize, usize) {
        match self.height {
            LmsTreeHeight::H5 => (LMS_SHAKE_M32_H5, 32, 5),
            LmsTreeHeight::H10 => (LMS_SHAKE_M32_H10, 1024, 10),
        }
    }

    fn pubkey(&self) -> LmsPublicKey {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&self.lms_type().0.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid pubkey")
    }

    fn sign_hex(&self, q: u32, msg: &[u8]) -> String {
        let (lms_type, leaves, h_steps) = self.lms_type();
        let c = *blake3::hash(msg).as_bytes();
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&[0x81, 0x81]);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let mut cksm = 0u16;
        for &b in &q_hash {
            cksm = cksm.wrapping_add(u16::from(255 - b));
        }
        let mut q_cksm = [0u8; 34];
        q_cksm[0..32].copy_from_slice(&q_hash);
        q_cksm[32..34].copy_from_slice(&cksm.to_be_bytes());
        let mut sig = Vec::with_capacity(1452);
        sig.extend_from_slice(&q_be);
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let mut tmp = Self::derive_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&lms_type.to_be_bytes());
        let mut node = leaves + q as usize;
        for _ in 0..h_steps {
            sig.extend_from_slice(&self.nodes[node ^ 1]);
            node >>= 1;
        }
        LmsSignature::from_bytes(&sig).expect("valid sig").to_hex()
    }
}

/// `(name, exec_text offset, size, stack bound)` of each listed symbol.
type Listed = Vec<(String, u32, u32, u32)>;

/// Section-less `ET_DYN` in the release layout: loader tables in a read-only `PT_LOAD`, the two
/// symbols at 0x1000 with 2 bytes of `int3` between them, and a non-executable `PT_GNU_STACK`.
/// Returns the ELF, its executable text and the listed symbols.
fn build_payload() -> (Vec<u8>, Vec<u8>, Listed) {
    let mut text = Vec::new();
    let mut listed = Vec::new();
    for (i, &(name, code, stack)) in SYMBOLS.iter().enumerate() {
        if i > 0 {
            text.extend_from_slice(&[0xCC, 0xCC]);
        }
        listed.push((name.to_string(), text.len() as u32, code.len() as u32, stack));
        text.extend_from_slice(code);
    }
    let mut dynstr = vec![0u8];
    let mut dynsym = vec![0u8; (1 + listed.len()) * 24];
    let nbucket = 3usize;
    let mut buckets = vec![0u32; nbucket];
    let mut chains = vec![0u32; 1 + listed.len()];
    for (i, (name, off, size, _)) in listed.iter().enumerate() {
        let b = (i + 1) * 24;
        put(&mut dynsym, b, &(dynstr.len() as u32).to_le_bytes());
        dynstr.extend_from_slice(name.as_bytes());
        dynstr.push(0);
        dynsym[b + 4] = 0x12;
        put(&mut dynsym, b + 6, &1u16.to_le_bytes());
        put(&mut dynsym, b + 8, &(PAGE as u64 + u64::from(*off)).to_le_bytes());
        put(&mut dynsym, b + 16, &u64::from(*size).to_le_bytes());
        let bucket = sysv_hash(name.as_bytes()) as usize % nbucket;
        chains[i + 1] = buckets[bucket];
        buckets[bucket] = (i + 1) as u32;
    }
    let mut hash = Vec::new();
    hash.extend_from_slice(&(nbucket as u32).to_le_bytes());
    hash.extend_from_slice(&(chains.len() as u32).to_le_bytes());
    for word in buckets.iter().chain(chains.iter()) {
        hash.extend_from_slice(&word.to_le_bytes());
    }
    let (phoff, hash_off) = (64usize, 0x120usize);
    let dynsym_off = align_up(hash_off + hash.len(), 8);
    let dynstr_off = align_up(dynsym_off + dynsym.len(), 8);
    let dynamic_off = align_up(dynstr_off + dynstr.len(), 8);
    let dynamic: [(i64, u64); 6] = [
        (4, hash_off as u64),
        (5, dynstr_off as u64),
        (6, dynsym_off as u64),
        (10, dynstr.len() as u64),
        (11, 24),
        (0, 0),
    ];
    let ro_len = dynamic_off + dynamic.len() * 16;
    let mut elf = vec![0u8; PAGE + text.len()];
    put(&mut elf, 0, &[0x7f, b'E', b'L', b'F', 2, 1, 1]);
    put(&mut elf, 16, &3u16.to_le_bytes());
    put(&mut elf, 18, &ELF_MACHINE_X86_64.to_le_bytes());
    put(&mut elf, 20, &1u32.to_le_bytes());
    put(&mut elf, 32, &(phoff as u64).to_le_bytes());
    put(&mut elf, 52, &64u16.to_le_bytes());
    put(&mut elf, 54, &56u16.to_le_bytes());
    put(&mut elf, 56, &4u16.to_le_bytes());
    let phdrs: [(u32, u32, u64, u64); 4] = [
        (1, 4, 0, ro_len as u64),
        (1, 5, PAGE as u64, text.len() as u64),
        (2, 4, dynamic_off as u64, (dynamic.len() * 16) as u64),
        (0x6474_e551, 6, 0, 0),
    ];
    for (i, &(p_type, flags, at, len)) in phdrs.iter().enumerate() {
        let b = phoff + i * 56;
        put(&mut elf, b, &p_type.to_le_bytes());
        put(&mut elf, b + 4, &flags.to_le_bytes());
        for field in [8, 16, 24] {
            put(&mut elf, b + field, &at.to_le_bytes());
        }
        put(&mut elf, b + 32, &len.to_le_bytes());
        put(&mut elf, b + 40, &len.to_le_bytes());
        put(&mut elf, b + 48, &8u64.to_le_bytes());
    }
    put(&mut elf, hash_off, &hash);
    put(&mut elf, dynsym_off, &dynsym);
    put(&mut elf, dynstr_off, &dynstr);
    for (i, &(tag, value)) in dynamic.iter().enumerate() {
        put(&mut elf, dynamic_off + i * 16, &tag.to_le_bytes());
        put(&mut elf, dynamic_off + i * 16 + 8, &value.to_le_bytes());
    }
    put(&mut elf, PAGE, &text);
    (elf, text, listed)
}

/// Single-ISA `.npkg` with `max_stack` declared in its metadata and `approval` embedded.
fn npkg(elf: &[u8], text: &[u8], listed: &Listed, max_stack: u32, approval: &[u8]) -> Vec<u8> {
    let mut symtab = Vec::new();
    let mut meta_symbols = Vec::new();
    for (name, off, size, stack) in listed {
        let mut entry = [0u8; 128];
        put(&mut entry, 0, name.as_bytes());
        put(&mut entry, 64, &off.to_le_bytes());
        put(&mut entry, 68, &size.to_le_bytes());
        put(&mut entry, 72, &stack.to_le_bytes());
        put(&mut entry, 80, b"x86_64");
        symtab.extend_from_slice(&entry);
        meta_symbols.push(serde_json::json!({
            "name": name, "exec_offset": off, "size_bytes": size,
            "stack_bound_bytes": stack, "isa_required": "x86_64"
        }));
    }
    let metadata = serde_json::to_vec(&serde_json::json!({
        "schema": "npkg-metadata/v1",
        "package_name": "boundary_envelope.npkg",
        "verification_tier": "T1_NATIVE_BYTES",
        "isa_required": "x86_64",
        "spec_id": encode_hex(&SPEC_ID),
        "contract_id": encode_hex(&CONTRACT_ID),
        "abi_id": encode_hex(&ABI_ID),
        "max_stack_bound_bytes": max_stack,
        "symbols": meta_symbols,
    }))
    .expect("metadata json");

    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len();
    out.extend_from_slice(&symtab);
    let meta_off = align_up(out.len(), 8);
    out.resize(meta_off, 0);
    out.extend_from_slice(&metadata);
    let exec_off = align_up(out.len(), 4096);
    out.resize(exec_off, 0);
    out.extend_from_slice(text);
    let pay_off = align_up(out.len(), 4096);
    out.resize(pay_off, 0);
    out.extend_from_slice(elf);
    let app_off = align_up(out.len(), 8);
    out.resize(app_off, 0);
    out.extend_from_slice(approval);

    let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | NPKG_FLAG_HAS_APPROVAL;
    let pay_b3 = *blake3::hash(elf).as_bytes();
    let mut hdr = [0u8; NPKG_HEADER_SIZE];
    put(&mut hdr, 0, &NPKG_MAGIC);
    put(&mut hdr, 8, &NPKG_VERSION.to_le_bytes());
    put(&mut hdr, 12, &flags.to_le_bytes());
    put(&mut hdr, 16, &SPEC_ID);
    put(&mut hdr, 48, &CONTRACT_ID);
    put(&mut hdr, 80, &ABI_ID);
    put(&mut hdr, 112, &pay_b3);
    put(&mut hdr, 144, &(symtab_off as u64).to_le_bytes());
    put(&mut hdr, 152, &(listed.len() as u32).to_le_bytes());
    put(&mut hdr, 156, &128u32.to_le_bytes());
    put(&mut hdr, 160, &(meta_off as u64).to_le_bytes());
    put(&mut hdr, 168, &(metadata.len() as u64).to_le_bytes());
    put(&mut hdr, 176, &(pay_off as u64).to_le_bytes());
    put(&mut hdr, 184, &(elf.len() as u64).to_le_bytes());
    put(&mut hdr, 192, &(exec_off as u64).to_le_bytes());
    put(&mut hdr, 200, &(text.len() as u64).to_le_bytes());
    put(&mut hdr, 224, &(app_off as u64).to_le_bytes());
    put(&mut hdr, 232, &(approval.len() as u64).to_le_bytes());
    put(&mut hdr, 240, &(out.len() as u64).to_le_bytes());
    put(&mut hdr, 256, blake3::hash(&symtab).as_bytes());
    put(&mut hdr, 288, blake3::hash(&metadata).as_bytes());
    put(&mut hdr, 320, &pay_b3);
    put(&mut hdr, 352, blake3::hash(text).as_bytes());
    put(&mut hdr, 384, blake3::hash(&[]).as_bytes());
    put(&mut hdr, 416, blake3::hash(approval).as_bytes());
    let hdr_b3 = *blake3::hash(&hdr[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    put(&mut hdr, 480, &hdr_b3);
    out[0..NPKG_HEADER_SIZE].copy_from_slice(&hdr);
    out
}

/// The signed fields as the release packer fills them for this payload.
fn release_inputs(elf: &[u8], text: &[u8]) -> BoundaryPackageSigningInputs {
    BoundaryPackageSigningInputs {
        spec_id: SPEC_ID,
        contract_id: CONTRACT_ID,
        abi_id: ABI_ID,
        dossier_blake3: *blake3::hash(b"dossier").as_bytes(),
        so_blake3: *blake3::hash(elf).as_bytes(),
        impl_cert_blake3: *blake3::hash(b"impl-cert").as_bytes(),
        merkle_v2_blake3: *blake3::hash(b"merkle-v2").as_bytes(),
        static_stack_bound_bytes: u64::from(MAX_STACK),
        receipt_blake3: *blake3::hash(b"receipt").as_bytes(),
        symbol_text_blake3: *blake3::hash(text).as_bytes(),
        claim_id: *blake3::hash(b"claim").as_bytes(),
    }
}

/// `signed` is what the signature covers; `shown` is what the envelope's fields claim.
fn envelope(
    signer: &TestLmsSigner,
    signed: &BoundaryPackageSigningInputs,
    shown: &BoundaryPackageSigningInputs,
) -> serde_json::Value {
    serde_json::json!({
        "schema": BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA,
        "signature_kind": LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
        "spec_id": encode_hex(&shown.spec_id),
        "contract_id": encode_hex(&shown.contract_id),
        "abi_id": encode_hex(&shown.abi_id),
        "dossier_blake3": encode_hex(&shown.dossier_blake3),
        "so_blake3": encode_hex(&shown.so_blake3),
        "impl_cert_blake3": encode_hex(&shown.impl_cert_blake3),
        "merkle_v2_blake3": encode_hex(&shown.merkle_v2_blake3),
        "static_stack_bound_bytes": shown.static_stack_bound_bytes,
        "receipt_blake3": encode_hex(&shown.receipt_blake3),
        "symbol_text_blake3": encode_hex(&shown.symbol_text_blake3),
        "claim_id": encode_hex(&shown.claim_id),
        "lms_signature_hex": signer.sign_hex(2, &canonical_boundary_package_signing_message(signed)),
    })
}

fn load(package: &[u8], key: &TestLmsSigner) -> Result<(&'static str, Option<u32>), &'static str> {
    let policy = EmbedAuthPolicy::PinnedLmsPublicKey(key.pubkey());
    load_verified_npkg(package, &policy, HostIsaCaps::x86_64_baseline())
        .map(|b| (b.auth_mode(), b.lms_leaf_index_q()))
        .map_err(|e| e.code)
}

#[test]
fn release_style_envelope_is_admitted_under_the_pinned_key() {
    let signer = TestLmsSigner::new(LmsTreeHeight::H5, b"release key");
    let (elf, text, listed) = build_payload();
    let inputs = release_inputs(&elf, &text);
    let approval = envelope(&signer, &inputs, &inputs).to_string();
    let package = npkg(&elf, &text, &listed, MAX_STACK, approval.as_bytes());
    assert_eq!(load(&package, &signer), Ok(("pinned_lms_h5", Some(2))));
}

#[test]
fn other_keys_and_unsigned_changes_are_refused() {
    let signer = TestLmsSigner::new(LmsTreeHeight::H5, b"release key");
    let attacker = TestLmsSigner::new(LmsTreeHeight::H5, b"attacker key");
    let (elf, text, listed) = build_payload();
    let inputs = release_inputs(&elf, &text);
    let signed_package =
        |approval: &serde_json::Value| npkg(&elf, &text, &listed, MAX_STACK, approval.to_string().as_bytes());

    // A valid envelope from a key the consumer did not pin.
    let foreign = signed_package(&envelope(&attacker, &inputs, &inputs));
    assert_eq!(load(&foreign, &signer), Err("E_EMBED_LMS_SIGNATURE_INVALID"));

    // A field changed after signing.
    let mut shown = inputs;
    shown.dossier_blake3 = *blake3::hash(b"other dossier").as_bytes();
    let altered = signed_package(&envelope(&signer, &inputs, &shown));
    assert_eq!(load(&altered, &signer), Err("E_EMBED_LMS_SIGNATURE_INVALID"));

    // An extra field.
    let mut extra = envelope(&signer, &inputs, &inputs);
    extra["note"] = serde_json::json!("unsigned");
    assert_eq!(load(&signed_package(&extra), &signer), Err("E_EMBED_LMS_INVALID_ENVELOPE"));

    // The envelope names an H5 signature, so an H10 key is refused before any verification.
    let h10 = TestLmsSigner::new(LmsTreeHeight::H10, b"h10 key");
    let h10_package = signed_package(&envelope(&h10, &inputs, &inputs));
    assert_eq!(load(&h10_package, &h10), Err("E_EMBED_LMS_SIGNATURE_INVALID"));
}

#[test]
fn signed_fields_must_describe_this_package() {
    let signer = TestLmsSigner::new(LmsTreeHeight::H5, b"release key");
    let (elf, text, listed) = build_payload();
    let release = release_inputs(&elf, &text);
    let mismatches: [(&str, BoundaryPackageSigningInputs); 4] = [
        ("spec_id", BoundaryPackageSigningInputs { spec_id: [0x99; 32], ..release }),
        ("so_blake3", BoundaryPackageSigningInputs { so_blake3: [0x99; 32], ..release }),
        ("symbol_text_blake3", BoundaryPackageSigningInputs { symbol_text_blake3: [0x99; 32], ..release }),
        (
            "static_stack_bound_bytes",
            BoundaryPackageSigningInputs { static_stack_bound_bytes: 4096, ..release },
        ),
    ];
    for (field, inputs) in mismatches {
        // Correctly signed, but about something other than this container.
        let approval = envelope(&signer, &inputs, &inputs).to_string();
        let package = npkg(&elf, &text, &listed, MAX_STACK, approval.as_bytes());
        assert_eq!(load(&package, &signer), Err("E_EMBED_LMS_BINDING_MISMATCH"), "{field}");
    }

    // Metadata that understates a symbol's flat stack bound is caught immediately as forged.
    let approval = envelope(&signer, &release, &release).to_string();
    let lowered = npkg(&elf, &text, &listed, 32, approval.as_bytes());
    assert_eq!(load(&lowered, &signer), Err("E_EMBED_NPKG_SYMBOL_FORGED"));

    // Consistently lowered symtab+metadata stack bound that understates the signed envelope
    // is caught by the LMS binding check.
    let lowered_listed: Listed = listed
        .iter()
        .map(|(n, o, s, st)| (n.clone(), *o, *s, (*st).min(32)))
        .collect();
    let lowered_consistent = npkg(&elf, &text, &lowered_listed, 32, approval.as_bytes());
    assert_eq!(
        load(&lowered_consistent, &signer),
        Err("E_EMBED_LMS_BINDING_MISMATCH")
    );
}

#[test]
fn code_rewritten_after_signing_is_refused() {
    // The attacker keeps the release envelope, rewrites `helper` to return 0, and recomputes every
    // unkeyed container digest. Only the signed `so_blake3` still names the original payload.
    let signer = TestLmsSigner::new(LmsTreeHeight::H5, b"release key");
    let (elf, text, listed) = build_payload();
    let approval = envelope(&signer, &release_inputs(&elf, &text), &release_inputs(&elf, &text)).to_string();
    let (mut forged_elf, mut forged_text) = (elf.clone(), text.clone());
    let helper_at = listed[1].1 as usize;
    for (buf, base) in [(&mut forged_elf, PAGE), (&mut forged_text, 0)] {
        put(buf, base + helper_at, &[0x31, 0xC0, 0x90, 0x90, 0x90, 0xC3]); // xor eax, eax; ret
    }
    let forged = npkg(&forged_elf, &forged_text, &listed, MAX_STACK, approval.as_bytes());
    assert_eq!(load(&forged, &signer), Err("E_EMBED_LMS_BINDING_MISMATCH"));
}
