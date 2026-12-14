//! Deterministic Test-Only NIST SP 800-208 `LMS_SHAKE_M32_H5` Signer & `.npkg` Envelope Signing.
//!
//! Direct Rust port of `TestLmsSigner`, `canonicalNpkgSigningMessage`,
//! `npkgSigningInputsFromHeader`, and `signNpkgEnvelope` from
//! `tools/noble-crypto-so/iroh-bundle-hotswap.mjs`, reusing `noble-verify-core::pqc_lms::shake256_32`.

use noble_verify_core::pqc_lms::shake256_32;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

const LMS_SHAKE_M32_H5: u32 = 0x0000_000f;
const LMOTS_SHAKE_N32_W8: u32 = 0x0000_000c;
const LMOTS_P: usize = 34;
const LMS_MAX_LEAVES: usize = 32;
const LMS_TREE_H: usize = 5;
const D_PBLC: [u8; 2] = [0x80, 0x80];
const D_MESG: [u8; 2] = [0x81, 0x81];
const D_LEAF: [u8; 2] = [0x82, 0x82];
const D_INTR: [u8; 2] = [0x83, 0x83];

pub fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(char::from(HEX[(b >> 4) as usize]));
        out.push(char::from(HEX[(b & 0x0f) as usize]));
    }
    out
}

pub fn decode_hex(s: &str) -> Result<Vec<u8>, String> {
    if !s.len().is_multiple_of(2) {
        return Err(format!("odd-length hex string: {}", s.len()));
    }
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.chunks_exact(2) {
        let pair_str = std::str::from_utf8(pair).map_err(|e| e.to_string())?;
        let v = u8::from_str_radix(pair_str, 16)
            .map_err(|e| format!("invalid hex byte '{pair_str}': {e}"))?;
        out.push(v);
    }
    Ok(out)
}

#[derive(Clone, Debug)]
pub struct TestLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: Vec<[u8; 32]>,
}

impl TestLmsSigner {
    pub fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut signer = Self {
            tree_i,
            seed,
            nodes: vec![[0u8; 32]; 64],
        };
        for q in 0..LMS_MAX_LEAVES {
            let q_be = (q as u32).to_be_bytes();
            let mut kc_buf = vec![0u8; 22 + LMOTS_P * 32];
            kc_buf[0..16].copy_from_slice(&tree_i);
            kc_buf[16..20].copy_from_slice(&q_be);
            kc_buf[20..22].copy_from_slice(&D_PBLC);
            for i in 0..LMOTS_P {
                let mut tmp = signer.ots_secret(q as u32, i as u16);
                for j in 0u8..255u8 {
                    tmp = signer.chain_step(&q_be, i as u16, j, &tmp);
                }
                kc_buf[22 + i * 32..22 + (i + 1) * 32].copy_from_slice(&tmp);
            }
            let kc = shake256_32(&kc_buf);
            let mut leaf_buf = [0u8; 54];
            leaf_buf[0..16].copy_from_slice(&tree_i);
            leaf_buf[16..20].copy_from_slice(&((LMS_MAX_LEAVES + q) as u32).to_be_bytes());
            leaf_buf[20..22].copy_from_slice(&D_LEAF);
            leaf_buf[22..54].copy_from_slice(&kc);
            signer.nodes[LMS_MAX_LEAVES + q] = shake256_32(&leaf_buf);
        }
        for r in (1..LMS_MAX_LEAVES).rev() {
            let mut buf = [0u8; 86];
            buf[0..16].copy_from_slice(&tree_i);
            buf[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            buf[20..22].copy_from_slice(&D_INTR);
            buf[22..54].copy_from_slice(&signer.nodes[2 * r]);
            buf[54..86].copy_from_slice(&signer.nodes[2 * r + 1]);
            signer.nodes[r] = shake256_32(&buf);
        }
        signer
    }

    /// Standard deterministic dev/CI test signer matching `iroh-bundle-hotswap.mjs` & `prepare-bundle-artifacts.mjs`.
    pub fn dev_ci_default() -> Self {
        let mut tree_i = [0u8; 16];
        for (i, b) in tree_i.iter_mut().enumerate() {
            *b = ((i * 11 + 3) & 0xff) as u8;
        }
        let mut seed = [0u8; 32];
        for (i, b) in seed.iter_mut().enumerate() {
            *b = ((i * 17 + 5) & 0xff) as u8;
        }
        Self::from_seed(tree_i, seed)
    }

    fn ots_secret(&self, q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(&self.tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(&self.seed);
        shake256_32(&buf)
    }

    fn chain_step(&self, q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(&self.tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(tmp);
        shake256_32(&buf)
    }

    pub fn public_key_hex(&self) -> String {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        encode_hex(&raw)
    }

    pub fn sign_hex(&self, q: u32, c: &[u8; 32], msg: &[u8]) -> String {
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&D_MESG);
        q_in.extend_from_slice(c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let mut sum: u16 = 0;
        for &b in &q_hash {
            sum += u16::from(255u8 - b);
        }
        let mut q_cksm = [0u8; LMOTS_P];
        q_cksm[0..32].copy_from_slice(&q_hash);
        q_cksm[32..34].copy_from_slice(&sum.to_be_bytes());

        let mut sig = Vec::with_capacity(1292);
        sig.extend_from_slice(&q_be);
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(c);
        for (i, &steps) in q_cksm.iter().enumerate() {
            let mut tmp = self.ots_secret(q, i as u16);
            for j in 0..steps {
                tmp = self.chain_step(&q_be, i as u16, j, &tmp);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node = LMS_MAX_LEAVES + (q as usize);
        for _ in 0..LMS_TREE_H {
            sig.extend_from_slice(&self.nodes[node ^ 1]);
            node >>= 1;
        }
        encode_hex(&sig)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct NpkgSigningInputs {
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub exec_text_blake3: String,
    pub metadata_blake3: String,
    pub symtab_blake3: String,
    pub witness_blake3: String,
    pub is_fat_multi_isa: bool,
}

pub fn npkg_signing_inputs_from_header(npkg_bytes: &[u8]) -> Result<NpkgSigningInputs, String> {
    if npkg_bytes.len() < 416 {
        return Err(format!(
            "npkg too short to read header signing inputs: {} < 416",
            npkg_bytes.len()
        ));
    }
    let hex_at = |off: usize| encode_hex(&npkg_bytes[off..off + 32]);
    let flags = u32::from_le_bytes([
        npkg_bytes[12],
        npkg_bytes[13],
        npkg_bytes[14],
        npkg_bytes[15],
    ]);
    Ok(NpkgSigningInputs {
        spec_id: hex_at(16),
        contract_id: hex_at(48),
        abi_id: hex_at(80),
        artifact_blake3: hex_at(112),
        exec_text_blake3: hex_at(352),
        metadata_blake3: hex_at(288),
        symtab_blake3: hex_at(256),
        witness_blake3: hex_at(384),
        is_fat_multi_isa: (flags & (1 << 5)) != 0,
    })
}

pub fn canonical_npkg_signing_message(inputs: &NpkgSigningInputs) -> Result<Vec<u8>, String> {
    let mut out = Vec::with_capacity(17 + 8 * 33 + 2);
    out.extend_from_slice(b"noble-lms-npkg/v1");
    for hex in [
        &inputs.spec_id,
        &inputs.contract_id,
        &inputs.abi_id,
        &inputs.artifact_blake3,
        &inputs.exec_text_blake3,
        &inputs.metadata_blake3,
        &inputs.symtab_blake3,
        &inputs.witness_blake3,
    ] {
        let bytes = decode_hex(hex)?;
        if bytes.len() != 32 {
            return Err(format!("npkg signing input is not 32 bytes: {hex}"));
        }
        out.push(0u8);
        out.extend_from_slice(&bytes);
    }
    out.push(0u8);
    out.push(u8::from(inputs.is_fat_multi_isa));
    Ok(out)
}

pub fn sign_npkg_envelope(
    signer: &TestLmsSigner,
    leaf_q: u32,
    inputs: &NpkgSigningInputs,
) -> Result<Value, String> {
    let msg = canonical_npkg_signing_message(inputs)?;
    let mut nonce = [0u8; 32];
    for (i, b) in nonce.iter_mut().enumerate() {
        *b = ((0x42u32 + leaf_q + (i as u32)) & 0xff) as u8;
    }
    Ok(json!({
        "schema": "noble-lms-npkg-envelope/v1",
        "signature_kind": "lms_shake_m32_h5_cnsa2",
        "spec_id": inputs.spec_id,
        "contract_id": inputs.contract_id,
        "abi_id": inputs.abi_id,
        "artifact_blake3": inputs.artifact_blake3,
        "exec_text_blake3": inputs.exec_text_blake3,
        "metadata_blake3": inputs.metadata_blake3,
        "symtab_blake3": inputs.symtab_blake3,
        "witness_blake3": inputs.witness_blake3,
        "is_fat_multi_isa": inputs.is_fat_multi_isa,
        "lms_pubkey_hex": signer.public_key_hex(),
        "lms_leaf_index_q": leaf_q,
        "lms_signature_hex": signer.sign_hex(leaf_q, &nonce, &msg),
    }))
}
