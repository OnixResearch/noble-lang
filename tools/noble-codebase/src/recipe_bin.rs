use serde::{Deserialize, Serialize};

use crate::identity::DeclRecord;

const MAGIC: &[u8; 4] = b"NRB1";
const FORMAT_VERSION: u16 = 1;
const FLAG_REFLECT_ESCAPES: u16 = 1 << 0;
const FLAG_IS_DATA_ONLY: u16 = 1 << 1;

/// Frozen Spec §12 canonical binary recipe representation (`noble-recipe-bin/v1`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct BinaryRecipe {
    pub schema: String,
    pub module: String,
    pub version: String,
    pub name: String,
    pub kind: String,
    pub reflect_escapes: bool,
    pub is_data_only: bool,
    pub params: Vec<String>,
    pub body_tokens: Vec<String>,
    pub structural_hash: String,
    pub syntax_hash: String,
    pub nominal_hash: String,
    pub closure_hash: String,
    pub binary_blake3: String,
}

fn push_str(buf: &mut Vec<u8>, s: &str) {
    let b = s.as_bytes();
    buf.extend_from_slice(&(b.len() as u32).to_be_bytes());
    buf.extend_from_slice(b);
}

fn push_vec_str(buf: &mut Vec<u8>, items: &[String]) {
    buf.extend_from_slice(&(items.len() as u32).to_be_bytes());
    for s in items {
        push_str(buf, s);
    }
}

fn read_u16(bytes: &[u8], cursor: &mut usize) -> Result<u16, String> {
    if *cursor + 2 > bytes.len() {
        return Err("truncated u16 in noble-recipe-bin/v1".to_string());
    }
    let v = u16::from_be_bytes([bytes[*cursor], bytes[*cursor + 1]]);
    *cursor += 2;
    Ok(v)
}

fn read_u32(bytes: &[u8], cursor: &mut usize) -> Result<u32, String> {
    if *cursor + 4 > bytes.len() {
        return Err("truncated u32 in noble-recipe-bin/v1".to_string());
    }
    let v = u32::from_be_bytes([
        bytes[*cursor],
        bytes[*cursor + 1],
        bytes[*cursor + 2],
        bytes[*cursor + 3],
    ]);
    *cursor += 4;
    Ok(v)
}

fn read_str(bytes: &[u8], cursor: &mut usize) -> Result<String, String> {
    let len = read_u32(bytes, cursor)? as usize;
    if *cursor + len > bytes.len() {
        return Err("truncated string field in noble-recipe-bin/v1".to_string());
    }
    let s = std::str::from_utf8(&bytes[*cursor..*cursor + len])
        .map_err(|e| format!("invalid utf-8 in noble-recipe-bin/v1: {e}"))?
        .to_string();
    *cursor += len;
    Ok(s)
}

fn read_vec_str(bytes: &[u8], cursor: &mut usize) -> Result<Vec<String>, String> {
    let count = read_u32(bytes, cursor)? as usize;
    if count > 65_536 {
        return Err("excessive string vector count in noble-recipe-bin/v1".to_string());
    }
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(read_str(bytes, cursor)?);
    }
    Ok(out)
}

/// Encodes a `DeclRecord` into deterministic `noble-recipe-bin/v1` canonical binary format
/// with a trailing 32-byte BLAKE3 checksum.
pub fn encode_recipe_bin(decl: &DeclRecord, reflect_escapes: bool) -> (Vec<u8>, BinaryRecipe) {
    let kind_s = serde_json::to_string(&decl.kind)
        .unwrap_or_else(|_| "\"def\"".to_string())
        .trim_matches('"')
        .to_string();
    let params: Vec<String> = decl.effects.clone();
    let body_tokens: Vec<String> = decl
        .raw_source
        .split_whitespace()
        .map(String::from)
        .collect();

    let mut flags = 0u16;
    if reflect_escapes {
        flags |= FLAG_REFLECT_ESCAPES;
    }
    if decl.is_data_only {
        flags |= FLAG_IS_DATA_ONLY;
    }

    let mut payload = Vec::with_capacity(256);
    payload.extend_from_slice(MAGIC);
    payload.extend_from_slice(&FORMAT_VERSION.to_be_bytes());
    payload.extend_from_slice(&flags.to_be_bytes());
    push_str(&mut payload, &decl.module);
    push_str(&mut payload, &decl.version);
    push_str(&mut payload, &decl.name);
    push_str(&mut payload, &kind_s);
    push_vec_str(&mut payload, &params);
    push_vec_str(&mut payload, &body_tokens);
    push_str(&mut payload, &decl.structural_hash);
    push_str(&mut payload, &decl.syntax_hash);
    push_str(&mut payload, &decl.nominal_hash);
    push_str(&mut payload, &decl.closure_hash);

    let mut h = blake3::Hasher::new();
    h.update(b"noble-recipe-bin/v1\0");
    h.update(&payload);
    let digest = h.finalize();
    let binary_blake3 = digest.to_hex().to_string();
    payload.extend_from_slice(digest.as_bytes());

    let rec = BinaryRecipe {
        schema: "noble-recipe-bin/v1".to_string(),
        module: decl.module.clone(),
        version: decl.version.clone(),
        name: decl.name.clone(),
        kind: kind_s,
        reflect_escapes,
        is_data_only: decl.is_data_only,
        params,
        body_tokens,
        structural_hash: decl.structural_hash.clone(),
        syntax_hash: decl.syntax_hash.clone(),
        nominal_hash: decl.nominal_hash.clone(),
        closure_hash: decl.closure_hash.clone(),
        binary_blake3,
    };
    (payload, rec)
}

/// Strictly decodes and verifies a `noble-recipe-bin/v1` binary buffer.
/// Fails closed on bad magic, unsupported version, unknown flags, truncation, trailing bytes,
/// or 1-bit BLAKE3 checksum tamper.
pub fn decode_recipe_bin(bytes: &[u8]) -> Result<BinaryRecipe, String> {
    if bytes.len() < 4 + 2 + 2 + 32 {
        return Err("noble-recipe-bin/v1 buffer too short".to_string());
    }
    let payload_len = bytes.len() - 32;
    let payload = &bytes[..payload_len];
    let trailing_digest = &bytes[payload_len..];

    let mut h = blake3::Hasher::new();
    h.update(b"noble-recipe-bin/v1\0");
    h.update(payload);
    let actual = h.finalize();
    if actual.as_bytes() != trailing_digest {
        return Err("noble-recipe-bin/v1 checksum mismatch (tampered binary refused)".to_string());
    }

    if &payload[..4] != MAGIC {
        return Err("invalid noble-recipe-bin/v1 magic header".to_string());
    }
    let mut cursor = 4usize;
    let ver = read_u16(payload, &mut cursor)?;
    if ver != FORMAT_VERSION {
        return Err(format!("unsupported noble-recipe-bin version {ver}"));
    }
    let flags = read_u16(payload, &mut cursor)?;
    let known_mask = FLAG_REFLECT_ESCAPES | FLAG_IS_DATA_ONLY;
    if (flags & !known_mask) != 0 {
        return Err(format!("unknown noble-recipe-bin flags 0x{flags:04x}"));
    }
    let reflect_escapes = (flags & FLAG_REFLECT_ESCAPES) != 0;
    let is_data_only = (flags & FLAG_IS_DATA_ONLY) != 0;

    let module = read_str(payload, &mut cursor)?;
    let version = read_str(payload, &mut cursor)?;
    let name = read_str(payload, &mut cursor)?;
    let kind = read_str(payload, &mut cursor)?;
    let params = read_vec_str(payload, &mut cursor)?;
    let body_tokens = read_vec_str(payload, &mut cursor)?;
    let structural_hash = read_str(payload, &mut cursor)?;
    let syntax_hash = read_str(payload, &mut cursor)?;
    let nominal_hash = read_str(payload, &mut cursor)?;
    let closure_hash = read_str(payload, &mut cursor)?;

    if cursor != payload.len() {
        return Err(format!(
            "trailing unparsed bytes in noble-recipe-bin/v1 ({} extra bytes)",
            payload.len() - cursor
        ));
    }

    Ok(BinaryRecipe {
        schema: "noble-recipe-bin/v1".to_string(),
        module,
        version,
        name,
        kind,
        reflect_escapes,
        is_data_only,
        params,
        body_tokens,
        structural_hash,
        syntax_hash,
        nominal_hash,
        closure_hash,
        binary_blake3: actual.to_hex().to_string(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::identity::DeclKind;

    #[test]
    fn canonical_binary_roundtrip_and_tamper_refusal() {
        let decl = DeclRecord {
            module: "rwkv7".into(),
            version: "1".into(),
            name: "zero_drift".into(),
            kind: DeclKind::Def,
            source_path: "fixtures/rwkv7/zero-drift.noble".into(),
            signature: "(x I64) (delta I64) -> I64".into(),
            normalized_sig: "(p0 p1) -> I64".into(),
            raw_source: "def zero_drift (x delta) [ 0 * + ]".into(),
            is_data_only: true,
            effects: vec![],
            deps: vec![],
            structural_hash: "aa".repeat(32),
            syntax_hash: "bb".repeat(32),
            nominal_hash: "cc".repeat(32),
            closure_hash: "dd".repeat(32),
        };
        let (mut bytes, encoded) = encode_recipe_bin(&decl, false);
        let decoded = decode_recipe_bin(&bytes).unwrap();
        assert_eq!(encoded, decoded);

        // Flip 1 bit in payload -> fail closed
        bytes[12] ^= 0x01;
        assert!(decode_recipe_bin(&bytes).is_err());
    }
}
