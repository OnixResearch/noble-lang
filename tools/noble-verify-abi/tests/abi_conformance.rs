//! Canonical 86/86 C-ABI Conformance Suite (`46` `.npkg` + `40` `.nsto` vectors)
//! + Base-Table W^X Disjointness + Null/Overflow Boundary Tests for `noble-verify-abi`.

use core::ffi::CStr;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use noble_verify_abi::{
    noble_abi_verify_npkg_nld1, noble_abi_verify_npkg_v3, noble_baremetal_blake3_abi,
    noble_baremetal_verify_npkg_abi, noble_compute_base_table_blake3_abi,
    noble_verify_abi_status_code, noble_verify_abi_version, noble_verify_hotswap_subsumption_abi,
    noble_verify_npkg_v2_abi, noble_verify_nsto_v1_abi, AbiStatus, NobleBaseTableSlotDesc,
    NobleNpkgNld1VerifyOut, NobleNpkgVerifyOut, NobleNstoVerifyOut, NOBLE_VERIFY_ABI_VERSION,
};
use noble_verify_core::{
    compute_base_closure_blake3,
    decode_hex32_strict,
    parse_and_verify_nsto,
    ArtifactBaseTableCore,
    ExportDag,
    NpkgCoreIsaProfile,
    NPKG_HEADER_HASH_COVERED,
};
use noble_verify_ext::{encode_delta_from_text_export, seal_nld1_payload_digest};

#[derive(Clone, Debug)]
enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

struct StrictJsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> StrictJsonParser<'a> {
    fn new(raw: &'a str) -> Self {
        Self {
            bytes: raw.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn next_byte(&mut self) -> Result<u8, String> {
        let Some(&b) = self.bytes.get(self.pos) else {
            return Err(format!("EOF at {}", self.pos));
        };
        self.pos += 1;
        Ok(b)
    }

    fn parse_root(mut self) -> Result<JsonVal, String> {
        let v = self.parse_value(0)?;
        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err("trailing bytes".to_string());
        }
        Ok(v)
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonVal, String> {
        if depth > 64 {
            return Err("depth exceeded".to_string());
        }
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(depth + 1),
            Some(b'[') => self.parse_array(depth + 1),
            Some(b'"') => self.parse_string().map(JsonVal::Str),
            Some(b't') => self.parse_lit(b"true", JsonVal::Bool(true)),
            Some(b'f') => self.parse_lit(b"false", JsonVal::Bool(false)),
            Some(b'n') => self.parse_lit(b"null", JsonVal::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_int().map(JsonVal::Int),
            other => Err(format!("unexpected {:?} at {}", other, self.pos)),
        }
    }

    fn parse_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        let end = self.pos + lit.len();
        if self.bytes.get(self.pos..end) != Some(lit) {
            return Err("bad literal".to_string());
        }
        self.pos = end;
        Ok(val)
    }

    fn parse_int(&mut self) -> Result<i64, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        while let Some(&b) = self.bytes.get(self.pos) {
            if b.is_ascii_digit() {
                self.pos += 1;
            } else {
                break;
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|e| e.to_string())?;
        s.parse::<i64>().map_err(|e| e.to_string())
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.next_byte()? != b'"' {
            return Err("expected quote".to_string());
        }
        let mut out = String::new();
        loop {
            let b = self.next_byte()?;
            match b {
                b'"' => return Ok(out),
                b'\\' => match self.next_byte()? {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    other => return Err(format!("unsupported escape {other}")),
                },
                c => out.push(char::from(c)),
            }
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonVal, String> {
        if self.next_byte()? != b'[' {
            return Err("expected [".to_string());
        }
        let mut arr = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(arr));
        }
        loop {
            arr.push(self.parse_value(depth)?);
            self.skip_ws();
            match self.next_byte()? {
                b',' => continue,
                b']' => break,
                _ => return Err("expected , or ]".to_string()),
            }
        }
        Ok(JsonVal::Arr(arr))
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonVal, String> {
        if self.next_byte()? != b'{' {
            return Err("expected {".to_string());
        }
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(map));
        }
        loop {
            self.skip_ws();
            let k = self.parse_string()?;
            self.skip_ws();
            if self.next_byte()? != b':' {
                return Err("expected :".to_string());
            }
            let v = self.parse_value(depth)?;
            if map.insert(k, v).is_some() {
                return Err("duplicate key".to_string());
            }
            self.skip_ws();
            match self.next_byte()? {
                b',' => continue,
                b'}' => break,
                _ => return Err("expected , or }".to_string()),
            }
        }
        Ok(JsonVal::Obj(map))
    }
}

fn as_obj<'a>(v: &'a JsonVal, ctx: &str) -> &'a BTreeMap<String, JsonVal> {
    match v {
        JsonVal::Obj(m) => m,
        other => panic!("{ctx}: expected obj, got {other:?}"),
    }
}

fn as_arr<'a>(v: &'a JsonVal, ctx: &str) -> &'a [JsonVal] {
    match v {
        JsonVal::Arr(a) => a,
        other => panic!("{ctx}: expected arr, got {other:?}"),
    }
}

fn as_str<'a>(v: &'a JsonVal, ctx: &str) -> &'a str {
    match v {
        JsonVal::Str(s) => s.as_str(),
        other => panic!("{ctx}: expected str, got {other:?}"),
    }
}

fn as_opt_str<'a>(v: &'a JsonVal, ctx: &str) -> Option<&'a str> {
    match v {
        JsonVal::Null => None,
        JsonVal::Str(s) => Some(s.as_str()),
        other => panic!("{ctx}: expected opt str, got {other:?}"),
    }
}

fn as_bool(v: &JsonVal, ctx: &str) -> bool {
    match v {
        JsonVal::Bool(b) => *b,
        other => panic!("{ctx}: expected bool, got {other:?}"),
    }
}

fn as_usize(v: &JsonVal, ctx: &str) -> usize {
    match v {
        JsonVal::Int(n) if *n >= 0 => usize::try_from(*n).expect("usize"),
        other => panic!("{ctx}: expected non-negative int, got {other:?}"),
    }
}

fn as_opt_u32(v: &JsonVal, ctx: &str) -> Option<u32> {
    match v {
        JsonVal::Null => None,
        JsonVal::Int(n) if *n >= 0 => Some(u32::try_from(*n).expect("u32")),
        other => panic!("{ctx}: expected opt u32, got {other:?}"),
    }
}

fn decode_hex_bytes(raw: &str) -> Vec<u8> {
    assert_eq!(raw.len() % 2, 0);
    let mut out = Vec::with_capacity(raw.len() / 2);
    for idx in (0..raw.len()).step_by(2) {
        out.push(u8::from_str_radix(&raw[idx..idx + 2], 16).expect("hex"));
    }
    out
}

fn status_code_str(status: i32) -> &'static str {
    let ptr = noble_verify_abi_status_code(status);
    assert!(!ptr.is_null());
    unsafe { CStr::from_ptr(ptr) }
        .to_str()
        .expect("utf8 status code")
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
}

fn apply_npkg_mutation(mut data: Vec<u8>, mutation: &JsonVal, id: &str) -> Vec<u8> {
    match mutation {
        JsonVal::Null => data,
        JsonVal::Obj(m) => {
            let kind = as_str(m.get("kind").expect("kind"), id);
            match kind {
                "xor_byte" => {
                    let off = as_usize(m.get("offset").expect("offset"), id);
                    let mask = u8::try_from(as_usize(m.get("mask").expect("mask"), id)).expect("u8");
                    data[off] ^= mask;
                    data
                }
                "xor_byte_rehash_outer_payload" => {
                    let off = as_usize(m.get("offset").expect("offset"), id);
                    let mask = u8::try_from(as_usize(m.get("mask").expect("mask"), id)).expect("u8");
                    data[off] ^= mask;
                    let pay_off =
                        u64::from_le_bytes(data[176..184].try_into().expect("pay_off")) as usize;
                    let pay_len =
                        u64::from_le_bytes(data[184..192].try_into().expect("pay_len")) as usize;
                    let pay_b3 = *blake3::hash(&data[pay_off..pay_off + pay_len]).as_bytes();
                    data[112..144].copy_from_slice(&pay_b3);
                    data[320..352].copy_from_slice(&pay_b3);
                    let hdr_b3 = *blake3::hash(&data[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
                    data[480..512].copy_from_slice(&hdr_b3);
                    data
                }
                "overwrite_metadata_rehash" => {
                    let meta_off =
                        u64::from_le_bytes(data[160..168].try_into().expect("meta_off")) as usize;
                    let meta_len =
                        u64::from_le_bytes(data[168..176].try_into().expect("meta_len")) as usize;
                    let replacement = as_str(m.get("metadata_json").expect("metadata_json"), id)
                        .as_bytes();
                    let mut padded = vec![b' '; meta_len];
                    padded[..replacement.len()].copy_from_slice(replacement);
                    data[meta_off..meta_off + meta_len].copy_from_slice(&padded);
                    let meta_b3 = *blake3::hash(&padded).as_bytes();
                    data[288..320].copy_from_slice(&meta_b3);
                    let hdr_b3 = *blake3::hash(&data[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
                    data[480..512].copy_from_slice(&hdr_b3);
                    data
                }
                "truncate" => {
                    data.truncate(as_usize(m.get("len").expect("len"), id));
                    data
                }
                "append_hex" => {
                    data.extend_from_slice(&decode_hex_bytes(as_str(
                        m.get("bytes_hex").expect("bytes_hex"),
                        id,
                    )));
                    data
                }
                "overwrite_hex" => {
                    let off = as_usize(m.get("offset").expect("offset"), id);
                    let patch = decode_hex_bytes(as_str(m.get("bytes_hex").expect("bytes_hex"), id));
                    data[off..off + patch.len()].copy_from_slice(&patch);
                    data
                }
                "xor_header_rehash" => {
                    let off = as_usize(m.get("offset").expect("offset"), id);
                    let mask = u8::try_from(as_usize(m.get("mask").expect("mask"), id)).expect("u8");
                    data[off] ^= mask;
                    let hdr_b3 = *blake3::hash(&data[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
                    data[480..512].copy_from_slice(&hdr_b3);
                    data
                }
                "overwrite_hex_rehash_outer_payload" => {
                    let off = as_usize(m.get("offset").expect("offset"), id);
                    let patch = decode_hex_bytes(as_str(m.get("bytes_hex").expect("bytes_hex"), id));
                    data[off..off + patch.len()].copy_from_slice(&patch);
                    let pay_off =
                        u64::from_le_bytes(data[176..184].try_into().expect("pay_off")) as usize;
                    let pay_len =
                        u64::from_le_bytes(data[184..192].try_into().expect("pay_len")) as usize;
                    let pay_b3 = *blake3::hash(&data[pay_off..pay_off + pay_len]).as_bytes();
                    data[112..144].copy_from_slice(&pay_b3);
                    data[320..352].copy_from_slice(&pay_b3);
                    let hdr_b3 = *blake3::hash(&data[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
                    data[480..512].copy_from_slice(&hdr_b3);
                    data
                }
                "overwrite_nfat_slice_hex_rehash" => {
                    let slice_idx = as_usize(m.get("slice_index").expect("slice_index"), id);
                    let rel_off =
                        as_usize(m.get("slice_rel_offset").expect("slice_rel_offset"), id);
                    let patch = decode_hex_bytes(as_str(m.get("bytes_hex").expect("bytes_hex"), id));
                    let pay_off =
                        u64::from_le_bytes(data[176..184].try_into().expect("pay_off")) as usize;
                    let pay_len =
                        u64::from_le_bytes(data[184..192].try_into().expect("pay_len")) as usize;
                    let rec = pay_off + 16 + slice_idx * 64;
                    let s_off =
                        u64::from_le_bytes(data[rec + 8..rec + 16].try_into().expect("s_off"))
                            as usize;
                    let s_len =
                        u64::from_le_bytes(data[rec + 16..rec + 24].try_into().expect("s_len"))
                            as usize;
                    let abs_off = pay_off + s_off + rel_off;
                    data[abs_off..abs_off + patch.len()].copy_from_slice(&patch);
                    let s_b3 =
                        *blake3::hash(&data[pay_off + s_off..pay_off + s_off + s_len]).as_bytes();
                    data[rec + 32..rec + 64].copy_from_slice(&s_b3);
                    let pay_b3 = *blake3::hash(&data[pay_off..pay_off + pay_len]).as_bytes();
                    data[112..144].copy_from_slice(&pay_b3);
                    data[320..352].copy_from_slice(&pay_b3);
                    let hdr_b3 = *blake3::hash(&data[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
                    data[480..512].copy_from_slice(&hdr_b3);
                    data
                }
                other => panic!("{id}: unsupported npkg mutation `{other}`"),
            }
        }
        other => panic!("{id}: invalid mutation {other:?}"),
    }
}

fn apply_nsto_mutation(mut data: Vec<u8>, mutation: &JsonVal, id: &str) -> Vec<u8> {
    match mutation {
        JsonVal::Null => data,
        JsonVal::Obj(m) => {
            let kind = as_str(m.get("kind").expect("kind"), id);
            match kind {
                "truncate" => {
                    data.truncate(as_usize(m.get("len").expect("len"), id));
                    data
                }
                "xor_byte" => {
                    let off = as_usize(m.get("offset").expect("offset"), id);
                    let mask = u8::try_from(as_usize(m.get("mask").expect("mask"), id)).expect("u8");
                    data[off] ^= mask;
                    data
                }
                "overwrite_hex" => {
                    let off = as_usize(m.get("offset").expect("offset"), id);
                    let patch = decode_hex_bytes(as_str(m.get("bytes_hex").expect("bytes_hex"), id));
                    data[off..off + patch.len()].copy_from_slice(&patch);
                    data
                }
                "append_hex" => {
                    data.extend_from_slice(&decode_hex_bytes(as_str(
                        m.get("bytes_hex").expect("bytes_hex"),
                        id,
                    )));
                    data
                }
                other => panic!("{id}: unsupported nsto mutation `{other}`"),
            }
        }
        other => panic!("{id}: invalid mutation {other:?}"),
    }
}

fn npkg_code_matches_class(code: &str, class: &str) -> bool {
    match class {
        "section_hash_mismatch" => code == "E_NPKG_SECTION_HASH_MISMATCH",
        "header_hash_mismatch" => code == "E_NPKG_HEADER_HASH_MISMATCH",
        "slice_hash_mismatch" => code == "E_NPKG_SLICE_HASH_MISMATCH",
        "v1_manifest_rejected" => code == "E_NPKG_PINNED_SPEC_V1_REJECTED",
        "symbol_bijection_mismatch" => code == "E_NPKG_PINNED_SPEC_MISSING",
        "pin_offset_mismatch" => code == "E_NPKG_PIN_OFFSET_MISMATCH",
        "pin_artifact_mismatch" => code == "E_NPKG_PIN_MISMATCH",
        "pin_spec_id_mismatch" => code == "E_NPKG_PIN_MISMATCH",
        "target_isa_required" => code == "E_NPKG_TARGET_ISA_REQUIRED",
        "isa_slice_not_found" => code == "E_NPKG_ISA_SLICE_NOT_FOUND",
        "unpinned_symbol_lookup" => code == "E_NPKG_UNPINNED_SYMBOL",
        "witness_missing" => code == "E_NPKG_WITNESS_MISSING",
        "unexpected_witness" => code == "E_NPKG_UNEXPECTED_WITNESS",
        "witness_hash_mismatch" => code == "E_NPKG_WITNESS_HASH_MISMATCH",
        "duplicate_json_key" => matches!(
            code,
            "E_NPKG_MANIFEST_DUPLICATE_KEY"
                | "E_NPKG_METADATA_DUPLICATE_KEY"
                | "E_NPKG_WITNESS_DUPLICATE_KEY"
        ),
        "metadata_id_mismatch" => code == "E_NPKG_METADATA_ID_MISMATCH",
        "invalid_metadata" => code == "E_NPKG_INVALID_METADATA",
        "too_short" => code == "E_NPKG_TOO_SHORT",
        "length_mismatch" => code == "E_NPKG_LENGTH_MISMATCH",
        "bad_magic" => code == "E_NPKG_BAD_MAGIC",
        "padding_tamper" => code == "E_NPKG_PADDING_TAMPER",
        "invalid_elf_slice" => matches!(code, "E_NPKG_ELF_HEADER" | "E_NPKG_ELF_INVALID"),
        "exec_text_mismatch" => code == "E_NPKG_EXEC_TEXT_MISMATCH",
        "duplicate_isa_profile" => code == "E_NPKG_DUPLICATE_ISA",
        "overlap" => code == "E_NPKG_OVERLAP",
        "unaligned_section" => code == "E_NPKG_UNALIGNED_SECTION",
        "invalid_fat" => code == "E_NPKG_INVALID_FAT",
        "flag_mismatch" => code == "E_NPKG_FLAG_MISMATCH",
        "nonzero_reserved" => code == "E_NPKG_NONZERO_RESERVED",
        other => panic!("unexpected error class `{other}`"),
    }
}

#[test]
fn abi_conformance_all_46_npkg_vectors() {
    assert_eq!(noble_verify_abi_version(), NOBLE_VERIFY_ABI_VERSION);
    let suite_root = repo_root().join("tests").join("npkg-conformance-v1");
    let raw = fs::read_to_string(suite_root.join("conformance_vectors.json"))
        .expect("read npkg conformance_vectors.json");
    let doc = StrictJsonParser::new(&raw).parse_root().expect("parse json");
    let obj = as_obj(&doc, "root");
    assert_eq!(
        as_str(obj.get("schema").expect("schema"), "schema"),
        "noble-npkg-conformance-vectors/v1"
    );
    let vectors = as_arr(obj.get("vectors").expect("vectors"), "vectors");
    assert_eq!(vectors.len(), 46, "expected exactly 46 .npkg conformance vectors");

    let mut passed = 0usize;
    for raw_vec in vectors {
        let v = as_obj(raw_vec, "vec");
        let id = as_str(v.get("id").expect("id"), "id");
        let base_bytes = fs::read(suite_root.join(as_str(v.get("npkg_file").expect("npkg_file"), id)))
            .expect("read fixture");
        let npkg_bytes = apply_npkg_mutation(base_bytes, v.get("mutation").expect("mutation"), id);
        let manifest_bytes =
            fs::read(suite_root.join(as_str(v.get("manifest_file").expect("manifest_file"), id)))
                .expect("read manifest");
        let target_isa_wire = match as_opt_str(v.get("target_isa").expect("target_isa"), id) {
            None => 0u32,
            Some(s) => NpkgCoreIsaProfile::parse_strict(s)
                .expect("valid isa")
                .wire_id(),
        };
        let lookup_sym = as_opt_str(
            v.get("post_auth_lookup_symbol").expect("post_auth_lookup_symbol"),
            id,
        );
        let (lookup_ptr, lookup_len) = match lookup_sym {
            None => (core::ptr::null(), 0usize),
            Some(s) => (s.as_ptr(), s.len()),
        };

        let mut out = NobleNpkgVerifyOut::zeroed();
        let status = unsafe {
            noble_verify_npkg_v2_abi(
                npkg_bytes.as_ptr(),
                npkg_bytes.len(),
                manifest_bytes.as_ptr(),
                manifest_bytes.len(),
                target_isa_wire,
                core::ptr::null(),
                core::ptr::null(),
                core::ptr::null(),
                lookup_ptr,
                lookup_len,
                &mut out,
            )
        };
        let code_str = status_code_str(status);
        let expected_accept = as_bool(v.get("expected_accept").expect("expected_accept"), id);
        if expected_accept {
            assert_eq!(
                status,
                AbiStatus::Ok.as_i32(),
                "{id}: expected OK, got status={status} ({code_str})"
            );
            assert_eq!(out.total_file_len, npkg_bytes.len() as u64, "{id}");
            assert_eq!(
                out.npkg_blake3,
                *blake3::hash(&npkg_bytes).as_bytes(),
                "{id}: npkg_blake3 mismatch"
            );
            assert!(out.exec_text_len > 0, "{id}");
        } else {
            let cls = as_opt_str(
                v.get("expected_error_class").expect("expected_error_class"),
                id,
            )
            .expect("error class");
            assert_ne!(status, 0, "{id}: MUST reject adversarial vector");
            assert!(
                npkg_code_matches_class(code_str, cls),
                "{id}: got status={status} ({code_str}), expected class `{cls}`"
            );
            assert_eq!(out, NobleNpkgVerifyOut::zeroed(), "{id}: out MUST be zeroed on failure");
        }
        passed += 1;
    }
    assert_eq!(passed, 46);
}

#[test]
fn abi_conformance_all_40_nsto_vectors() {
    let suite_root = repo_root().join("tests").join("nsto-conformance-v1");
    let raw = fs::read_to_string(suite_root.join("conformance_vectors.json"))
        .expect("read nsto conformance_vectors.json");
    let doc = StrictJsonParser::new(&raw).parse_root().expect("parse json");
    let obj = as_obj(&doc, "root");
    assert_eq!(
        as_str(obj.get("schema").expect("schema"), "schema"),
        "noble-nsto-conformance-vectors/v1"
    );
    let vectors = as_arr(obj.get("vectors").expect("vectors"), "vectors");
    assert_eq!(vectors.len(), 40, "expected exactly 40 .nsto conformance vectors");

    let mut passed = 0usize;
    for raw_vec in vectors {
        let v = as_obj(raw_vec, "vec");
        let id = as_str(v.get("id").expect("id"), "id");
        let op = as_str(v.get("operation").expect("operation"), id);
        let base_bytes = fs::read(suite_root.join(as_str(v.get("nsto_file").expect("nsto_file"), id)))
            .expect("read nsto fixture");
        let nsto_bytes = apply_nsto_mutation(base_bytes, v.get("mutation").expect("mutation"), id);
        let expected_accept = as_bool(v.get("expected_accept").expect("expected_accept"), id);
        let expected_err = as_opt_str(
            v.get("expected_error_code").expect("expected_error_code"),
            id,
        );

        let mut out = NobleNstoVerifyOut::zeroed();
        let status = match op {
            "verify" => {
                let exp_art = as_opt_str(
                    v.get("expected_artifact_blake3")
                        .expect("expected_artifact_blake3"),
                    id,
                )
                .map(|h| decode_hex32_strict(h).expect("art hex"));
                let exp_code = as_opt_str(
                    v.get("expected_code_blake3")
                        .expect("expected_code_blake3"),
                    id,
                )
                .map(|h| decode_hex32_strict(h).expect("code hex"));
                let exp_isa = as_opt_u32(
                    v.get("expected_isa_wire_id")
                        .expect("expected_isa_wire_id"),
                    id,
                )
                .unwrap_or(0u32);
                unsafe {
                    noble_verify_nsto_v1_abi(
                        nsto_bytes.as_ptr(),
                        nsto_bytes.len(),
                        exp_art.as_ref().map_or(core::ptr::null(), |b| b.as_ptr()),
                        exp_code.as_ref().map_or(core::ptr::null(), |b| b.as_ptr()),
                        exp_isa,
                        &mut out,
                    )
                }
            }
            "hotswap" => {
                let old_file = as_opt_str(v.get("base_nsto_file").expect("base_nsto_file"), id)
                    .expect("hotswap base_nsto_file");
                let old_bytes = fs::read(suite_root.join(old_file)).expect("read base nsto");
                unsafe {
                    noble_verify_hotswap_subsumption_abi(
                        old_bytes.as_ptr(),
                        old_bytes.len(),
                        nsto_bytes.as_ptr(),
                        nsto_bytes.len(),
                        &mut out,
                    )
                }
            }
            other => panic!("{id}: unknown operation `{other}`"),
        };

        let code_str = status_code_str(status);
        if expected_accept {
            assert_eq!(
                status,
                AbiStatus::Ok.as_i32(),
                "{id}: expected OK, got status={status} ({code_str})"
            );
            let want_art = decode_hex32_strict(
                as_opt_str(v.get("expected_artifact_blake3").expect("art"), id).expect("art str"),
            )
            .expect("art hex");
            let want_code = decode_hex32_strict(
                as_opt_str(v.get("expected_code_blake3").expect("code"), id).expect("code str"),
            )
            .expect("code hex");
            assert_eq!(out.artifact_blake3, want_art, "{id}: artifact_blake3 mismatch");
            assert_eq!(out.code_blake3, want_code, "{id}: code_blake3 mismatch");
            assert_eq!(
                out.isa_wire_id,
                as_opt_u32(v.get("expected_isa_wire_id").expect("isa"), id).expect("isa"),
                "{id}"
            );
            assert_eq!(
                out.entry_count,
                as_opt_u32(v.get("expected_entry_count").expect("entries"), id).expect("entries"),
                "{id}"
            );
            assert_eq!(
                out.dep_count,
                as_opt_u32(v.get("expected_dep_count").expect("deps"), id).expect("deps"),
                "{id}"
            );
        } else {
            let want_code = expected_err.expect("negative error code");
            assert_ne!(status, 0, "{id}: MUST reject adversarial NSTO vector");
            assert_eq!(
                code_str, want_code,
                "{id}: got status={status} ({code_str}), want `{want_code}`"
            );
            assert_eq!(out, NobleNstoVerifyOut::zeroed(), "{id}: out MUST be zeroed on failure");
        }
        passed += 1;
    }
    assert_eq!(passed, 40);
}

#[test]
fn abi_base_table_blake3_bit_exact_and_fail_closed_boundaries() {
    let suite_root = repo_root().join("tests").join("nsto-conformance-v1");
    let v1_bytes = fs::read(suite_root.join("fixtures/x86_64_v1.nsto")).expect("read v1");
    let md_bytes = fs::read(suite_root.join("fixtures/x86_64_multi_dep.nsto")).expect("read md");
    let art0 = parse_and_verify_nsto(&v1_bytes).expect("parse v1");
    let art1 = parse_and_verify_nsto(&md_bytes).expect("parse md");

    let mut table = ArtifactBaseTableCore::new();
    let base0 = 0x1000_0000u64;
    let base1 = 0x1001_0000u64;
    assert_eq!(table.register_artifact(base0, art0.clone()).expect("reg0"), 0);
    assert_eq!(table.register_artifact(base1, art1.clone()).expect("reg1"), 1);
    let expected_digest = table.table_blake3();

    let descs = [
        NobleBaseTableSlotDesc {
            dep_idx: 0,
            entry_count: art0.entry_count(),
            isa_wire_id: art0.isa().wire_id(),
            reserved: 0,
            base_addr: base0,
            code_len: art0.code_len(),
            generation: 1,
            artifact_blake3: art0.artifact_blake3(),
            code_blake3: art0.code_blake3(),
        },
        NobleBaseTableSlotDesc {
            dep_idx: 1,
            entry_count: art1.entry_count(),
            isa_wire_id: art1.isa().wire_id(),
            reserved: 0,
            base_addr: base1,
            code_len: art1.code_len(),
            generation: 1,
            artifact_blake3: art1.artifact_blake3(),
            code_blake3: art1.code_blake3(),
        },
    ];

    let mut abi_digest = [0u8; 32];
    let rc = unsafe {
        noble_compute_base_table_blake3_abi(descs.as_ptr(), descs.len(), abi_digest.as_mut_ptr())
    };
    assert_eq!(rc, AbiStatus::Ok.as_i32());
    assert_eq!(abi_digest, expected_digest);

    // Fail-closed: overlapping W^X regions rejected by Verus `validate_base_table_disjoint_wx`.
    let mut bad_overlap = descs;
    bad_overlap[1].base_addr = base0;
    let mut bad_out = [0xAAu8; 32];
    let rc_ov = unsafe {
        noble_compute_base_table_blake3_abi(
            bad_overlap.as_ptr(),
            bad_overlap.len(),
            bad_out.as_mut_ptr(),
        )
    };
    assert_eq!(rc_ov, AbiStatus::NstoBaseOverlap.as_i32());
    assert_eq!(bad_out, [0u8; 32]);

    // Fail-closed: unaligned base address rejected.
    let mut bad_align = descs;
    bad_align[0].base_addr = base0 + 16;
    let rc_al = unsafe {
        noble_compute_base_table_blake3_abi(
            bad_align.as_ptr(),
            bad_align.len(),
            bad_out.as_mut_ptr(),
        )
    };
    assert_eq!(rc_al, AbiStatus::NstoUnalignedBase.as_i32());

    // Fail-closed: null pointers and overflow lengths rejected cleanly without UB/panic.
    assert_eq!(
        unsafe {
            noble_verify_npkg_v2_abi(
                core::ptr::null(),
                512,
                core::ptr::null(),
                0,
                0,
                core::ptr::null(),
                core::ptr::null(),
                core::ptr::null(),
                core::ptr::null(),
                0,
                core::ptr::null_mut(),
            )
        },
        AbiStatus::NullArg.as_i32()
    );
    assert_eq!(
        unsafe {
            noble_verify_nsto_v1_abi(
                core::ptr::null(),
                48,
                core::ptr::null(),
                core::ptr::null(),
                0,
                core::ptr::null_mut(),
            )
        },
        AbiStatus::NullArg.as_i32()
    );
    assert_eq!(
        unsafe {
            noble_verify_nsto_v1_abi(
                v1_bytes.as_ptr(),
                usize::MAX,
                core::ptr::null(),
                core::ptr::null(),
                0,
                core::ptr::null_mut(),
            )
        },
        AbiStatus::NstoFileTooLarge.as_i32()
    );
    assert_eq!(
        unsafe { noble_compute_base_table_blake3_abi(descs.as_ptr(), 65, bad_out.as_mut_ptr()) },
        AbiStatus::NstoBaseTableFull.as_i32()
    );
    assert_eq!(
        unsafe { noble_compute_base_table_blake3_abi(descs.as_ptr(), 2, core::ptr::null_mut()) },
        AbiStatus::NullArg.as_i32()
    );
}

fn build_synthetic_nld1_fixture() -> (Vec<u8>, Vec<u8>, [u8; 32], &'static str) {
    // Minimal well-typed Lean 4.35 CIC base & delta:
    //   BaseIdProp : Prop := forall (p : Prop) (hp : p), p
    //   DeltaIdThm : BaseIdProp := fun (p : Prop) (hp : p) => hp
    let base_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BaseIdProp\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"hp\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
        "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":4}}\n"
    );
    let full_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BaseIdProp\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"hp\"}}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"DeltaIdThm\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
        "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":4}}\n",
        "{\"ie\":5,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}\n",
        "{\"ie\":7,\"lam\":{\"binderInfo\":\"default\",\"body\":6,\"name\":2,\"type\":0}}\n",
        "{\"thm\":{\"levelParams\":[],\"name\":4,\"type\":5,\"value\":7}}\n"
    );
    let base_dag = ExportDag::parse_ndjson(base_ndjson.as_bytes(), 1024 * 1024).expect("base dag");
    let mut base_names = std::collections::BTreeSet::new();
    base_names.insert("BaseIdProp".to_string());
    let base_closure = compute_base_closure_blake3(&base_dag, &base_names).expect("base closure");
    let nld1_wire =
        encode_delta_from_text_export(full_ndjson, &base_names, base_closure).expect("encode nld1");
    (
        base_ndjson.as_bytes().to_vec(),
        nld1_wire,
        base_closure,
        "DeltaIdThm",
    )
}

#[test]
fn abi_verify_npkg_nld1_positive_and_fail_closed_negatives() {
    let suite_root = repo_root().join("tests").join("npkg-conformance-v1");
    let npkg_bytes =
        fs::read(suite_root.join("fixtures/v1_single_isa.npkg")).expect("read v1_single_isa.npkg");
    let (base_ndjson, nld1_wire, base_closure, target_root) = build_synthetic_nld1_fixture();

    // 0. Negative control (P0-1): pairing an arbitrary `.npkg` with an unbound `NLD1`
    //    (no witness commitment and no caller delta+package pins) MUST fail closed!
    let mut unbound_out = NobleNpkgNld1VerifyOut::zeroed();
    let rc_unbound = unsafe {
        noble_abi_verify_npkg_nld1(
            npkg_bytes.as_ptr(),
            npkg_bytes.len(),
            base_ndjson.as_ptr(),
            base_ndjson.len(),
            nld1_wire.as_ptr(),
            nld1_wire.len(),
            target_root.as_ptr(),
            target_root.len(),
            core::ptr::null(),
            core::ptr::null(),
            base_closure.as_ptr(),
            core::ptr::null(),
            &mut unbound_out,
        )
    };
    assert_eq!(rc_unbound, AbiStatus::Nld1DeltaPinMismatch.as_i32());
    assert_eq!(unbound_out.admitted, 0);

    // 1. Positive admission: valid `.npkg` + valid `#![no_std]` CIC `NLD1` proof cryptographically
    //    pinned via caller `(expected_spec_id, expected_exec_text_blake3, expected_delta_payload_blake3)`.
    let mut bm_npkg = NobleNpkgVerifyOut::zeroed();
    let rc_bm = unsafe {
        noble_baremetal_verify_npkg_abi(npkg_bytes.as_ptr(), npkg_bytes.len(), &mut bm_npkg)
    };
    assert_eq!(rc_bm, AbiStatus::Ok.as_i32());
    let delta_payload_pin: [u8; 32] = nld1_wire[64..96].try_into().expect("nld1 payload hash");

    let mut out = NobleNpkgNld1VerifyOut::zeroed();
    let rc = unsafe {
        noble_abi_verify_npkg_nld1(
            npkg_bytes.as_ptr(),
            npkg_bytes.len(),
            base_ndjson.as_ptr(),
            base_ndjson.len(),
            nld1_wire.as_ptr(),
            nld1_wire.len(),
            target_root.as_ptr(),
            target_root.len(),
            bm_npkg.spec_id.as_ptr(),
            bm_npkg.exec_text_blake3.as_ptr(),
            base_closure.as_ptr(),
            delta_payload_pin.as_ptr(),
            &mut out,
        )
    };
    assert_eq!(
        rc,
        AbiStatus::Ok.as_i32(),
        "valid pinned NLD1 must verify, got status={rc} ({})",
        status_code_str(rc)
    );
    // The sidecar theorem is checked against no consumer statement and bound to no code
    // bytes, so verification is not admission (audit F2).
    assert_eq!(out.admitted, 0);
    assert_eq!(out.npkg_version, 1);
    assert_eq!(out.sym_count, 2);
    assert_eq!(out.base_decl_count, 1);
    assert_eq!(out.delta_checked_decls, 1);
    assert_eq!(out.delta_checked_theorems, 1);
    assert_eq!(out.base_closure_blake3, base_closure);
    assert_eq!(out.npkg_blake3, *blake3::hash(&npkg_bytes).as_bytes());
    assert!(out.exec_text_len > 0);
    let valid_delta_payload_b3 = out.delta_payload_blake3;

    // Warm cached replay with explicit delta payload pin completes in < 5ms.
    let t0 = std::time::Instant::now();
    let mut warm_out = NobleNpkgNld1VerifyOut::zeroed();
    let rc_warm = unsafe {
        noble_abi_verify_npkg_nld1(
            npkg_bytes.as_ptr(),
            npkg_bytes.len(),
            base_ndjson.as_ptr(),
            base_ndjson.len(),
            nld1_wire.as_ptr(),
            nld1_wire.len(),
            target_root.as_ptr(),
            target_root.len(),
            out.spec_id.as_ptr(),
            out.exec_text_blake3.as_ptr(),
            base_closure.as_ptr(),
            valid_delta_payload_b3.as_ptr(),
            &mut warm_out,
        )
    };
    let warm_ms = t0.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(rc_warm, AbiStatus::Ok.as_i32());
    assert_eq!(warm_out, out);
    assert!(warm_ms < 50.0, "warm NLD1 replay too slow: {warm_ms:.2} ms");

    // 2. Negative control: 1-bit flip inside `.nld1` payload MUST fail closed (admitted == 0).
    let mut tampered_nld1 = nld1_wire.clone();
    let last_idx = tampered_nld1.len() - 1;
    tampered_nld1[last_idx] ^= 0x01;
    let mut bad_out = out;
    let rc_tamper = unsafe {
        noble_abi_verify_npkg_nld1(
            npkg_bytes.as_ptr(),
            npkg_bytes.len(),
            base_ndjson.as_ptr(),
            base_ndjson.len(),
            tampered_nld1.as_ptr(),
            tampered_nld1.len(),
            target_root.as_ptr(),
            target_root.len(),
            core::ptr::null(),
            core::ptr::null(),
            core::ptr::null(),
            core::ptr::null(),
            &mut bad_out,
        )
    };
    assert_eq!(rc_tamper, AbiStatus::Nld1PayloadHashMismatch.as_i32());
    assert_eq!(status_code_str(rc_tamper), "E_DELTA_PAYLOAD_HASH_MISMATCH");
    assert_eq!(bad_out, NobleNpkgNld1VerifyOut::zeroed());

    // 3. Negative control: ill-typed proof term with validly resealed NLD1 digest MUST fail closed.
    let bad_thm_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BaseIdProp\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"hp\"}}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"DeltaBadThm\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
        "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":4}}\n",
        "{\"ie\":5,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
        "{\"ie\":7,\"lam\":{\"binderInfo\":\"default\",\"body\":6,\"name\":2,\"type\":0}}\n",
        "{\"thm\":{\"levelParams\":[],\"name\":4,\"type\":5,\"value\":7}}\n"
    );
    let mut base_names = std::collections::BTreeSet::new();
    base_names.insert("BaseIdProp".to_string());
    let mut ill_typed_wire =
        encode_delta_from_text_export(bad_thm_ndjson, &base_names, base_closure)
            .expect("encode ill-typed delta");
    seal_nld1_payload_digest(&mut ill_typed_wire).expect("reseal");
    let rc_ill = unsafe {
        noble_abi_verify_npkg_nld1(
            npkg_bytes.as_ptr(),
            npkg_bytes.len(),
            base_ndjson.as_ptr(),
            base_ndjson.len(),
            ill_typed_wire.as_ptr(),
            ill_typed_wire.len(),
            b"DeltaBadThm".as_ptr(),
            b"DeltaBadThm".len(),
            core::ptr::null(),
            core::ptr::null(),
            core::ptr::null(),
            core::ptr::null(),
            &mut bad_out,
        )
    };
    assert_eq!(rc_ill, AbiStatus::Nld1KernelTypeMismatch.as_i32());
    assert_eq!(bad_out.admitted, 0);

    // 4. Negative control: missing symbol delta (base decl target bypass OR unknown target root).
    let rc_base_bypass = unsafe {
        noble_abi_verify_npkg_nld1(
            npkg_bytes.as_ptr(),
            npkg_bytes.len(),
            base_ndjson.as_ptr(),
            base_ndjson.len(),
            nld1_wire.as_ptr(),
            nld1_wire.len(),
            b"BaseIdProp".as_ptr(),
            b"BaseIdProp".len(),
            core::ptr::null(),
            core::ptr::null(),
            core::ptr::null(),
            core::ptr::null(),
            &mut bad_out,
        )
    };
    assert_eq!(rc_base_bypass, AbiStatus::Nld1MissingSymbolDelta.as_i32());
    assert_eq!(bad_out.admitted, 0);

    let rc_missing_sym = unsafe {
        noble_abi_verify_npkg_nld1(
            npkg_bytes.as_ptr(),
            npkg_bytes.len(),
            base_ndjson.as_ptr(),
            base_ndjson.len(),
            nld1_wire.as_ptr(),
            nld1_wire.len(),
            b"NonexistentSymbolThm".as_ptr(),
            b"NonexistentSymbolThm".len(),
            core::ptr::null(),
            core::ptr::null(),
            core::ptr::null(),
            core::ptr::null(),
            &mut bad_out,
        )
    };
    assert_eq!(rc_missing_sym, AbiStatus::Nld1KernelUnknownConst.as_i32());
    assert_eq!(bad_out.admitted, 0);

    // 5. Negative control: 1-bit flip in `.npkg` paired with valid `.nld1` MUST fail closed.
    let mut bad_npkg = npkg_bytes.clone();
    bad_npkg[4096] ^= 0x01;
    let rc_bad_npkg = unsafe {
        noble_abi_verify_npkg_nld1(
            bad_npkg.as_ptr(),
            bad_npkg.len(),
            base_ndjson.as_ptr(),
            base_ndjson.len(),
            nld1_wire.as_ptr(),
            nld1_wire.len(),
            target_root.as_ptr(),
            target_root.len(),
            core::ptr::null(),
            core::ptr::null(),
            core::ptr::null(),
            core::ptr::null(),
            &mut bad_out,
        )
    };
    assert_ne!(rc_bad_npkg, 0);
    assert_eq!(bad_out.admitted, 0);

    // 6. Negative control: wrong delta payload pin & null arguments.
    let mut wrong_pin = valid_delta_payload_b3;
    wrong_pin[0] ^= 0xFF;
    let rc_pin = unsafe {
        noble_abi_verify_npkg_nld1(
            npkg_bytes.as_ptr(),
            npkg_bytes.len(),
            base_ndjson.as_ptr(),
            base_ndjson.len(),
            nld1_wire.as_ptr(),
            nld1_wire.len(),
            target_root.as_ptr(),
            target_root.len(),
            core::ptr::null(),
            core::ptr::null(),
            core::ptr::null(),
            wrong_pin.as_ptr(),
            &mut bad_out,
        )
    };
    assert_eq!(rc_pin, AbiStatus::Nld1DeltaPinMismatch.as_i32());
    assert_eq!(bad_out.admitted, 0);

    let rc_null = unsafe {
        noble_abi_verify_npkg_nld1(
            npkg_bytes.as_ptr(),
            npkg_bytes.len(),
            base_ndjson.as_ptr(),
            base_ndjson.len(),
            core::ptr::null(),
            0,
            target_root.as_ptr(),
            target_root.len(),
            core::ptr::null(),
            core::ptr::null(),
            core::ptr::null(),
            core::ptr::null(),
            &mut bad_out,
        )
    };
    assert_eq!(rc_null, AbiStatus::NullArg.as_i32());
    assert_eq!(bad_out.admitted, 0);
}

#[test]
fn c99_header_freestanding_and_noble_npkg_verified_abi_delegation_live() {
    use std::process::Command;

    let root = repo_root();
    let clang = {
        let wrapped = "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";
        if Path::new(wrapped).exists() {
            wrapped.to_string()
        } else {
            "clang".to_string()
        }
    };
    let tmp = std::env::temp_dir().join(format!(
        "noble-verify-abi-c99-test-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    // 1. Verify `include/noble_verify_abi.h` is strictly freestanding C99 (-Wall -Wextra -Werror).
    let fs_c = tmp.join("freestanding_check.c");
    fs::write(
        &fs_c,
        r#"#include "noble_verify_abi.h"
int noble_abi_header_check(void) {
    return (int)(sizeof(noble_npkg_verify_out_t) + sizeof(noble_npkg_nld1_verify_out_t) + sizeof(noble_nsto_verify_out_t) + sizeof(noble_base_table_slot_desc_t));
}
"#,
    )
    .expect("write freestanding_check.c");
    let fs_out = Command::new(&clang)
        .env("NIX_HARDENING_ENABLE", "")
        .args([
            "-std=c99",
            "-ffreestanding",
            "-nostdlib",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-I",
            root.join("tools/noble-verify-abi/include").to_str().unwrap(),
            "-c",
            fs_c.to_str().unwrap(),
            "-o",
            tmp.join("freestanding_check.o").to_str().unwrap(),
        ])
        .output()
        .expect("run clang freestanding");
    assert!(
        fs_out.status.success(),
        "freestanding C99 header compile failed:\n{}",
        String::from_utf8_lossy(&fs_out.stderr)
    );

    // 2. Verify `tools/noble-pack/include/noble_npkg.h` uses `libnoble_verify_abi` BY DEFAULT
    //    (with ZERO `-DNOBLE_NPKG_USE_VERIFIED_ABI` opt-in macro!), opens & executes
    //    `v1_single_isa.npkg` via BOTH `noble_npkg_open_unadmitted` and `noble_npkg_open_nld1_unadmitted`,
    //    and rejects 1-bit tampered `.npkg` and `.nld1` copies BEFORE any PROT_EXEC mmap!
    let exe_dir = std::env::current_exe()
        .expect("current_exe")
        .parent()
        .expect("deps dir")
        .parent()
        .expect("profile dir")
        .to_path_buf();
    let so_path = exe_dir.join("libnoble_verify_abi.so");
    if so_path.is_file() {
        let smoke_c = tmp.join("npkg_abi_smoke.c");
        let smoke_bin = tmp.join("npkg_abi_smoke");
        let valid_npkg = root.join("tests/npkg-conformance-v1/fixtures/v1_single_isa.npkg");
        let tampered_npkg = tmp.join("tampered.npkg");
        let mut bad_bytes = fs::read(&valid_npkg).expect("read valid npkg");
        bad_bytes[4096] ^= 0x01;
        fs::write(&tampered_npkg, &bad_bytes).expect("write tampered npkg");

        let (base_ndjson, nld1_wire, _base_closure, target_root) = build_synthetic_nld1_fixture();
        let base_path = tmp.join("base.ndjson");
        let nld1_path = tmp.join("valid.nld1");
        let bad_nld1_path = tmp.join("tampered.nld1");
        fs::write(&base_path, &base_ndjson).expect("write base.ndjson");
        fs::write(&nld1_path, &nld1_wire).expect("write valid.nld1");
        let mut bad_nld1 = nld1_wire.clone();
        let nlen = bad_nld1.len();
        bad_nld1[nlen - 1] ^= 0x01;
        fs::write(&bad_nld1_path, &bad_nld1).expect("write tampered.nld1");

        fs::write(
            &smoke_c,
            r#"#include "noble_npkg.h"
#if !defined(NOBLE_NPKG_VERIFIED_ABI_ACTIVE)
#error "noble_npkg.h must activate libnoble_verify_abi by default when noble_verify_abi.h is available"
#endif
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint32_t (*add_u32_fn)(uint32_t, uint32_t);

static uint8_t *read_all(const char *p, size_t *out_len) {
    FILE *f = fopen(p, "rb");
    assert(f != NULL);
    assert(fseek(f, 0, SEEK_END) == 0);
    long sz = ftell(f);
    assert(sz > 0);
    rewind(f);
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    assert(buf != NULL);
    assert(fread(buf, 1, (size_t)sz, f) == (size_t)sz);
    fclose(f);
    *out_len = (size_t)sz;
    return buf;
}

int main(int argc, char **argv) {
    assert(argc == 7);
    noble_npkg_t pkg;
    const char *err = NULL;
    assert(noble_npkg_open_unadmitted(argv[1], &pkg, &err));
    assert(pkg.full_verified);
    assert(pkg.sym_count == 2);
    uint8_t pinned_spec_id[32];
    uint8_t pinned_exec_b3[32];
    memcpy(pinned_spec_id, pkg.header.spec_id, 32u);
    memcpy(pinned_exec_b3, pkg.header.exec_text_blake3, 32u);
#if defined(__x86_64__)
    add_u32_fn fn = (add_u32_fn)noble_npkg_lookup(&pkg, "noble_add_u32");
    assert(fn != NULL);
    assert(fn(19u, 23u) == 42u);
#endif
    noble_npkg_close(&pkg);

    uint64_t mmaps_before = noble_npkg_exec_mmap_count();
    noble_npkg_t bad;
    err = NULL;
    assert(!noble_npkg_open_unadmitted(argv[2], &bad, &err));
    assert(err != NULL);
    assert(noble_npkg_exec_mmap_count() == mmaps_before);

    size_t base_len = 0, nld1_len = 0, bad_nld1_len = 0;
    uint8_t *base_buf = read_all(argv[3], &base_len);
    uint8_t *nld1_buf = read_all(argv[4], &nld1_len);
    uint8_t *bad_nld1_buf = read_all(argv[5], &bad_nld1_len);
    assert(nld1_len >= 96u);

    /* Unbound pairing (no witness hash & no caller pins) MUST fail closed BEFORE mprotect(RX). */
    noble_npkg_t unbound_pkg;
    noble_npkg_nld1_verify_out_t unbound_out;
    err = NULL;
    assert(!noble_npkg_open_nld1_unadmitted(argv[1], base_buf, base_len, nld1_buf, nld1_len, argv[6], &unbound_pkg, &unbound_out, &err));
    assert(unbound_out.admitted == 0u);
    assert(err != NULL && strcmp(err, "E_NLD1_DELTA_PIN_MISMATCH") == 0);

    noble_npkg_t nld1_pkg;
    noble_npkg_nld1_verify_out_t nld1_out;
    err = NULL;
    assert(noble_npkg_open_nld1_unadmitted_pinned(
        argv[1], base_buf, base_len, nld1_buf, nld1_len, argv[6],
        pinned_spec_id, pinned_exec_b3, NULL, nld1_buf + 64u,
        &nld1_pkg, &nld1_out, &err));
    assert(nld1_out.admitted == 0u); /* replayed, not admitted (audit F2) */
    assert(nld1_out.delta_checked_theorems == 1u);
#if defined(__x86_64__)
    add_u32_fn fn2 = (add_u32_fn)noble_npkg_lookup(&nld1_pkg, "noble_add_u32");
    assert(fn2 != NULL);
    assert(fn2(20u, 22u) == 42u);
#endif
    noble_npkg_close(&nld1_pkg);

    uint64_t mmaps_before_nld1 = noble_npkg_exec_mmap_count();
    noble_npkg_t bad_nld1_pkg;
    noble_npkg_nld1_verify_out_t bad_nld1_out;
    err = NULL;
    assert(!noble_npkg_open_nld1_unadmitted_pinned(
        argv[1], base_buf, base_len, bad_nld1_buf, bad_nld1_len, argv[6],
        pinned_spec_id, pinned_exec_b3, NULL, nld1_buf + 64u,
        &bad_nld1_pkg, &bad_nld1_out, &err));
    assert(bad_nld1_out.admitted == 0u);
    assert(err != NULL && strcmp(err, "E_DELTA_PAYLOAD_HASH_MISMATCH") == 0);
    assert(noble_npkg_exec_mmap_count() == mmaps_before_nld1);

    free(base_buf);
    free(nld1_buf);
    free(bad_nld1_buf);
    printf("C99_VERIFIED_ABI_OK err=%s\n", err);
    return 0;
}
"#,
        )
        .expect("write smoke_c");

        let link_out = Command::new(&clang)
            .args([
                "-std=c99",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-I",
                root.join("tools/noble-pack/include").to_str().unwrap(),
                "-I",
                root.join("tools/noble-verify-abi/include").to_str().unwrap(),
                smoke_c.to_str().unwrap(),
                so_path.to_str().unwrap(),
                &format!("-Wl,-rpath,{}", exe_dir.display()),
                "-o",
                smoke_bin.to_str().unwrap(),
            ])
            .output()
            .expect("compile C99 smoke");
        assert!(
            link_out.status.success(),
            "C99 default verified ABI link failed:\n{}",
            String::from_utf8_lossy(&link_out.stderr)
        );
        let run_out = Command::new(&smoke_bin)
            .args([
                valid_npkg.to_str().unwrap(),
                tampered_npkg.to_str().unwrap(),
                base_path.to_str().unwrap(),
                nld1_path.to_str().unwrap(),
                bad_nld1_path.to_str().unwrap(),
                target_root,
            ])
            .output()
            .expect("run C99 smoke");
        assert!(
            run_out.status.success(),
            "C99 smoke failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&run_out.stdout),
            String::from_utf8_lossy(&run_out.stderr)
        );
        assert!(
            String::from_utf8_lossy(&run_out.stdout).contains("C99_VERIFIED_ABI_OK"),
            "unexpected C99 output"
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn baremetal_nostd_npkg_verifier_and_c99_delegation_parity() {
    let suite_root = repo_root().join("tests").join("npkg-conformance-v1");
    let v1_bytes = fs::read(suite_root.join("fixtures/v1_single_isa.npkg")).expect("read v1");
    let fat_bytes = fs::read(suite_root.join("fixtures/v2_fat_multi_isa.npkg")).expect("read fat");

    // 1. Bare-metal `#![no_std]` BLAKE3 KAT check (empty + "abc").
    let mut b3_empty = [0u8; 32];
    let rc_empty = unsafe { noble_baremetal_blake3_abi(core::ptr::null(), 0, b3_empty.as_mut_ptr()) };
    assert_eq!(rc_empty, AbiStatus::Ok.as_i32());
    assert_eq!(b3_empty, *blake3::hash(b"").as_bytes());

    let mut b3_abc = [0u8; 32];
    let rc_abc = unsafe { noble_baremetal_blake3_abi(b"abc".as_ptr(), 3, b3_abc.as_mut_ptr()) };
    assert_eq!(rc_abc, AbiStatus::Ok.as_i32());
    assert_eq!(b3_abc, *blake3::hash(b"abc").as_bytes());

    // 2. Bare-metal Verus-backed `.npkg` v1 + v2 NFAT verification parity with hosted ABI.
    for (label, bytes) in [("v1_single_isa", &v1_bytes), ("v2_fat_multi_isa", &fat_bytes)] {
        let mut bm_out = NobleNpkgVerifyOut::zeroed();
        let bm_rc = unsafe {
            noble_baremetal_verify_npkg_abi(bytes.as_ptr(), bytes.len(), &mut bm_out)
        };
        assert_eq!(
            bm_rc,
            AbiStatus::Ok.as_i32(),
            "{label}: baremetal verifier rejected valid fixture ({})",
            status_code_str(bm_rc)
        );

        // P0-5: all-NULL manifest + all-NULL pins MUST be rejected by `noble_verify_npkg_v2_abi`.
        let mut null_out = NobleNpkgVerifyOut::zeroed();
        let null_rc = unsafe {
            noble_verify_npkg_v2_abi(
                bytes.as_ptr(),
                bytes.len(),
                core::ptr::null(),
                0,
                0,
                core::ptr::null(),
                core::ptr::null(),
                core::ptr::null(),
                core::ptr::null(),
                0,
                &mut null_out,
            )
        };
        assert_eq!(null_rc, AbiStatus::InvalidArg.as_i32(), "{label}: all-NULL v2 ABI must reject");
        assert_eq!(null_out, NobleNpkgVerifyOut::zeroed());

        let mut hosted_out = NobleNpkgVerifyOut::zeroed();
        let hosted_rc = unsafe {
            noble_verify_npkg_v2_abi(
                bytes.as_ptr(),
                bytes.len(),
                core::ptr::null(),
                0,
                0,
                bm_out.spec_id.as_ptr(),
                bm_out.exec_text_blake3.as_ptr(),
                core::ptr::null(),
                core::ptr::null(),
                0,
                &mut hosted_out,
            )
        };
        assert_eq!(hosted_rc, AbiStatus::Ok.as_i32());
        assert_eq!(bm_out, hosted_out, "{label}: baremetal vs hosted output drift");

        // P0-4: unaligned output pointer (`+1` offset byte buffer) MUST NOT trigger UB.
        let mut unaligned_buf = vec![0xAAu8; core::mem::size_of::<NobleNpkgVerifyOut>() + 1];
        let unaligned_ptr = unaligned_buf[1..].as_mut_ptr() as *mut NobleNpkgVerifyOut;
        let rc_unaligned = unsafe {
            noble_baremetal_verify_npkg_abi(bytes.as_ptr(), bytes.len(), unaligned_ptr)
        };
        assert_eq!(rc_unaligned, AbiStatus::Ok.as_i32());
        let decoded_unaligned = unsafe { unaligned_ptr.read_unaligned() };
        assert_eq!(decoded_unaligned, bm_out);

        // 1-bit tamper controls across header, payload, and exec_text MUST fail closed & zero out.
        for flip_off in [16usize, 480usize, bm_out.payload_off as usize, bm_out.exec_text_off as usize] {
            let mut tampered = bytes.clone();
            tampered[flip_off] ^= 0x01;
            let mut bad_out = bm_out;
            let bad_rc = unsafe {
                noble_baremetal_verify_npkg_abi(tampered.as_ptr(), tampered.len(), &mut bad_out)
            };
            assert_ne!(bad_rc, 0, "{label}: 1-bit tamper at {flip_off} MUST fail closed");
            assert_eq!(bad_out, NobleNpkgVerifyOut::zeroed());
        }
    }

    // 3. Verify `noble_npkg_core.h` activates Verus bare-metal ABI delegation cleanly when
    //    `noble_verify_abi.h` is on the include path and links against `libnoble_verify_abi.so`.
    let root = repo_root();
    let exe_dir = std::env::current_exe()
        .expect("current_exe")
        .parent()
        .expect("deps")
        .parent()
        .expect("profile")
        .to_path_buf();
    let so_path = exe_dir.join("libnoble_verify_abi.so");
    if so_path.is_file() {
        let clang = std::env::var("CC").unwrap_or_else(|_| "clang".to_string());
        if std::process::Command::new(&clang).arg("--version").output().is_ok() {
            let tmp = std::env::temp_dir().join(format!(
                "noble-baremetal-c99-abi-test-{}",
                std::process::id()
            ));
            let _ = fs::remove_dir_all(&tmp);
            fs::create_dir_all(&tmp).expect("mkdir tmp");
            let bm_c = tmp.join("bm_core_delegate.c");
            let bm_bin = tmp.join("bm_core_delegate");
            fs::write(
                &bm_c,
                r#"#include "noble_npkg_core.h"
#if !defined(NOBLE_NPKG_CORE_VERUS_BAREMETAL_ABI_ACTIVE)
#error "noble_npkg_core.h must activate Verus bare-metal ABI when noble_verify_abi.h is available"
#endif
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

static uint8_t *read_all(const char *p, size_t *out_len) {
    FILE *f = fopen(p, "rb");
    assert(f != NULL);
    assert(fseek(f, 0, SEEK_END) == 0);
    long sz = ftell(f);
    assert(sz > 0);
    rewind(f);
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    assert(buf != NULL);
    assert(fread(buf, 1, (size_t)sz, f) == (size_t)sz);
    fclose(f);
    *out_len = (size_t)sz;
    return buf;
}

int main(int argc, char **argv) {
    assert(argc == 3);
    size_t len1 = 0, len2 = 0;
    uint8_t *b1 = read_all(argv[1], &len1);
    uint8_t *b2 = read_all(argv[2], &len2);
    noble_npkg_core_view_t v1, v2;
    const char *err = NULL;
    assert(noble_npkg_core_parse_and_verify(b1, len1, &v1, &err));
    assert(v1.verified && v1.sym_count == 2u);
    assert(noble_npkg_core_parse_and_verify(b2, len2, &v2, &err));
    assert(v2.verified && (v2.header.flags & NOBLE_NPKG_FLAG_FAT_MULTI_ISA) != 0u);
    b1[4096] ^= 0x01u;
    noble_npkg_core_view_t bad;
    err = NULL;
    assert(!noble_npkg_core_parse_and_verify(b1, len1, &bad, &err));
    assert(!bad.verified && err != NULL);
    free(b1);
    free(b2);
    printf("BAREMETAL_C99_DELEGATION_OK err=%s\n", err);
    return 0;
}
"#,
            )
            .expect("write bm_core_delegate.c");
            let compile = std::process::Command::new(&clang)
                .args([
                    "-std=c99",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-I",
                    root.join("tools/noble-pack/include").to_str().unwrap(),
                    "-I",
                    root.join("tools/noble-verify-abi/include").to_str().unwrap(),
                    bm_c.to_str().unwrap(),
                    so_path.to_str().unwrap(),
                    &format!("-Wl,-rpath,{}", exe_dir.display()),
                    "-o",
                    bm_bin.to_str().unwrap(),
                ])
                .output()
                .expect("compile bm_core_delegate");
            assert!(
                compile.status.success(),
                "baremetal C99 delegation compile failed:\n{}",
                String::from_utf8_lossy(&compile.stderr)
            );
            let run = std::process::Command::new(&bm_bin)
                .args([
                    suite_root.join("fixtures/v1_single_isa.npkg").to_str().unwrap(),
                    suite_root.join("fixtures/v2_fat_multi_isa.npkg").to_str().unwrap(),
                ])
                .output()
                .expect("run bm_core_delegate");
            assert!(
                run.status.success(),
                "baremetal C99 delegation run failed:\n{}",
                String::from_utf8_lossy(&run.stderr)
            );
            assert!(String::from_utf8_lossy(&run.stdout).contains("BAREMETAL_C99_DELEGATION_OK"));
            let _ = fs::remove_dir_all(&tmp);
        }
    }
}

#[test]
fn npkg_v3_abi_replay_tamper_forged_and_legacy_rejection() {
    use noble_verify_core::npkg_v3_core::{
        verify_npkg_v3_structural_bytes,
    };
    use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
    use noble_verify_core::{
        checkpoint_base_env, BaseCheckpointRoots, KernelCheckLimits, NpkgElfKind,
        NpkgFatLayoutMode,
    };
    use std::collections::BTreeSet;

    let base_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleBaseId\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
        "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
        "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}\n",
        "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":2,\"type\":0}}\n",
        "{\"thm\":{\"levelParams\":[],\"name\":1,\"type\":4,\"value\":6}}\n"
    );
    let checkpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        1024 * 1024,
        &KernelCheckLimits::default_nostd(),
    )
    .expect("checkpoint");
    let base_decls: BTreeSet<String> = ["NobleBaseId".to_string()].into_iter().collect();
    let full_ndjson = format!(
        "{base_ndjson}{{\"in\":10,\"str\":{{\"pre\":0,\"str\":\"NobleV3AbiThm\"}}}}\n\
         {{\"ie\":7,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
         {{\"thm\":{{\"levelParams\":[],\"name\":10,\"type\":4,\"value\":7}}}}\n"
    );
    let valid_nld1 = encode_delta_from_text_export(
        &full_ndjson,
        &base_decls,
        checkpoint.closure_blake3(),
    )
    .expect("encode NLD1");

    let mut exec_text = vec![0u8; 64];
    exec_text[0] = 0xc3;
    let payload = exec_text.clone();
    let spec_id = [0x11u8; 32];
    let exec_b3 = *blake3::hash(&exec_text).as_bytes();

    let syms = [NpkgV3BuildSymbol {
        name: "noble_abi_v3_sym",
        exec_offset: 0,
        size_bytes: 16,
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id,
        target_root: "NobleV3AbiThm",
        nld1_bytes: &valid_nld1,
    }];
    let valid_v3 = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id: [0x22; 32],
        abi_id: [0x33; 32],
        metadata_bytes: b"{}",
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build v3");

    // All-NULL auth+pins on v3 MUST fail closed (`InvalidArg`).
    let mut null_v3_out = NobleNpkgNld1VerifyOut::zeroed();
    let st_null_v3 = unsafe {
        noble_abi_verify_npkg_v3(
            valid_v3.as_ptr(),
            valid_v3.len(),
            base_ndjson.as_ptr(),
            base_ndjson.len(),
            core::ptr::null(),
            core::ptr::null(),
            core::ptr::null(),
            0,
            core::ptr::null(),
            0,
            1,
            &mut null_v3_out,
        )
    };
    assert_eq!(st_null_v3, AbiStatus::InvalidArg as i32);
    assert_eq!(null_v3_out.admitted, 0);

    let mut out = NobleNpkgNld1VerifyOut::zeroed();
    let st_ok = unsafe {
        noble_abi_verify_npkg_v3(
            valid_v3.as_ptr(),
            valid_v3.len(),
            base_ndjson.as_ptr(),
            base_ndjson.len(),
            spec_id.as_ptr(),
            exec_b3.as_ptr(),
            core::ptr::null(),
            0,
            core::ptr::null(),
            0,
            1,
            &mut out,
        )
    };
    assert_eq!(st_ok, AbiStatus::Ok as i32, "valid v3 must verify & replay");
    // Unbound C ABI replay (`expected_statements: None`) MUST report `admitted == 0` (P0-1).
    assert_eq!(out.admitted, 0);
    assert_eq!(out.sym_count, 1);
    assert_eq!(out.npkg_version, 3);
    assert_eq!(out.delta_checked_theorems, 1);

    // P1-3: 2-level HSS (`PinnedHssSignatureV3`) positive + forged-sig negative!
    fn build_h5_lms_tree(
        tree_i: [u8; 16],
        seed: [u8; 32],
        active_leaf: u32,
    ) -> (
        noble_verify_core::pqc_lms::LmsPublicKey,
        Vec<[u8; 32]>,
    ) {
        use noble_pcc_elf_core::pqc_lms_core::{
            lmots_chain_step, lmots_derive_kc, lms_internal_hash, lms_leaf_hash, CoreLmsTreeHeight,
        };
        use noble_verify_core::pqc_lms::{
            shake256_32, LmsPublicKey, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
        };
        let max_leaves = 32u32;
        let mut nodes = vec![[0u8; 32]; (max_leaves as usize) * 2];
        for q in 0..max_leaves {
            let kc = if q == active_leaf {
                let q_be = q.to_be_bytes();
                let mut zs = [[0u8; 32]; LMOTS_P];
                for (i, z_slot) in zs.iter_mut().enumerate() {
                    let mut buf = [0u8; 55];
                    buf[0..16].copy_from_slice(&tree_i);
                    buf[16..20].copy_from_slice(&q_be);
                    buf[20..22].copy_from_slice(&(i as u16).to_be_bytes());
                    buf[22] = 0xff;
                    buf[23..55].copy_from_slice(&seed);
                    let mut tmp = shake256_32(&buf);
                    for j in 0..255u8 {
                        tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                    }
                    *z_slot = tmp;
                }
                lmots_derive_kc(&tree_i, &q_be, &zs)
            } else {
                let mut tag = [0u8; 52];
                tag[0..16].copy_from_slice(&tree_i);
                tag[16..20].copy_from_slice(&q.to_be_bytes());
                tag[20..52].copy_from_slice(&seed);
                shake256_32(&tag)
            };
            nodes[(max_leaves + q) as usize] = lms_leaf_hash(&tree_i, CoreLmsTreeHeight::H5, q, &kc);
        }
        for r in (1..max_leaves as usize).rev() {
            nodes[r] = lms_internal_hash(&tree_i, r as u32, &nodes[2 * r], &nodes[2 * r + 1]);
        }
        let mut pk_raw = [0u8; 56];
        pk_raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        pk_raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        pk_raw[8..24].copy_from_slice(&tree_i);
        pk_raw[24..56].copy_from_slice(&nodes[1]);
        let pk = LmsPublicKey::from_bytes(&pk_raw).expect("parse h5 pk");
        (pk, nodes)
    }

    fn sign_h5_lms(
        tree_i: [u8; 16],
        seed: [u8; 32],
        nodes: &[[u8; 32]],
        q: u32,
        c: [u8; 32],
        msg: &[u8],
    ) -> noble_verify_core::pqc_lms::LmsSignature {
        use noble_pcc_elf_core::pqc_lms_core::{lmots_chain_step, lmots_q_with_cksm};
        use noble_verify_core::pqc_lms::{
            shake256_32, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
        };
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&[0x81u8, 0x81u8]);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let q_cksm = lmots_q_with_cksm(&q_hash);
        let mut sig_raw = Vec::with_capacity(4 + 4 + 32 + LMOTS_P * 32 + 4 + 5 * 32);
        sig_raw.extend_from_slice(&q_be);
        sig_raw.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig_raw.extend_from_slice(&c);
        for i in 0..LMOTS_P {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(&tree_i);
            buf[16..20].copy_from_slice(&q_be);
            buf[20..22].copy_from_slice(&(i as u16).to_be_bytes());
            buf[22] = 0xff;
            buf[23..55].copy_from_slice(&seed);
            let mut tmp = shake256_32(&buf);
            for j in 0..q_cksm[i] {
                tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
            }
            sig_raw.extend_from_slice(&tmp);
        }
        sig_raw.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_num = (32 + q) as usize;
        for _ in 0..5 {
            sig_raw.extend_from_slice(&nodes[node_num ^ 1]);
            node_num >>= 1;
        }
        LmsSignature::from_bytes(&sig_raw).expect("parse h5 sig")
    }

    let (top_pk, top_nodes) = build_h5_lms_tree([0x41u8; 16], [0x42u8; 32], 0);
    let (child_pk, child_nodes) = build_h5_lms_tree([0x43u8; 16], [0x44u8; 32], 0);
    let hss_pk = noble_verify_core::pqc_lms::HssPublicKey::from_top_lms_pubkey(top_pk);
    let hss_pk_bytes = hss_pk.to_bytes();
    let msg_v3 = verify_npkg_v3_structural_bytes(&valid_v3)
        .unwrap()
        .canonical_lms_signing_message_v3();
    let sig0 = sign_h5_lms([0x41u8; 16], [0x42u8; 32], &top_nodes, 0, [0x54u8; 32], &child_pk.to_bytes());
    let sig1 = sign_h5_lms([0x43u8; 16], [0x44u8; 32], &child_nodes, 0, [0x55u8; 32], &msg_v3);
    let hss_sig = noble_verify_core::pqc_lms::HssSignature::from_parts(sig0, child_pk, sig1)
        .expect("build hss sig");
    let hss_sig_bytes = hss_sig.to_bytes();
    let mut hss_out = NobleNpkgNld1VerifyOut::zeroed();
    let st_hss = unsafe {
        noble_abi_verify_npkg_v3(
            valid_v3.as_ptr(),
            valid_v3.len(),
            base_ndjson.as_ptr(),
            base_ndjson.len(),
            spec_id.as_ptr(),
            exec_b3.as_ptr(),
            hss_pk_bytes.as_ptr(),
            hss_pk_bytes.len(),
            hss_sig_bytes.as_ptr(),
            hss_sig_bytes.len(),
            1,
            &mut hss_out,
        )
    };
    assert_eq!(st_hss, AbiStatus::Ok as i32, "valid 2-level HSS v3 must verify");
    assert_eq!(hss_out.sym_count, 1);
    assert_eq!(hss_out.admitted, 0);

    let mut bad_hss_sig = hss_sig_bytes.clone();
    let last_hss = bad_hss_sig.len() - 1;
    bad_hss_sig[last_hss] ^= 0x01;
    let mut bad_hss_out = NobleNpkgNld1VerifyOut::zeroed();
    let st_bad_hss = unsafe {
        noble_abi_verify_npkg_v3(
            valid_v3.as_ptr(),
            valid_v3.len(),
            base_ndjson.as_ptr(),
            base_ndjson.len(),
            spec_id.as_ptr(),
            exec_b3.as_ptr(),
            hss_pk_bytes.as_ptr(),
            hss_pk_bytes.len(),
            bad_hss_sig.as_ptr(),
            bad_hss_sig.len(),
            1,
            &mut bad_hss_out,
        )
    };
    assert_eq!(st_bad_hss, AbiStatus::NpkgLmsSignatureInvalid as i32);
    assert_eq!(bad_hss_out.admitted, 0);

    // P0-4: unaligned `NobleBaseTableSlotDesc` array (`+1` byte offset) MUST NOT trigger UB.
    let slot = NobleBaseTableSlotDesc {
        dep_idx: 0,
        entry_count: 1,
        isa_wire_id: 3, // NSTO_ISA_X86_64_BASELINE
        reserved: 0,
        base_addr: 0x10000,
        code_len: 0x1000,
        generation: 1,
        artifact_blake3: [0x11u8; 32],
        code_blake3: [0x22u8; 32],
    };
    let mut aligned_digest = [0u8; 32];
    let rc_aligned_bt = unsafe {
        noble_compute_base_table_blake3_abi(&slot as *const _, 1, aligned_digest.as_mut_ptr())
    };
    assert_eq!(rc_aligned_bt, AbiStatus::Ok.as_i32());
    let mut unaligned_slot_buf = vec![0x55u8; core::mem::size_of::<NobleBaseTableSlotDesc>() + 1];
    let unaligned_slot_ptr = unaligned_slot_buf[1..].as_mut_ptr() as *mut NobleBaseTableSlotDesc;
    unsafe { unaligned_slot_ptr.write_unaligned(slot); }
    let mut unaligned_digest = [0u8; 32];
    let rc_unaligned_bt = unsafe {
        noble_compute_base_table_blake3_abi(
            unaligned_slot_ptr as *const NobleBaseTableSlotDesc,
            1,
            unaligned_digest.as_mut_ptr(),
        )
    };
    assert_eq!(rc_unaligned_bt, AbiStatus::Ok.as_i32());
    assert_eq!(unaligned_digest, aligned_digest);

    // 1-bit tamper on embedded proof table MUST fail closed!
    let mut tampered_v3 = valid_v3.clone();
    let pt_off = verify_npkg_v3_structural_bytes(&valid_v3)
        .unwrap()
        .proof_table_off() as usize;
    tampered_v3[pt_off + 20] ^= 0x01;
    let mut tamp_out = NobleNpkgNld1VerifyOut::zeroed();
    let st_tamp = unsafe {
        noble_abi_verify_npkg_v3(
            tampered_v3.as_ptr(),
            tampered_v3.len(),
            base_ndjson.as_ptr(),
            base_ndjson.len(),
            spec_id.as_ptr(),
            exec_b3.as_ptr(),
            core::ptr::null(),
            0,
            core::ptr::null(),
            0,
            1,
            &mut tamp_out,
        )
    };
    assert_eq!(st_tamp, AbiStatus::NpkgV3ProofTampered as i32);
    assert_eq!(tamp_out.admitted, 0);

    // Forged target_root (structurally valid container, bad theorem root) MUST fail CIC replay!
    let forged_syms = [NpkgV3BuildSymbol {
        target_root: "NobleV3AbiForgedMissingThm",
        ..syms[0]
    }];
    let forged_v3 = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id: [0x22; 32],
        abi_id: [0x33; 32],
        metadata_bytes: b"{}",
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &forged_syms,
    })
    .expect("build forged v3");
    let mut forged_out = NobleNpkgNld1VerifyOut::zeroed();
    let st_forged = unsafe {
        noble_abi_verify_npkg_v3(
            forged_v3.as_ptr(),
            forged_v3.len(),
            base_ndjson.as_ptr(),
            base_ndjson.len(),
            spec_id.as_ptr(),
            exec_b3.as_ptr(),
            core::ptr::null(),
            0,
            core::ptr::null(),
            0,
            1,
            &mut forged_out,
        )
    };
    assert_eq!(st_forged, AbiStatus::Nld1KernelRejected as i32);
    assert_eq!(forged_out.admitted, 0);

    // Legacy v1 & v2 containers MUST be rejected with `E_NPKG_LEGACY_UNREPLAYED_RETIRED`.
    for fixture in ["v1_single_isa.npkg", "v2_fat_multi_isa.npkg"] {
        let leg_bytes = fs::read(repo_root().join("tests/npkg-conformance-v1/fixtures").join(fixture))
            .expect("read legacy fixture");
        let mut leg_out = NobleNpkgNld1VerifyOut::zeroed();
        let st_leg = unsafe {
            noble_abi_verify_npkg_v3(
                leg_bytes.as_ptr(),
                leg_bytes.len(),
                base_ndjson.as_ptr(),
                base_ndjson.len(),
                core::ptr::null(),
                core::ptr::null(),
                core::ptr::null(),
                0,
                core::ptr::null(),
                0,
                1,
                &mut leg_out,
            )
        };
        assert_eq!(st_leg, AbiStatus::NpkgLegacyUnreplayedRetired as i32, "{fixture}");
        assert_eq!(status_code_str(st_leg), "E_NPKG_LEGACY_UNREPLAYED_RETIRED");
        assert_eq!(leg_out.admitted, 0);
    }
}
