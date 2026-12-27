#![forbid(unsafe_code)]
//! Canonical Cross-Language `.npkg` Conformance Vector Runner v1 (`noble-verify-core`).
//!
//! Executes `tests/npkg-conformance-v1/conformance_vectors.json` against the pure `#![no_std]`
//! `noble_verify_core::npkg_core` container + `NFAT` + keyless whole-text BLAKE3 pin verifier.
//!
//! Honest `docs/SCOPE_CARD.md` boundary:
//! - `noble-verify-core` verifies `.npkg` v1/v2 container integrity, zero-padding gaps, all 6
//!   section BLAKE3 digests, flat symtab bounds, `NFAT` multi-ISA slices, and whole-text keyless
//!   BLAKE3 / SP 800-208 LMS / HSS authentication (NOT hosted per-symbol v2 JSON manifests).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use noble_verify_core::{
    decode_hex32_strict, verify_npkg_container_bytes, verify_npkg_structural_bytes,
    NpkgAuthVerdict, NpkgContainerFormat, NpkgCoreAuth, NpkgCoreErrorKind,
    NPKG_HEADER_HASH_COVERED,
};

const VERIFIER_ID: &str = "noble-verify-core";
const EXPECTED_SCHEMA: &str = "noble-npkg-conformance-vectors/v1";
const MAX_FIXTURES_BYTES: u64 = 32_768;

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
                self.pos = self.pos.saturating_add(1);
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
            return Err(format!("unexpected EOF at byte {}", self.pos));
        };
        self.pos = self.pos.saturating_add(1);
        Ok(b)
    }

    fn parse_root(mut self) -> Result<JsonVal, String> {
        let val = self.parse_value(0)?;
        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err(format!("trailing bytes after JSON root at {}", self.pos));
        }
        Ok(val)
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonVal, String> {
        if depth > 64 {
            return Err("JSON nesting depth exceeded".to_string());
        }
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(depth + 1),
            Some(b'[') => self.parse_array(depth + 1),
            Some(b'"') => self.parse_string().map(JsonVal::Str),
            Some(b't') => self.parse_literal(b"true", JsonVal::Bool(true)),
            Some(b'f') => self.parse_literal(b"false", JsonVal::Bool(false)),
            Some(b'n') => self.parse_literal(b"null", JsonVal::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_int().map(JsonVal::Int),
            other => Err(format!(
                "unexpected token {:?} at byte {}",
                other.map(char::from),
                self.pos
            )),
        }
    }

    fn parse_literal(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        let end = self.pos.saturating_add(lit.len());
        let Some(slice) = self.bytes.get(self.pos..end) else {
            return Err(format!("truncated literal at byte {}", self.pos));
        };
        if slice != lit {
            return Err(format!("invalid literal at byte {}", self.pos));
        }
        self.pos = end;
        Ok(val)
    }

    fn parse_int(&mut self) -> Result<i64, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos = self.pos.saturating_add(1);
        }
        while let Some(&b) = self.bytes.get(self.pos) {
            if b.is_ascii_digit() {
                self.pos = self.pos.saturating_add(1);
            } else {
                break;
            }
        }
        let raw = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|e| format!("invalid int utf8: {e}"))?;
        raw.parse::<i64>()
            .map_err(|e| format!("invalid integer `{raw}`: {e}"))
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.next_byte()? != b'"' {
            return Err(format!("expected '\"' at byte {}", self.pos));
        }
        let mut out = String::new();
        loop {
            let b = self.next_byte()?;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = self.next_byte()?;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        other => {
                            return Err(format!("unsupported escape \\{}", char::from(other)));
                        }
                    }
                }
                c if c < 0x20 => return Err(format!("control byte 0x{c:02x} in string")),
                c => out.push(char::from(c)),
            }
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonVal, String> {
        if self.next_byte()? != b'[' {
            return Err(format!("expected '[' at byte {}", self.pos));
        }
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos = self.pos.saturating_add(1);
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_value(depth)?);
            self.skip_ws();
            match self.next_byte()? {
                b',' => continue,
                b']' => break,
                b => return Err(format!("expected ',' or ']', got '{}'", char::from(b))),
            }
        }
        Ok(JsonVal::Arr(items))
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonVal, String> {
        if self.next_byte()? != b'{' {
            return Err(format!("expected '{{' at byte {}", self.pos));
        }
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos = self.pos.saturating_add(1);
            return Ok(JsonVal::Obj(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.next_byte()? != b':' {
                return Err(format!("expected ':' after key `{key}`"));
            }
            let val = self.parse_value(depth)?;
            if map.insert(key.clone(), val).is_some() {
                return Err(format!("duplicate JSON key `{key}`"));
            }
            self.skip_ws();
            match self.next_byte()? {
                b',' => continue,
                b'}' => break,
                b => return Err(format!("expected ',' or '}}', got '{}'", char::from(b))),
            }
        }
        Ok(JsonVal::Obj(map))
    }
}

fn as_obj<'a>(val: &'a JsonVal, ctx: &str) -> &'a BTreeMap<String, JsonVal> {
    match val {
        JsonVal::Obj(m) => m,
        other => panic!("{ctx}: expected JSON object, got {other:?}"),
    }
}

fn as_arr<'a>(val: &'a JsonVal, ctx: &str) -> &'a [JsonVal] {
    match val {
        JsonVal::Arr(a) => a,
        other => panic!("{ctx}: expected JSON array, got {other:?}"),
    }
}

fn as_str<'a>(val: &'a JsonVal, ctx: &str) -> &'a str {
    match val {
        JsonVal::Str(s) => s.as_str(),
        other => panic!("{ctx}: expected JSON string, got {other:?}"),
    }
}

fn as_opt_str<'a>(val: &'a JsonVal, ctx: &str) -> Option<&'a str> {
    match val {
        JsonVal::Null => None,
        JsonVal::Str(s) => Some(s.as_str()),
        other => panic!("{ctx}: expected JSON string or null, got {other:?}"),
    }
}

fn as_bool(val: &JsonVal, ctx: &str) -> bool {
    match val {
        JsonVal::Bool(b) => *b,
        other => panic!("{ctx}: expected JSON bool, got {other:?}"),
    }
}

fn as_usize(val: &JsonVal, ctx: &str) -> usize {
    match val {
        JsonVal::Int(n) if *n >= 0 => usize::try_from(*n).expect("usize"),
        other => panic!("{ctx}: expected non-negative int, got {other:?}"),
    }
}

fn decode_hex_bytes(raw: &str) -> Vec<u8> {
    assert!(raw.len() % 2 == 0, "hex string must have even length");
    let mut out = Vec::with_capacity(raw.len() / 2);
    for idx in (0..raw.len()).step_by(2) {
        let byte = u8::from_str_radix(&raw[idx..idx + 2], 16).expect("valid hex byte");
        out.push(byte);
    }
    out
}

fn apply_mutation(mut data: Vec<u8>, mutation: &JsonVal, id: &str) -> Vec<u8> {
    match mutation {
        JsonVal::Null => data,
        JsonVal::Obj(m) => {
            let kind = as_str(m.get("kind").expect("mutation.kind"), id);
            match kind {
                "xor_byte" => {
                    let off = as_usize(m.get("offset").expect("offset"), id);
                    let mask =
                        u8::try_from(as_usize(m.get("mask").expect("mask"), id)).expect("u8");
                    data[off] ^= mask;
                    data
                }
                "xor_byte_rehash_outer_payload" => {
                    let off = as_usize(m.get("offset").expect("offset"), id);
                    let mask =
                        u8::try_from(as_usize(m.get("mask").expect("mask"), id)).expect("u8");
                    data[off] ^= mask;
                    let pay_off = usize::try_from(u64::from_le_bytes(
                        data[176..184].try_into().expect("pay_off"),
                    ))
                    .expect("usize");
                    let pay_len = usize::try_from(u64::from_le_bytes(
                        data[184..192].try_into().expect("pay_len"),
                    ))
                    .expect("usize");
                    let pay_b3 = noble_pcc_elf_core::blake3_core::blake3_hash_256(
                        &data[pay_off..pay_off + pay_len],
                    );
                    data[112..144].copy_from_slice(&pay_b3);
                    data[320..352].copy_from_slice(&pay_b3);
                    let hdr_b3 = noble_pcc_elf_core::blake3_core::blake3_hash_256(
                        &data[0..NPKG_HEADER_HASH_COVERED],
                    );
                    data[480..512].copy_from_slice(&hdr_b3);
                    data
                }
                "truncate" => {
                    let new_len = as_usize(m.get("len").expect("len"), id);
                    data.truncate(new_len);
                    data
                }
                "append_hex" => {
                    let extra =
                        decode_hex_bytes(as_str(m.get("bytes_hex").expect("bytes_hex"), id));
                    data.extend_from_slice(&extra);
                    data
                }
                "overwrite_hex" => {
                    let off = as_usize(m.get("offset").expect("offset"), id);
                    let patch =
                        decode_hex_bytes(as_str(m.get("bytes_hex").expect("bytes_hex"), id));
                    data[off..off + patch.len()].copy_from_slice(&patch);
                    data
                }
                "xor_header_rehash" => {
                    let off = as_usize(m.get("offset").expect("offset"), id);
                    let mask =
                        u8::try_from(as_usize(m.get("mask").expect("mask"), id)).expect("u8");
                    data[off] ^= mask;
                    let hdr_b3 = noble_pcc_elf_core::blake3_core::blake3_hash_256(
                        &data[0..NPKG_HEADER_HASH_COVERED],
                    );
                    data[480..512].copy_from_slice(&hdr_b3);
                    data
                }
                "overwrite_hex_rehash_outer_payload" => {
                    let off = as_usize(m.get("offset").expect("offset"), id);
                    let patch =
                        decode_hex_bytes(as_str(m.get("bytes_hex").expect("bytes_hex"), id));
                    data[off..off + patch.len()].copy_from_slice(&patch);
                    let pay_off = usize::try_from(u64::from_le_bytes(
                        data[176..184].try_into().expect("pay_off"),
                    ))
                    .expect("usize");
                    let pay_len = usize::try_from(u64::from_le_bytes(
                        data[184..192].try_into().expect("pay_len"),
                    ))
                    .expect("usize");
                    let pay_b3 = noble_pcc_elf_core::blake3_core::blake3_hash_256(
                        &data[pay_off..pay_off + pay_len],
                    );
                    data[112..144].copy_from_slice(&pay_b3);
                    data[320..352].copy_from_slice(&pay_b3);
                    let hdr_b3 = noble_pcc_elf_core::blake3_core::blake3_hash_256(
                        &data[0..NPKG_HEADER_HASH_COVERED],
                    );
                    data[480..512].copy_from_slice(&hdr_b3);
                    data
                }
                other => panic!("{id}: unsupported mutation kind `{other}`"),
            }
        }
        other => panic!("{id}: invalid mutation value {other:?}"),
    }
}

fn error_kind_matches_class(kind: NpkgCoreErrorKind, class: &str) -> bool {
    match class {
        "section_hash_mismatch" => kind == NpkgCoreErrorKind::SectionHashMismatch,
        "header_hash_mismatch" => kind == NpkgCoreErrorKind::HeaderHashMismatch,
        "slice_hash_mismatch" => kind == NpkgCoreErrorKind::SliceHashMismatch,
        "pin_artifact_mismatch" => kind == NpkgCoreErrorKind::ArtifactHashMismatch,
        "pin_spec_id_mismatch" => kind == NpkgCoreErrorKind::SpecIdMismatch,
        "too_short" => kind == NpkgCoreErrorKind::TooShort,
        "length_mismatch" => kind == NpkgCoreErrorKind::LengthMismatch,
        "bad_magic" => kind == NpkgCoreErrorKind::BadMagic,
        "padding_tamper" => kind == NpkgCoreErrorKind::PaddingTamper,
        "duplicate_isa_profile" => kind == NpkgCoreErrorKind::DuplicateIsaProfile,
        "overlap" => kind == NpkgCoreErrorKind::Overlap,
        "unaligned_section" => kind == NpkgCoreErrorKind::Unaligned,
        "invalid_fat" => kind == NpkgCoreErrorKind::InvalidFat,
        "flag_mismatch" => kind == NpkgCoreErrorKind::FlagMismatch,
        "nonzero_reserved" => kind == NpkgCoreErrorKind::NonZeroReserved,
        other => panic!("unexpected noble-verify-core error class `{other}`"),
    }
}

fn suite_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("tests")
        .join("npkg-conformance-v1")
}

#[test]
fn canonical_npkg_conformance_v1_nostd_core() {
    let root = suite_root();
    let vectors_raw = fs::read_to_string(root.join("conformance_vectors.json"))
        .expect("read conformance_vectors.json");
    assert!(
        !vectors_raw.contains("/home/") && !vectors_raw.contains("/Users/"),
        "conformance_vectors.json must not contain host-local paths"
    );
    let doc = StrictJsonParser::new(&vectors_raw)
        .parse_root()
        .expect("strict parse conformance_vectors.json");
    let obj = as_obj(&doc, "root");
    assert_eq!(
        as_str(obj.get("schema").expect("schema"), "schema"),
        EXPECTED_SCHEMA
    );

    // Enforce fixture bundle size budget (< 32 KB).
    let fixtures_dir = root.join("fixtures");
    let mut fixtures_bytes: u64 = 0;
    for entry in fs::read_dir(&fixtures_dir).expect("read fixtures dir") {
        let path = entry.expect("dir entry").path();
        if path.extension().and_then(|s| s.to_str()) == Some("npkg") {
            fixtures_bytes =
                fixtures_bytes.saturating_add(fs::metadata(&path).expect("meta").len());
        }
    }
    assert!(
        fixtures_bytes > 0 && fixtures_bytes < MAX_FIXTURES_BYTES,
        "fixtures total {fixtures_bytes} B must be < {MAX_FIXTURES_BYTES} B"
    );

    let vectors = as_arr(obj.get("vectors").expect("vectors"), "vectors");
    assert!(
        vectors.len() >= 40,
        "conformance suite must contain >= 40 vectors, found {}",
        vectors.len()
    );

    let mut executed = 0usize;
    let mut positive_passed = 0usize;
    let mut negative_passed = 0usize;

    for raw_vec in vectors {
        let v = as_obj(raw_vec, "vector");
        let id = as_str(v.get("id").expect("id"), "id");
        let applicable = as_arr(v.get("applicable_verifiers").expect("applicable"), id);
        let applies = applicable
            .iter()
            .any(|item| as_str(item, id) == VERIFIER_ID);
        if !applies {
            continue;
        }
        executed = executed.saturating_add(1);

        let npkg_rel = as_str(v.get("npkg_file").expect("npkg_file"), id);
        let base_bytes = fs::read(root.join(npkg_rel)).expect("read fixture npkg");
        let bytes = apply_mutation(base_bytes, v.get("mutation").expect("mutation"), id);
        let expected_accept = as_bool(v.get("expected_accept").expect("expected_accept"), id);
        let expected_class = as_opt_str(
            v.get("expected_error_class").expect("expected_error_class"),
            id,
        );

        let pin_val = v.get("verify_core_pin").expect("verify_core_pin");
        let result = match pin_val {
            JsonVal::Null => verify_npkg_structural_bytes(&bytes).map(|_| None),
            JsonVal::Obj(pin_obj) => {
                let spec_id =
                    decode_hex32_strict(as_str(pin_obj.get("spec_id").expect("spec_id"), id))
                        .expect("spec_id hex");
                let exec_b3 = decode_hex32_strict(as_str(
                    pin_obj.get("exec_text_blake3").expect("exec_text_blake3"),
                    id,
                ))
                .expect("exec_text_blake3 hex");
                let art_b3 = decode_hex32_strict(as_str(
                    pin_obj.get("artifact_blake3").expect("artifact_blake3"),
                    id,
                ))
                .expect("artifact_blake3 hex");
                verify_npkg_container_bytes(
                    &bytes,
                    &NpkgCoreAuth::KeylessBlake3Pin {
                        expected_spec_id: spec_id,
                        expected_exec_text_blake3: exec_b3,
                        expected_artifact_blake3: Some(art_b3),
                    },
                )
                .map(Some)
            }
            other => panic!("{id}: invalid verify_core_pin {other:?}"),
        };

        if expected_accept {
            let view_opt = result.unwrap_or_else(|e| {
                panic!("{id}: noble-verify-core unexpectedly rejected valid vector: {e}")
            });
            let view = view_opt.expect("positive vectors must run keyless auth");
            assert_eq!(view.auth_verdict(), &NpkgAuthVerdict::KeylessBlake3Pin);
            if as_opt_str(v.get("target_isa").expect("target_isa"), id).is_some() {
                assert_eq!(view.format(), NpkgContainerFormat::FatMultiIsaV2);
                assert_eq!(view.fat_slices().len(), 2);
            } else {
                assert_eq!(view.format(), NpkgContainerFormat::SingleIsaV1);
            }
            positive_passed = positive_passed.saturating_add(1);
        } else {
            let err = result.expect_err(&format!(
                "{id}: noble-verify-core MUST reject adversarial vector"
            ));
            let cls = expected_class.expect("negative vector must specify expected_error_class");
            assert!(
                error_kind_matches_class(err.kind, cls),
                "{id}: got {:?} ({}), expected class `{cls}`",
                err.kind,
                err.code
            );
            negative_passed = negative_passed.saturating_add(1);
        }
    }

    assert!(
        executed >= 20,
        "expected >= 20 verify-core vectors, ran {executed}"
    );
    assert!(
        positive_passed >= 5,
        "expected >= 5 positive vectors, ran {positive_passed}"
    );
    assert!(
        negative_passed >= 15,
        "expected >= 15 negative vectors, ran {negative_passed}"
    );
}

fn json_escape_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push(' '),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[test]
fn diff_fuzz_batch_nostd_core() {
    let Ok(cases_path) = std::env::var("NOBLE_DIFF_FUZZ_CASES_JSON") else {
        return;
    };
    let Ok(out_path) = std::env::var("NOBLE_DIFF_FUZZ_OUT_JSON") else {
        return;
    };
    let raw = fs::read_to_string(&cases_path).expect("read NOBLE_DIFF_FUZZ_CASES_JSON");
    let doc = StrictJsonParser::new(&raw)
        .parse_root()
        .expect("parse cases json");
    let cases = as_arr(&doc, "cases");
    let mut out = String::from("[");
    for (idx, item) in cases.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let m = as_obj(item, "case");
        let id = as_str(m.get("id").expect("id"), "id");
        let npkg_path = as_str(m.get("npkg_path").expect("npkg_path"), id);
        let bytes = fs::read(npkg_path).expect("read case npkg");
        let caught = std::panic::catch_unwind(|| verify_npkg_structural_bytes(&bytes));
        let (accepted, panicked, code, msg) = match caught {
            Ok(Ok(_)) => (true, false, String::new(), String::new()),
            Ok(Err(e)) => (false, false, e.code.to_string(), e.message),
            Err(_) => (
                false,
                true,
                "PANIC".to_string(),
                "panic in verify_npkg_structural_bytes".to_string(),
            ),
        };
        out.push_str(&format!(
            "{{\"id\":{},\"accepted\":{},\"panicked\":{},\"code\":{},\"message\":{}}}",
            json_escape_str(id),
            accepted,
            panicked,
            json_escape_str(&code),
            json_escape_str(&msg)
        ));
    }
    out.push(']');
    fs::write(&out_path, out).expect("write NOBLE_DIFF_FUZZ_OUT_JSON");
}
