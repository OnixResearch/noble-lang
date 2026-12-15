#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::env;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::process;

const PINS_REL_PATH: &str = "../../pins/verifier-toolchain.json";
const EXPECTED_SCHEMA: &str = "noble-verifier-toolchain-pins/v1";

enum JsonVal {
    Str(String),
    Obj(BTreeMap<String, JsonVal>),
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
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

    fn parse_root(mut self) -> Result<BTreeMap<String, JsonVal>, String> {
        self.skip_ws();
        let obj = self.parse_object()?;
        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err(format!("trailing bytes after JSON root at byte {}", self.pos));
        }
        Ok(obj)
    }

    fn parse_value(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'"') => self.parse_string().map(JsonVal::Str),
            Some(b'{') => self.parse_object().map(JsonVal::Obj),
            other => Err(format!(
                "expected JSON string or object at byte {}, got {:?}",
                self.pos,
                other.map(char::from)
            )),
        }
    }

    fn parse_object(&mut self) -> Result<BTreeMap<String, JsonVal>, String> {
        if self.next_byte()? != b'{' {
            return Err(format!("expected '{{' at byte {}", self.pos));
        }
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos = self.pos.saturating_add(1);
            return Ok(map);
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.next_byte()? != b':' {
                return Err(format!("expected ':' after key `{key}` at byte {}", self.pos));
            }
            let val = self.parse_value()?;
            if map.insert(key.clone(), val).is_some() {
                return Err(format!("duplicate JSON key `{key}`"));
            }
            self.skip_ws();
            match self.next_byte()? {
                b',' => continue,
                b'}' => break,
                b => {
                    return Err(format!(
                        "expected ',' or '}}' in JSON object at byte {}, got {:?}",
                        self.pos,
                        char::from(b)
                    ));
                }
            }
        }
        Ok(map)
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
                            return Err(format!(
                                "unsupported JSON escape '\\{}' at byte {}",
                                char::from(other),
                                self.pos
                            ));
                        }
                    }
                }
                c if c < 0x20 => {
                    return Err(format!("unescaped control byte 0x{c:02x} in JSON string"));
                }
                c if c.is_ascii() => out.push(char::from(c)),
                _ => return Err(format!("non-ASCII byte in pins JSON at byte {}", self.pos)),
            }
        }
    }
}

fn require_str<'a>(obj: &'a BTreeMap<String, JsonVal>, key: &str) -> Result<&'a str, String> {
    match obj.get(key) {
        Some(JsonVal::Str(s)) if !s.is_empty() => Ok(s.as_str()),
        Some(JsonVal::Str(_)) => Err(format!("empty string for key `{key}`")),
        Some(JsonVal::Obj(_)) => Err(format!("expected string for key `{key}`, found object")),
        None => Err(format!("missing required key `{key}`")),
    }
}

fn require_obj<'a>(
    obj: &'a BTreeMap<String, JsonVal>,
    key: &str,
) -> Result<&'a BTreeMap<String, JsonVal>, String> {
    match obj.get(key) {
        Some(JsonVal::Obj(m)) => Ok(m),
        Some(JsonVal::Str(_)) => Err(format!("expected object for key `{key}`, found string")),
        None => Err(format!("missing required object `{key}`")),
    }
}

fn validate_hex64<'a>(raw: &'a str, label: &str) -> Result<&'a str, String> {
    if raw.len() != 64 || !raw.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(format!(
            "invalid 64-char lowercase hex digest for `{label}`: `{raw}`"
        ));
    }
    Ok(raw)
}

fn run() -> Result<(), String> {
    println!("cargo:rerun-if-changed={PINS_REL_PATH}");

    let manifest_dir = env::var_os("CARGO_MANIFEST_DIR")
        .ok_or_else(|| "CARGO_MANIFEST_DIR not set".to_string())?;
    let out_dir = env::var_os("OUT_DIR").ok_or_else(|| "OUT_DIR not set".to_string())?;

    let pins_path = PathBuf::from(&manifest_dir).join(PINS_REL_PATH);
    let raw = fs::read_to_string(&pins_path)
        .map_err(|e| format!("failed reading `{}`: {e}", pins_path.display()))?;
    let root = JsonParser::new(&raw)
        .parse_root()
        .map_err(|e| format!("failed parsing `{}`: {e}", pins_path.display()))?;

    let schema = require_str(&root, "schema")?;
    if schema != EXPECTED_SCHEMA {
        return Err(format!(
            "unexpected pins schema `{schema}` (expected `{EXPECTED_SCHEMA}`)"
        ));
    }
    let _lean_version = require_str(&root, "lean_version")?;
    let store_prefix = require_str(&root, "nix_store_prefix")?;
    if !store_prefix.starts_with("/nix/store/") || !store_prefix.ends_with('/') {
        return Err(format!(
            "invalid nix_store_prefix `{store_prefix}` (must start with `/nix/store/` and end with `/`)"
        ));
    }
    let default_lean_bin = require_str(&root, "default_lean_bin")?;
    let binaries = require_obj(&root, "binaries")?;

    let get_bin = |key: &str| -> Result<(&str, &str, &str), String> {
        let entry = require_obj(binaries, key)?;
        let rel_path = require_str(entry, "rel_path")?;
        let blake3 = validate_hex64(require_str(entry, "blake3")?, &format!("{key}.blake3"))?;
        let sha256 = validate_hex64(require_str(entry, "sha256")?, &format!("{key}.sha256"))?;
        Ok((rel_path, blake3, sha256))
    };

    let (lean_rel, lean_b3, lean_sha) = get_bin("lean")?;
    let expected_default_bin = format!("{store_prefix}{lean_rel}");
    if default_lean_bin != expected_default_bin {
        return Err(format!(
            "default_lean_bin `{default_lean_bin}` != `{expected_default_bin}`"
        ));
    }
    let (_, lib_b3, lib_sha) = get_bin("libleanshared")?;
    let (_, init_b3, init_sha) = get_bin("libInit_shared")?;
    let (_, export_b3, export_sha) = get_bin("leanexport")?;
    let (_, nanoda_b3, nanoda_sha) = get_bin("nanoda_bin")?;
    let (_, con_ron_b3, con_ron_sha) = get_bin("con_ron")?;
    let (_, paranoid_b3, paranoid_sha) = get_bin("leanchecker_paranoid")?;

    let mut generated = String::new();
    let _ = writeln!(
        generated,
        "// @generated by crates/noble-pcc/build.rs from pins/verifier-toolchain.json"
    );
    let _ = writeln!(generated, "pub const DEFAULT_LEAN_BIN: &str = {default_lean_bin:?};");
    let _ = writeln!(
        generated,
        "pub const PINNED_LEAN_435_BINARY_PATH: &str = DEFAULT_LEAN_BIN;"
    );
    let _ = writeln!(
        generated,
        "/// Compiled-in Nix store fallback prefix for the pinned Lean 4.35.0 release toolchain closure."
    );
    let _ = writeln!(
        generated,
        "pub const PINNED_LEAN_435_STORE_PREFIX: &str = {store_prefix:?};"
    );
    let _ = writeln!(
        generated,
        "/// Primary BLAKE3-256 pins for the Lean 4.35.0 verifier toolchain closure (enforced by default)."
    );
    let _ = writeln!(
        generated,
        "pub const PINNED_LEAN_435_BINARY_BLAKE3: &str = {lean_b3:?};"
    );
    let _ = writeln!(
        generated,
        "pub const PINNED_LIBLEANSHARED_435_BLAKE3: &str = {lib_b3:?};"
    );
    let _ = writeln!(
        generated,
        "pub const PINNED_LIBINIT_SHARED_435_BLAKE3: &str = {init_b3:?};"
    );
    let _ = writeln!(
        generated,
        "pub const PINNED_LEANEXPORT_435_BLAKE3: &str = {export_b3:?};"
    );
    let _ = writeln!(
        generated,
        "pub const PINNED_NANODA_435_BLAKE3: &str = {nanoda_b3:?};"
    );
    let _ = writeln!(
        generated,
        "pub const PINNED_CON_RON_435_BLAKE3: &str = {con_ron_b3:?};"
    );
    let _ = writeln!(
        generated,
        "pub const PINNED_LEANCHECKER_PARANOID_435_BLAKE3: &str = {paranoid_b3:?};"
    );
    let _ = writeln!(
        generated,
        "/// Legacy SHA-256 compatibility pins for the Lean 4.35.0 verifier toolchain closure."
    );
    let _ = writeln!(
        generated,
        "pub const PINNED_LEAN_435_BINARY_SHA256: &str = {lean_sha:?};"
    );
    let _ = writeln!(
        generated,
        "pub const PINNED_LIBLEANSHARED_435_SHA256: &str = {lib_sha:?};"
    );
    let _ = writeln!(
        generated,
        "pub const PINNED_LIBINIT_SHARED_435_SHA256: &str = {init_sha:?};"
    );
    let _ = writeln!(
        generated,
        "pub const PINNED_LEANEXPORT_435_SHA256: &str = {export_sha:?};"
    );
    let _ = writeln!(
        generated,
        "pub const PINNED_NANODA_435_SHA256: &str = {nanoda_sha:?};"
    );
    let _ = writeln!(
        generated,
        "pub const PINNED_CON_RON_435_SHA256: &str = {con_ron_sha:?};"
    );
    let _ = writeln!(
        generated,
        "pub const PINNED_LEANCHECKER_PARANOID_435_SHA256: &str = {paranoid_sha:?};"
    );

    let out_path = PathBuf::from(&out_dir).join("verifier_pins.rs");
    fs::write(&out_path, generated)
        .map_err(|e| format!("failed writing `{}`: {e}", out_path.display()))?;
    Ok(())
}

fn main() {
    if let Err(err) = run() {
        eprintln!("noble-pcc build.rs error: {err}");
        process::exit(1);
    }
}
