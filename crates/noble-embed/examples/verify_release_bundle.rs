#![forbid(unsafe_code)]
//! Load every package in an unpacked Noble consumer release bundle through `noble-embed`, the
//! Rust loader, under both of its policies, and refuse rewritten copies.
//!
//! CI runs this on the bundle it has just built (job `release-bundle-embed` in
//! `.github/workflows/noble-ci.yml`), so a release that the Rust loader cannot load, or would
//! still load after a rewrite, fails the build. To run it by hand:
//!
//! ```text
//! cargo run --locked -p noble-embed --example verify_release_bundle -- <unpacked-bundle-dir>
//! ```
//!
//! What it checks:
//! - Keyless, with the shipped pin files: `libnoble_crypto.npkg`, `libnoble_parse.npkg`, and the
//!   AVX-512 slice of `libnoble_crypto_fat.npkg` (the only slice `pins/spec-pins.json` describes).
//! - LMS, with `pins/dev-ci-lms-pubkey.json`: both single-ISA packages and every slice of the fat
//!   package (x86_64-avx512vl, x86_64-avx2, aarch64-neon, wasm32), each signed from its own leaf.
//! - Refusals: copies whose code is rewritten and whose every digest is recomputed, the digest
//!   fields of the approval included, so that only the LMS signature or the keyless pins can
//!   tell; the same copies with the approval left as it was signed, which the envelope binding
//!   must catch; and every package under a different public key.
//!
//! The loader runs its structural checks before the authentication step, so a rewritten copy
//! refused with `E_EMBED_LMS_SIGNATURE_INVALID` or `E_EMBED_NPKG_SYMBOL_DIGEST_MISMATCH` passed
//! every other check first.
//!
//! The dev key is a deterministic test key whose seed is in this repository: its signatures show
//! that the release pipeline and the loader agree, not that a package came from a trusted signer.
//! The keyless pins are the path that needs no trusted key.

use std::ops::Range;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use noble_embed::npkg::{
    load_verified_npkg, parse_pinned_spec_manifest_for_embed, EmbedAuthPolicy, HostIsaCaps,
    NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE, NPKG_HEADER_HASH_COVERED,
};
use noble_pcc::pqc_lms::LmsPublicKey;
use serde_json::Value;

const CRYPTO: &str = "libnoble_crypto.npkg";
const PARSE: &str = "libnoble_parse.npkg";
const FAT: &str = "libnoble_crypto_fat.npkg";

// `.npkg` header fields: byte offsets of 32-byte digests, and of `(offset, length)` u64 pairs.
const SPEC_ID: usize = 16;
const ARTIFACT_B3: usize = 112;
const METADATA: usize = 160;
const PAYLOAD: usize = 176;
const EXEC_TEXT: usize = 192;
const APPROVAL: usize = 224;
const METADATA_B3: usize = 288;
const PAYLOAD_B3: usize = 320;
const EXEC_TEXT_B3: usize = 352;
const APPROVAL_B3: usize = 416;

/// `xor eax, eax; ret`: what the forger writes over the start of a symbol.
const FORGED_CODE: [u8; 3] = [0x31, 0xC0, 0xC3];

/// What the forger does with the approval envelope after rewriting the code.
#[derive(Clone, Copy)]
enum Envelope {
    /// Its digest fields are updated to the forged package's, leaving only the signature stale.
    Updated,
    /// It is left exactly as signed, so its fields describe the original package.
    AsSigned,
}

/// A host to load for: the slice the loader must select on it, and its capabilities.
#[derive(Clone, Copy)]
struct Host {
    isa: &'static str,
    caps: HostIsaCaps,
}

const AVX512: Host = Host {
    isa: "x86_64-avx512vl",
    caps: HostIsaCaps::x86_64_avx512vl(),
};
const AVX2: Host = Host {
    isa: "x86_64-avx2",
    caps: HostIsaCaps::x86_64_avx2(),
};
const NEON: Host = Host {
    isa: "aarch64-neon",
    caps: HostIsaCaps::aarch64_neon(),
};
const WASM: Host = Host {
    isa: "wasm32",
    caps: HostIsaCaps::wasm32(),
};

enum Expect {
    /// Admitted under this auth mode from this LMS leaf (none for keyless), with the host's slice
    /// selected and zero unverified executable bytes.
    Admit {
        auth: &'static str,
        leaf: Option<u32>,
    },
    /// Refused with exactly this error code.
    Refuse(&'static str),
}

const KEYLESS: Expect = Expect::Admit {
    auth: "keyless_pinned_spec",
    leaf: None,
};

const fn lms_leaf(leaf: u32) -> Expect {
    Expect::Admit {
        auth: "pinned_lms_h5",
        leaf: Some(leaf),
    }
}

#[derive(Default)]
struct Report {
    passed: usize,
    failed: usize,
}

impl Report {
    fn check(
        &mut self,
        label: &str,
        npkg: &[u8],
        policy: &EmbedAuthPolicy,
        host: Host,
        expect: &Expect,
    ) {
        let (ok, detail) = match (load_verified_npkg(npkg, policy, host.caps), expect) {
            (Ok(bound), Expect::Admit { auth, leaf }) => {
                let slice = bound.selected_slice();
                let ok = bound.auth_mode() == *auth
                    && bound.lms_leaf_index_q() == *leaf
                    && slice.isa_profile().as_str() == host.isa
                    && bound.unverified_text_bytes() == 0;
                let detail = format!(
                    "admitted: {}, leaf {:?}, slice {} at {} with {} symbols, {} B unverified",
                    bound.auth_mode(),
                    bound.lms_leaf_index_q(),
                    slice.isa_profile().as_str(),
                    slice.exec_offset(),
                    slice.symbols().len(),
                    bound.unverified_text_bytes(),
                );
                (ok, detail)
            }
            (Ok(bound), Expect::Refuse(code)) => (
                false,
                format!("ADMITTED under {}, expected {code}", bound.auth_mode()),
            ),
            (Err(err), Expect::Refuse(code)) => (
                err.code == *code,
                format!("refused: {} ({})", err.code, err.message),
            ),
            (Err(err), Expect::Admit { .. }) => {
                (false, format!("refused: {} ({})", err.code, err.message))
            }
        };
        if ok {
            self.passed += 1;
            println!("[PASS] {label} on {}: {detail}", host.isa);
        } else {
            self.failed += 1;
            println!("[FAIL] {label} on {}: {detail}", host.isa);
        }
    }
}

fn main() -> ExitCode {
    let Some(dir) = std::env::args_os().nth(1).map(PathBuf::from) else {
        eprintln!("usage: verify_release_bundle <unpacked-bundle-dir>");
        return ExitCode::from(2);
    };
    match run(&dir) {
        Ok(report) if report.failed == 0 => {
            println!(
                "noble-embed loaded the release bundle: {} checks passed",
                report.passed
            );
            ExitCode::SUCCESS
        }
        Ok(report) => {
            println!(
                "noble-embed release bundle check: {} of {} checks FAILED",
                report.failed,
                report.passed + report.failed
            );
            ExitCode::FAILURE
        }
        Err(err) => {
            eprintln!("[FAIL] {err}");
            ExitCode::FAILURE
        }
    }
}

fn run(dir: &Path) -> Result<Report, String> {
    let crypto = read(dir, &format!("lib/{CRYPTO}"))?;
    let parse = read(dir, &format!("lib/{PARSE}"))?;
    let fat = read(dir, &format!("lib/{FAT}"))?;
    let crypto_pins = keyless(dir, "pins/spec-pins.json", &crypto)?;
    let parse_pins = keyless(dir, "pins/parse-spec-pins.json", &parse)?;
    let fat_pins = keyless(dir, "pins/spec-pins.json", &fat)?;

    let key_file: Value = serde_json::from_slice(&read(dir, "pins/dev-ci-lms-pubkey.json")?)
        .map_err(|e| format!("pins/dev-ci-lms-pubkey.json: {e}"))?;
    let key_hex = key_file["lms_pubkey_hex"]
        .as_str()
        .ok_or("pins/dev-ci-lms-pubkey.json has no lms_pubkey_hex")?;
    let lms = EmbedAuthPolicy::PinnedLmsPublicKey(lms_key(key_hex)?);
    let other_key = EmbedAuthPolicy::PinnedLmsPublicKey(lms_key(&flip_last_nibble(key_hex)?)?);

    let mut report = Report::default();

    // Keyless: the consumer's own pins authenticate the code.
    report.check(CRYPTO, &crypto, &crypto_pins, AVX512, &KEYLESS);
    report.check(PARSE, &parse, &parse_pins, AVX2, &KEYLESS);
    report.check(FAT, &fat, &fat_pins, AVX512, &KEYLESS);

    // LMS: each package from its release leaf (0 crypto, 2 parse, 4 fat), and every fat slice.
    report.check(CRYPTO, &crypto, &lms, AVX512, &lms_leaf(0));
    report.check(PARSE, &parse, &lms, AVX2, &lms_leaf(2));
    for host in [AVX512, AVX2, NEON, WASM] {
        report.check(FAT, &fat, &lms, host, &lms_leaf(4));
    }

    // A forger who rewrites code and recomputes every digest is left with the signature.
    let forged_fat = forge(&fat, Some(AVX512.isa), Envelope::Updated)?;
    let forged_crypto = forge(&crypto, None, Envelope::Updated)?;
    let signature = Expect::Refuse("E_EMBED_LMS_SIGNATURE_INVALID");
    let pins = Expect::Refuse("E_EMBED_NPKG_SYMBOL_DIGEST_MISMATCH");
    let binding = Expect::Refuse("E_EMBED_LMS_BINDING_MISMATCH");
    report.check(
        "fat with AVX-512 code rewritten",
        &forged_fat,
        &lms,
        AVX512,
        &signature,
    );
    report.check(
        "fat with AVX-512 code rewritten",
        &forged_fat,
        &lms,
        AVX2,
        &signature,
    );
    report.check(
        "fat with AVX-512 code rewritten",
        &forged_fat,
        &fat_pins,
        AVX512,
        &pins,
    );
    report.check(
        "crypto with code rewritten",
        &forged_crypto,
        &lms,
        AVX512,
        &signature,
    );
    report.check(
        "crypto with code rewritten",
        &forged_crypto,
        &crypto_pins,
        AVX512,
        &pins,
    );

    // Left as signed, the envelope still describes the original package.
    let stale_fat = forge(&fat, Some(AVX512.isa), Envelope::AsSigned)?;
    let stale_crypto = forge(&crypto, None, Envelope::AsSigned)?;
    report.check(
        "fat with AVX-512 code rewritten, envelope as signed",
        &stale_fat,
        &lms,
        AVX512,
        &binding,
    );
    report.check(
        "crypto with code rewritten, envelope as signed",
        &stale_crypto,
        &lms,
        AVX512,
        &binding,
    );

    // Under any other key, nothing loads.
    report.check(
        &format!("{CRYPTO} under another key"),
        &crypto,
        &other_key,
        AVX512,
        &signature,
    );
    report.check(
        &format!("{PARSE} under another key"),
        &parse,
        &other_key,
        AVX2,
        &signature,
    );
    report.check(
        &format!("{FAT} under another key"),
        &fat,
        &other_key,
        AVX2,
        &signature,
    );

    Ok(report)
}

fn read(dir: &Path, rel: &str) -> Result<Vec<u8>, String> {
    std::fs::read(dir.join(rel)).map_err(|e| format!("{rel}: {e}"))
}

/// Keyless policy from a shipped `noble-pinned-spec-manifest/v2` file. The container `spec_id` is
/// a public label, so it is taken from the package; the per-symbol code pins authenticate.
fn keyless(dir: &Path, rel: &str, npkg: &[u8]) -> Result<EmbedAuthPolicy, String> {
    let text = std::fs::read_to_string(dir.join(rel)).map_err(|e| format!("{rel}: {e}"))?;
    parse_pinned_spec_manifest_for_embed(&text, digest_at(npkg, SPEC_ID)?)
        .map_err(|e| format!("{rel}: {} ({})", e.code, e.message))
}

fn lms_key(hex: &str) -> Result<LmsPublicKey, String> {
    LmsPublicKey::from_hex(hex).map_err(|e| format!("LMS public key: {e}"))
}

/// The same key with one bit of its Merkle root flipped: well formed, but a different key.
fn flip_last_nibble(hex: &str) -> Result<String, String> {
    let (head, last) = hex.split_at(hex.len().saturating_sub(1));
    let nibble = u8::from_str_radix(last, 16).map_err(|e| format!("LMS public key hex: {e}"))?;
    Ok(format!("{head}{:x}", nibble ^ 1))
}

fn digest_at(npkg: &[u8], at: usize) -> Result<[u8; 32], String> {
    npkg.get(at..at + 32)
        .and_then(|b| <[u8; 32]>::try_from(b).ok())
        .ok_or_else(|| format!("no 32-byte digest at header offset {at}"))
}

fn u64_at(bytes: &[u8], at: usize) -> Result<u64, String> {
    bytes
        .get(at..at + 8)
        .and_then(|b| <[u8; 8]>::try_from(b).ok())
        .map(u64::from_le_bytes)
        .ok_or_else(|| format!("no u64 at offset {at}"))
}

fn to_usize(v: u64) -> Result<usize, String> {
    usize::try_from(v).map_err(|_| format!("{v} does not fit in usize"))
}

fn json_usize(v: &Value, key: &str) -> Result<usize, String> {
    to_usize(
        v[key]
            .as_u64()
            .ok_or_else(|| format!("metadata field `{key}` is not a u64"))?,
    )
}

/// The byte range of a section whose `(offset, length)` pair sits at header offset `at`.
fn section(npkg: &[u8], at: usize) -> Result<Range<usize>, String> {
    let start = to_usize(u64_at(npkg, at)?)?;
    let end = start
        .checked_add(to_usize(u64_at(npkg, at + 8)?)?)
        .filter(|&end| end <= npkg.len())
        .ok_or_else(|| format!("section at header offset {at} runs past the file"))?;
    Ok(start..end)
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// Rewrite the start of one symbol to [`FORGED_CODE`], both in the executable text and in the
/// ELF that text was taken from, then recompute every digest that covers them: the symbol and
/// slice entries in the metadata, the fat payload directory, the header's section digests, the
/// matching fields of the approval envelope (with [`Envelope::Updated`]), and the header hash.
/// `slice` names the fat slice to rewrite; `None` rewrites a single-ISA package. Only the LMS
/// signature and the consumer's keyless pins are left as they were.
fn forge(npkg: &[u8], slice: Option<&str>, envelope: Envelope) -> Result<Vec<u8>, String> {
    let meta_r = section(npkg, METADATA)?;
    let payload_r = section(npkg, PAYLOAD)?;
    let exec_r = section(npkg, EXEC_TEXT)?;
    let approval_r = section(npkg, APPROVAL)?;
    let meta: Value =
        serde_json::from_slice(&npkg[meta_r.clone()]).map_err(|e| format!("metadata: {e}"))?;

    // The symbols to rewrite from, the slice's executable range, and the ELF it was taken from.
    let (symbols, slice_r, elf_r) = match slice {
        None => (&meta["symbols"], exec_r.clone(), payload_r.clone()),
        Some(isa) => {
            let entry = meta["isa_slices"]
                .as_array()
                .and_then(|all| all.iter().find(|s| s["isa_profile"] == isa))
                .ok_or_else(|| format!("no `{isa}` slice in the fat metadata"))?;
            let exec_at = exec_r.start + json_usize(entry, "exec_offset")?;
            let elf_at = payload_r.start + json_usize(entry, "payload_offset")?;
            (
                &entry["symbols"],
                exec_at..exec_at + json_usize(entry, "size_bytes")?,
                elf_at..elf_at + json_usize(entry, "payload_size_bytes")?,
            )
        }
    };
    let symbols = symbols
        .as_array()
        .filter(|s| !s.is_empty())
        .ok_or("metadata lists no symbols")?;
    let mut code_end = 0;
    for sym in symbols {
        code_end = code_end.max(json_usize(sym, "exec_offset")? + json_usize(sym, "size_bytes")?);
    }
    let sym_at = exec_r.start + json_usize(&symbols[0], "exec_offset")?;
    let sym_r = sym_at..sym_at + json_usize(&symbols[0], "size_bytes")?;
    let ranges = [
        sym_r.clone(),
        slice_r,
        exec_r.start..exec_r.start + code_end,
        elf_r.clone(),
        exec_r.clone(),
        payload_r.clone(),
    ];
    if ranges.iter().any(|r| r.end > npkg.len()) || sym_r.len() < FORGED_CODE.len() {
        return Err("symbol or slice range lies outside the package".into());
    }
    let old: Vec<[u8; 32]> = ranges
        .iter()
        .map(|r| *blake3::hash(&npkg[r.clone()]).as_bytes())
        .collect();

    // Rewrite the code in the executable text and at its one copy in the ELF.
    let original = &npkg[sym_r.clone()];
    let in_elf: Vec<usize> = npkg[elf_r.clone()]
        .windows(original.len())
        .enumerate()
        .filter_map(|(i, w)| (w == original).then_some(elf_r.start + i))
        .collect();
    let [elf_copy] = in_elf[..] else {
        return Err(format!(
            "the symbol's code occurs {} times in its ELF, expected once",
            in_elf.len()
        ));
    };
    let mut out = npkg.to_vec();
    out[sym_r.start..sym_r.start + FORGED_CODE.len()].copy_from_slice(&FORGED_CODE);
    out[elf_copy..elf_copy + FORGED_CODE.len()].copy_from_slice(&FORGED_CODE);

    // A fat payload lists each slice's ELF digest in its directory.
    if out[payload_r.clone()].starts_with(&NFAT_PAYLOAD_MAGIC) {
        let count = u32::from_le_bytes([
            out[payload_r.start + 8],
            out[payload_r.start + 9],
            out[payload_r.start + 10],
            out[payload_r.start + 11],
        ]);
        let dir_end = payload_r.start
            + NFAT_PAYLOAD_HEADER_SIZE
            + to_usize(u64::from(count))? * NFAT_SLICE_RECORD_SIZE;
        let new_elf = *blake3::hash(&out[elf_r.clone()]).as_bytes();
        let old_elf = old[3];
        let dir = out
            .get_mut(payload_r.start..dir_end)
            .ok_or("fat payload directory runs past the file")?;
        let hits: Vec<usize> = dir
            .windows(32)
            .enumerate()
            .filter_map(|(i, w)| (w == old_elf).then_some(i))
            .collect();
        let [at] = hits[..] else {
            return Err(format!(
                "the slice ELF digest occurs {} times in the fat directory, expected once",
                hits.len()
            ));
        };
        dir[at..at + 32].copy_from_slice(&new_elf);
    }
    let mut renames: Vec<(String, String)> = ranges
        .iter()
        .zip(&old)
        .map(|(r, before)| (hex(before), hex(blake3::hash(&out[r.clone()]).as_bytes())))
        .collect();

    // Metadata names the symbol, slice and ELF digests; the header covers the sections.
    let meta_text = rename(&npkg[meta_r.clone()], &renames)?;
    out[meta_r.clone()].copy_from_slice(&meta_text);
    renames.push((
        hex(&digest_at(npkg, METADATA_B3)?),
        hex(blake3::hash(&meta_text).as_bytes()),
    ));
    let payload_b3 = *blake3::hash(&out[payload_r]).as_bytes();
    if digest_at(npkg, ARTIFACT_B3)? != digest_at(npkg, PAYLOAD_B3)? {
        return Err("header artifact digest is not the payload digest".into());
    }
    out[ARTIFACT_B3..ARTIFACT_B3 + 32].copy_from_slice(&payload_b3);
    out[PAYLOAD_B3..PAYLOAD_B3 + 32].copy_from_slice(&payload_b3);
    out[METADATA_B3..METADATA_B3 + 32].copy_from_slice(blake3::hash(&meta_text).as_bytes());
    let exec_b3 = *blake3::hash(&out[exec_r]).as_bytes();
    out[EXEC_TEXT_B3..EXEC_TEXT_B3 + 32].copy_from_slice(&exec_b3);

    // The approval's digest fields are not secret: a forger can update them too.
    if let Envelope::Updated = envelope {
        let approval = rename(&npkg[approval_r.clone()], &renames)?;
        out[approval_r].copy_from_slice(&approval);
        out[APPROVAL_B3..APPROVAL_B3 + 32].copy_from_slice(blake3::hash(&approval).as_bytes());
    }
    let header_hash = *blake3::hash(&out[..NPKG_HEADER_HASH_COVERED]).as_bytes();
    out[NPKG_HEADER_HASH_COVERED..NPKG_HEADER_HASH_COVERED + 32].copy_from_slice(&header_hash);
    Ok(out)
}

/// Replace each old hex digest with its new one in a JSON section; digests keep their length.
fn rename(section: &[u8], renames: &[(String, String)]) -> Result<Vec<u8>, String> {
    let mut text = std::str::from_utf8(section)
        .map_err(|e| format!("section is not UTF-8: {e}"))?
        .to_owned();
    for (before, after) in renames {
        text = text.replace(before.as_str(), after);
    }
    Ok(text.into_bytes())
}
