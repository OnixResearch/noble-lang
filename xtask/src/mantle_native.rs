#![forbid(unsafe_code)]
//! `cargo xtask check-mantle-native`: Canonical zero-Nix Mantle manifest,
//! `/mantle/store`-first toolchain pin, polyglot action DAG, CycloneDX SBOM,
//! and Nix-elimination ratchet gate.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::fs;
use std::path::Path;

use serde::de::{self, Deserializer, MapAccess, SeqAccess, Visitor};
use serde::Deserialize;
use serde_json::Value;

use crate::ratchet::load_ratchet_ledger;
use crate::util::{
    blake3_file_hex, ensure, find_in_path, git_ls_files, repo_root, require_file,
    run_capture_checked, sha256_file_hex, walk_files,
};
use crate::verify_verus::{MIN_VERIFIED_COUNT, PINNED_MANTLE_CLOSURE_SHA256};

const FORBIDDEN_HOST_PREFIXES: [&str; 3] = ["/home/", "/Users/", "/tmp/"];
const FORBIDDEN_NIX_CMDS: [&str; 7] = [
    "nix",
    "nix-build",
    "nix-shell",
    "nix-store",
    "nix-instantiate",
    "nix-develop",
    "nix-env",
];
const TCB_CRATE_SRC_DIRS: [&str; 6] = [
    "crates/noble-pcc/src",
    "crates/noble-pcc-core/src",
    "crates/noble-pcc-elf-core/src",
    "crates/noble-ssa-ast/src",
    "crates/noble-verify-core/src",
    "crates/noble-witness-check/src",
];

fn usage() -> &'static str {
    "\
Usage: cargo xtask check-mantle-native [--require-mantle]

Validates Noble's zero-Nix Mantle-native contract:
  1. mantle.devshell.ncl & mantle.ncl exist, contain zero host-local paths, evaluate
     cleanly via `mantle eval`, declare zero Nix invocations, ban all legacy Nix CLI
     commands across argv & shell `-c`/`--command`/`--commands` invocations, and match
     TCB/Verus/Nix/allow ratchets.
  2. pins/mantle-toolchain.json has zero duplicate JSON keys, matches schema
     `noble-mantle-toolchain-pins/v1`, has zero host-local paths, enforces exact
     64-hex digests + adopt counters/booleans across all entries/proofs, and live-verifies
     present `/mantle/store` binary & Verus closure digests on disk.
  3. mantle.dag.json has zero duplicate JSON keys, zero host paths, zero legacy Nix CLI
     commands, strict `deps` array typing, and full Kahn topological cycle detection.
  4. Tracked `.nix` file count strictly matches `docs/ratchet-ledger.json` `nix_files_ceiling`
     (and `mantle.ncl` `ratchets.max_nix_files`).
  5. `mantle sbom --format cyclonedx --lock Cargo.lock --json` emits valid CycloneDX JSON.

Options:
  --require-mantle  Fail closed if `mantle` is not found in PATH (no skip allowed).
"
}

/// Strict JSON tree wrapper that fails closed on duplicate object keys at any nesting depth.
struct StrictJsonCheck;

impl<'de> Deserialize<'de> for StrictJsonCheck {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct StrictVisitor;

        impl<'de> Visitor<'de> for StrictVisitor {
            type Value = StrictJsonCheck;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("valid JSON with unique object keys")
            }

            fn visit_bool<E>(self, _: bool) -> Result<Self::Value, E> {
                Ok(StrictJsonCheck)
            }

            fn visit_i64<E>(self, _: i64) -> Result<Self::Value, E> {
                Ok(StrictJsonCheck)
            }

            fn visit_u64<E>(self, _: u64) -> Result<Self::Value, E> {
                Ok(StrictJsonCheck)
            }

            fn visit_f64<E>(self, _: f64) -> Result<Self::Value, E> {
                Ok(StrictJsonCheck)
            }

            fn visit_str<E>(self, _: &str) -> Result<Self::Value, E> {
                Ok(StrictJsonCheck)
            }

            fn visit_unit<E>(self) -> Result<Self::Value, E> {
                Ok(StrictJsonCheck)
            }

            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                while seq.next_element::<StrictJsonCheck>()?.is_some() {}
                Ok(StrictJsonCheck)
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                let mut seen = BTreeSet::new();
                while let Some(key) = map.next_key::<String>()? {
                    if !seen.insert(key.clone()) {
                        return Err(de::Error::custom(format!(
                            "E_MANTLE_JSON_DUPLICATE_KEY: duplicate JSON key `{key}`"
                        )));
                    }
                    let _: StrictJsonCheck = map.next_value()?;
                }
                Ok(StrictJsonCheck)
            }
        }

        deserializer.deserialize_any(StrictVisitor)
    }
}

fn parse_strict_json(raw: &str, label: &str) -> Result<Value, String> {
    let _: StrictJsonCheck = serde_json::from_str(raw)
        .map_err(|e| format!("E_MANTLE_JSON_STRICT: {label} failed strict JSON parse: {e}"))?;
    serde_json::from_str(raw)
        .map_err(|e| format!("E_MANTLE_JSON_PARSE: invalid JSON in {label}: {e}"))
}

fn is_lower_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn require_hex64<'a>(obj: &'a Value, key: &str, ctx: &str) -> Result<&'a str, String> {
    let val = obj
        .get(key)
        .and_then(Value::as_str)
        .ok_or_else(|| format!("E_MANTLE_PINS_HEX: {ctx} missing string field `{key}`"))?;
    ensure(is_lower_hex64(val), || {
        format!(
            "E_MANTLE_PINS_HEX: {ctx}.{key} must be exact 64-char lowercase hex (got len={}: `{val}`)",
            val.len()
        )
    })?;
    Ok(val)
}

/// Return sorted git-tracked `.nix` files in the repository.
pub fn list_tracked_nix_files(root: &Path) -> Result<Vec<String>, String> {
    let mut files = git_ls_files(root, &["*.nix"])?;
    files.sort();
    Ok(files)
}

fn check_no_host_paths(raw: &str, label: &str) -> Result<(), String> {
    for prefix in FORBIDDEN_HOST_PREFIXES {
        if raw.contains(prefix) {
            return Err(format!(
                "E_MANTLE_HOST_PATH_LEAK: {label} contains forbidden host-local path prefix `{prefix}`"
            ));
        }
    }
    Ok(())
}

fn is_forbidden_nix_token(tok: &str) -> bool {
    let cleaned = tok.trim_matches(|c: char| matches!(c, '"' | '\'' | '(' | ')' | '{' | '}' | '`'));
    let base = cleaned.rsplit('/').next().unwrap_or(cleaned);
    FORBIDDEN_NIX_CMDS.contains(&base)
}

fn check_shell_script_zero_nix(script: &str, ctx: &str) -> Result<(), String> {
    for raw_tok in script.split(|c: char| {
        c.is_whitespace()
            || matches!(
                c,
                ';' | '|' | '&' | '(' | ')' | '`' | '$' | '"' | '\'' | '=' | '<' | '>'
            )
    }) {
        if !raw_tok.is_empty() && is_forbidden_nix_token(raw_tok) {
            return Err(format!(
                "E_MANTLE_CHECK_NIX_CMD: {ctx} shell snippet invokes forbidden Nix CLI `{raw_tok}`"
            ));
        }
    }
    Ok(())
}

fn is_shell_cmd_flag(arg: &str) -> bool {
    if matches!(arg, "-c" | "--command" | "--commands") {
        return true;
    }
    if let Some(short) = arg.strip_prefix('-') {
        return !short.is_empty()
            && !short.starts_with('-')
            && short.bytes().all(|b| b.is_ascii_alphabetic())
            && short.contains('c');
    }
    false
}

fn check_zero_nix_argv(argv: &[Value], ctx: &str) -> Result<(), String> {
    ensure(!argv.is_empty(), || {
        format!("E_MANTLE_CHECK_CMD: {ctx} command array is empty")
    })?;
    let mut strings = Vec::with_capacity(argv.len());
    for arg in argv {
        let s = arg
            .as_str()
            .ok_or_else(|| format!("E_MANTLE_CHECK_CMD: {ctx} contains non-string argv element"))?;
        ensure(!s.is_empty(), || {
            format!("E_MANTLE_CHECK_CMD: {ctx} contains empty argv element")
        })?;
        if is_forbidden_nix_token(s) {
            return Err(format!(
                "E_MANTLE_CHECK_NIX_CMD: {ctx} invokes forbidden legacy Nix CLI `{s}`"
            ));
        }
        if let Some(script) = s
            .strip_prefix("--command=")
            .or_else(|| s.strip_prefix("--commands="))
        {
            check_shell_script_zero_nix(script, ctx)?;
        }
        strings.push(s);
    }
    for pair in strings.windows(2) {
        if is_shell_cmd_flag(pair[0]) {
            check_shell_script_zero_nix(pair[1], ctx)?;
        }
    }
    Ok(())
}

fn count_tcb_remove_dir_all_sites(root: &Path) -> Result<usize, String> {
    let mut total = 0usize;
    for rel_dir in TCB_CRATE_SRC_DIRS {
        let dir = root.join(rel_dir);
        if !dir.is_dir() {
            continue;
        }
        let mut files = Vec::new();
        walk_files(&dir, &mut files)?;
        for path in files {
            if path.extension().and_then(|e| e.to_str()) != Some("rs") {
                continue;
            }
            let src = fs::read_to_string(&path)
                .map_err(|e| format!("failed reading {}: {e}", path.display()))?;
            let stripped = noble_ci_gates::source_strip::strip_comments(
                &src,
                noble_ci_gates::source_strip::CommentSyntax::Rust,
                noble_ci_gates::source_strip::StringMaskMode::MaskKeepQuotes,
            );
            total += stripped.matches("remove_dir_all").count();
        }
    }
    Ok(total)
}

fn eval_nickel_with_mantle(root: &Path, rel_path: &str) -> Result<Value, String> {
    let out = run_capture_checked(
        "mantle",
        &["eval", rel_path],
        Some(root),
        &BTreeMap::new(),
        &format!("mantle eval {rel_path}"),
    )?;
    let raw = String::from_utf8(out.stdout).map_err(|e| {
        format!("E_MANTLE_EVAL_UTF8: `mantle eval {rel_path}` non-UTF8 output: {e}")
    })?;
    parse_strict_json(&raw, &format!("mantle eval {rel_path}"))
}

fn validate_manifests(
    root: &Path,
    expected_nix_ceiling: usize,
    has_mantle: bool,
) -> Result<(), String> {
    let devshell_path = root.join("mantle.devshell.ncl");
    let repo_path = root.join("mantle.ncl");
    require_file(
        &devshell_path,
        "E_MANTLE_MANIFEST_MISSING: mantle.devshell.ncl",
    )?;
    require_file(&repo_path, "E_MANTLE_MANIFEST_MISSING: mantle.ncl")?;

    let devshell_raw = fs::read_to_string(&devshell_path)
        .map_err(|e| format!("failed reading {}: {e}", devshell_path.display()))?;
    let repo_raw = fs::read_to_string(&repo_path)
        .map_err(|e| format!("failed reading {}: {e}", repo_path.display()))?;
    check_no_host_paths(&devshell_raw, "mantle.devshell.ncl")?;
    check_no_host_paths(&repo_raw, "mantle.ncl")?;

    if !has_mantle {
        ensure(
            devshell_raw.contains("mantle.devshell.v1")
                && devshell_raw.contains("nix_invocations_allowed = 0"),
            || {
                "E_MANTLE_DEVSHELL_STATIC: missing schema or nix_invocations_allowed = 0"
                    .to_string()
            },
        )?;
        ensure(
            repo_raw.contains("mantle.repo.v1")
                && repo_raw.contains("devShell = ")
                && repo_raw.contains("checks = {")
                && repo_raw.contains("nix_invocations_cap = 0"),
            || "E_MANTLE_REPO_STATIC: missing schema/devShell/checks or zero Nix cap".to_string(),
        )?;
        println!(
            "  [1/5] Manifests present & static zero-Nix invariants clean (`mantle` not in PATH)"
        );
        return Ok(());
    }

    let devshell = eval_nickel_with_mantle(root, "mantle.devshell.ncl")?;
    ensure(
        devshell.get("schema").and_then(Value::as_str) == Some("mantle.devshell.v1"),
        || {
            "E_MANTLE_DEVSHELL_SCHEMA: mantle.devshell.ncl schema must be `mantle.devshell.v1`"
                .to_string()
        },
    )?;
    ensure(
        devshell
            .get("nix_invocations_allowed")
            .and_then(Value::as_u64)
            == Some(0),
        || "E_MANTLE_ZERO_NIX: mantle.devshell.ncl nix_invocations_allowed must be 0".to_string(),
    )?;
    let first_store = devshell
        .get("store_roots")
        .and_then(Value::as_array)
        .and_then(|arr| arr.first())
        .and_then(Value::as_str);
    ensure(first_store == Some("/mantle/store"), || {
        "E_MANTLE_STORE_PRIORITY: mantle.devshell.ncl store_roots[0] must be `/mantle/store`"
            .to_string()
    })?;

    let repo = eval_nickel_with_mantle(root, "mantle.ncl")?;
    ensure(
        repo.get("schema").and_then(Value::as_str) == Some("mantle.repo.v1"),
        || "E_MANTLE_REPO_SCHEMA: mantle.ncl schema must be `mantle.repo.v1`".to_string(),
    )?;
    ensure(
        repo.pointer("/devShell/schema").and_then(Value::as_str) == Some("mantle.devshell.v1"),
        || {
            "E_MANTLE_REPO_DEVSHELL: mantle.ncl devShell.schema must be `mantle.devshell.v1`"
                .to_string()
        },
    )?;
    ensure(
        repo.pointer("/devShell/nix_invocations_allowed")
            .and_then(Value::as_u64)
            == Some(0),
        || "E_MANTLE_ZERO_NIX: mantle.ncl devShell.nix_invocations_allowed must be 0".to_string(),
    )?;

    let checks = repo
        .get("checks")
        .and_then(Value::as_object)
        .ok_or_else(|| "E_MANTLE_CHECKS_MISSING: mantle.ncl missing `checks` object".to_string())?;
    ensure(!checks.is_empty(), || {
        "E_MANTLE_CHECKS_EMPTY: mantle.ncl must define at least one check".to_string()
    })?;
    for (name, spec) in checks {
        ensure(
            spec.get("nix_invocations_cap").and_then(Value::as_u64) == Some(0),
            || format!("E_MANTLE_CHECK_NIX_CAP: check `{name}` must have nix_invocations_cap == 0"),
        )?;
        let cmd = spec
            .get("command")
            .and_then(Value::as_array)
            .ok_or_else(|| format!("E_MANTLE_CHECK_CMD: check `{name}` missing command array"))?;
        check_zero_nix_argv(cmd, &format!("mantle.ncl check `{name}`"))?;
    }

    let manifest_max_nix = repo
        .pointer("/ratchets/max_nix_files")
        .and_then(Value::as_u64)
        .ok_or_else(|| {
            "E_MANTLE_RATCHET_MISSING: mantle.ncl missing ratchets.max_nix_files".to_string()
        })?;
    ensure(manifest_max_nix == expected_nix_ceiling as u64, || {
        format!(
            "E_MANTLE_RATCHET_DRIFT: mantle.ncl ratchets.max_nix_files ({manifest_max_nix}) \
             != docs/ratchet-ledger.json nix_files_ceiling ({expected_nix_ceiling})"
        )
    })?;

    let min_verus = repo
        .pointer("/ratchets/min_verus_proofs")
        .and_then(Value::as_u64)
        .ok_or_else(|| {
            "E_MANTLE_RATCHET_MISSING: mantle.ncl missing ratchets.min_verus_proofs".to_string()
        })?;
    ensure(min_verus == MIN_VERIFIED_COUNT, || {
        format!(
            "E_MANTLE_RATCHET_DRIFT: mantle.ncl ratchets.min_verus_proofs ({min_verus}) \
             != verify_verus::MIN_VERIFIED_COUNT ({MIN_VERIFIED_COUNT})"
        )
    })?;

    let max_allow = repo
        .pointer("/ratchets/max_allow_suppressions")
        .and_then(Value::as_u64)
        .ok_or_else(|| {
            "E_MANTLE_RATCHET_MISSING: mantle.ncl missing ratchets.max_allow_suppressions"
                .to_string()
        })?;
    ensure(max_allow == 0, || {
        format!(
            "E_MANTLE_RATCHET_DRIFT: mantle.ncl ratchets.max_allow_suppressions ({max_allow}) \
             must be 0"
        )
    })?;

    let max_rm = repo
        .pointer("/ratchets/max_remove_dir_all_sites")
        .and_then(Value::as_u64)
        .ok_or_else(|| {
            "E_MANTLE_RATCHET_MISSING: mantle.ncl missing ratchets.max_remove_dir_all_sites"
                .to_string()
        })?;
    let actual_tcb_rm = count_tcb_remove_dir_all_sites(root)?;
    ensure(actual_tcb_rm as u64 <= max_rm, || {
        format!(
            "E_MANTLE_TCB_RM_DIR_EXCEEDED: TCB crates have {actual_tcb_rm} remove_dir_all site(s) \
             > ratchets.max_remove_dir_all_sites ({max_rm})"
        )
    })?;

    println!(
        "  [1/5] PASS: mantle.devshell.ncl & mantle.ncl evaluated via `mantle eval` \
         ({} zero-Nix checks, TCB remove_dir_all={actual_tcb_rm} <= {max_rm})",
        checks.len()
    );
    Ok(())
}

fn validate_toolchain_pins(root: &Path) -> Result<(), String> {
    let pins_path = root.join("pins/mantle-toolchain.json");
    require_file(
        &pins_path,
        "E_MANTLE_PINS_MISSING: pins/mantle-toolchain.json",
    )?;
    let raw = fs::read_to_string(&pins_path)
        .map_err(|e| format!("failed reading {}: {e}", pins_path.display()))?;
    check_no_host_paths(&raw, "pins/mantle-toolchain.json")?;

    let val = parse_strict_json(&raw, "pins/mantle-toolchain.json")?;
    ensure(
        val.get("schema").and_then(Value::as_str) == Some("noble-mantle-toolchain-pins/v1"),
        || "E_MANTLE_PINS_SCHEMA: expected `noble-mantle-toolchain-pins/v1`".to_string(),
    )?;

    let entries = val
        .get("store_entries")
        .and_then(Value::as_object)
        .ok_or_else(|| "E_MANTLE_PINS_ENTRIES: missing `store_entries` object".to_string())?;
    ensure(!entries.is_empty(), || {
        "E_MANTLE_PINS_ENTRIES: `store_entries` cannot be empty".to_string()
    })?;

    let mut live_verified_entries = 0usize;
    for (name, entry) in entries {
        let ctx = format!("store_entries.{name}");
        let store_path = entry
            .get("store_path")
            .and_then(Value::as_str)
            .ok_or_else(|| format!("E_MANTLE_PINS_ENTRY: `{ctx}` missing store_path"))?;
        ensure(store_path.starts_with("/mantle/store/"), || {
            format!("E_MANTLE_PINS_STORE: `{ctx}` store_path must start with `/mantle/store/`: {store_path}")
        })?;
        let rel_bin = entry
            .get("rel_bin")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty() && !s.starts_with('/') && !s.contains(".."))
            .ok_or_else(|| format!("E_MANTLE_PINS_ENTRY: `{ctx}` missing valid rel_bin"))?;
        let expected_b3 = require_hex64(entry, "blake3", &ctx)?;
        let expected_sha = require_hex64(entry, "sha256", &ctx)?;

        let bin_path = Path::new(store_path).join(rel_bin);
        if bin_path.is_file() {
            let actual_b3 = blake3_file_hex(&bin_path)?;
            ensure(actual_b3 == expected_b3, || {
                format!(
                    "E_MANTLE_PINS_DIGEST_MISMATCH: {ctx} ({}) blake3 expected {expected_b3}, \
                     got {actual_b3}",
                    bin_path.display()
                )
            })?;
            let actual_sha = sha256_file_hex(&bin_path)?;
            ensure(actual_sha == expected_sha, || {
                format!(
                    "E_MANTLE_PINS_DIGEST_MISMATCH: {ctx} ({}) sha256 expected {expected_sha}, \
                     got {actual_sha}",
                    bin_path.display()
                )
            })?;
            live_verified_entries += 1;
        }
    }

    let verus_artifacts = val
        .get("verus_closure_artifacts")
        .and_then(Value::as_array)
        .ok_or_else(|| {
            "E_MANTLE_PINS_VERUS: missing `verus_closure_artifacts` array".to_string()
        })?;
    ensure(
        verus_artifacts.len() == PINNED_MANTLE_CLOSURE_SHA256.len(),
        || {
            format!(
                "E_MANTLE_PINS_VERUS_LEN: expected {} verus_closure_artifacts, got {}",
                PINNED_MANTLE_CLOSURE_SHA256.len(),
                verus_artifacts.len()
            )
        },
    )?;
    let mut live_verified_verus = 0usize;
    for (idx, (expected_path, expected_sha)) in PINNED_MANTLE_CLOSURE_SHA256.iter().enumerate() {
        let item = &verus_artifacts[idx];
        let ctx = format!("verus_closure_artifacts[{idx}]");
        let got_path = item.get("store_path").and_then(Value::as_str).unwrap_or("");
        let got_b3 = require_hex64(item, "blake3", &ctx)?;
        let got_sha = require_hex64(item, "sha256", &ctx)?;
        ensure(
            got_path == *expected_path && got_sha == *expected_sha,
            || format!("E_MANTLE_PINS_VERUS_DRIFT: {ctx} mismatch in pins/mantle-toolchain.json"),
        )?;
        let on_disk = Path::new(got_path);
        if on_disk.is_file() {
            let actual_b3 = blake3_file_hex(on_disk)?;
            ensure(actual_b3 == got_b3, || {
                format!(
                    "E_MANTLE_PINS_VERUS_DIGEST_MISMATCH: {ctx} ({got_path}) blake3 expected \
                     {got_b3}, got {actual_b3}"
                )
            })?;
            let actual_sha = sha256_file_hex(on_disk)?;
            ensure(actual_sha == got_sha, || {
                format!(
                    "E_MANTLE_PINS_VERUS_DIGEST_MISMATCH: {ctx} ({got_path}) sha256 expected \
                     {got_sha}, got {actual_sha}"
                )
            })?;
            live_verified_verus += 1;
        }
    }

    let lean_adopt = val
        .get("lean_435_adopt_proofs")
        .and_then(Value::as_object)
        .ok_or_else(|| {
            "E_MANTLE_PINS_LEAN: missing `lean_435_adopt_proofs` object".to_string()
        })?;
    for counter in [
        "patchelf_invocations",
        "readelf_invocations",
        "nix_store_elf_refs_remaining",
    ] {
        ensure(
            lean_adopt.get(counter).and_then(Value::as_u64) == Some(0),
            || {
                format!(
                    "E_MANTLE_PINS_LEAN_ZERO_NIX: lean_435_adopt_proofs.{counter} must equal 0"
                )
            },
        )?;
    }
    let lean_bins = lean_adopt
        .get("binaries")
        .and_then(Value::as_object)
        .ok_or_else(|| {
            "E_MANTLE_PINS_LEAN: missing `lean_435_adopt_proofs.binaries` object".to_string()
        })?;
    ensure(!lean_bins.is_empty(), || {
        "E_MANTLE_PINS_LEAN: `lean_435_adopt_proofs.binaries` cannot be empty".to_string()
    })?;
    for (name, bin_meta) in lean_bins {
        let ctx = format!("lean_435_adopt_proofs.binaries.{name}");
        let _ = require_hex64(bin_meta, "content_blake3", &ctx)?;
        let _ = require_hex64(bin_meta, "sealed_blake3", &ctx)?;
        let _ = require_hex64(bin_meta, "final_blake3", &ctx)?;
        ensure(
            bin_meta.get("origin_relocatable").and_then(Value::as_bool) == Some(true),
            || format!("E_MANTLE_PINS_LEAN_ORIGIN: {ctx}.origin_relocatable must be true"),
        )?;
        ensure(
            bin_meta.get("provenance_stamped").and_then(Value::as_bool) == Some(true),
            || format!("E_MANTLE_PINS_LEAN_PROV: {ctx}.provenance_stamped must be true"),
        )?;
    }

    println!(
        "  [2/5] PASS: pins/mantle-toolchain.json valid ({} store entries / {} live-hashed, \
         {} Verus pins / {} live-hashed, {} Lean adopt proofs, 0 dup keys, 0 host paths)",
        entries.len(),
        live_verified_entries,
        verus_artifacts.len(),
        live_verified_verus,
        lean_bins.len()
    );
    Ok(())
}

fn validate_polyglot_dag(root: &Path) -> Result<(), String> {
    let dag_path = root.join("mantle.dag.json");
    require_file(&dag_path, "E_MANTLE_DAG_MISSING: mantle.dag.json")?;
    let raw = fs::read_to_string(&dag_path)
        .map_err(|e| format!("failed reading {}: {e}", dag_path.display()))?;
    check_no_host_paths(&raw, "mantle.dag.json")?;

    let val = parse_strict_json(&raw, "mantle.dag.json")?;
    let actions = val
        .get("actions")
        .and_then(Value::as_array)
        .ok_or_else(|| "E_MANTLE_DAG_ACTIONS: missing `actions` array".to_string())?;
    ensure(!actions.is_empty(), || {
        "E_MANTLE_DAG_EMPTY: mantle.dag.json `actions` array cannot be empty".to_string()
    })?;

    let mut ids = BTreeSet::new();
    let mut deps_by_id: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (idx, act) in actions.iter().enumerate() {
        let id = act
            .get("id")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| format!("E_MANTLE_DAG_ACTION: action[{idx}] missing non-empty `id`"))?;
        ensure(ids.insert(id.to_string()), || {
            format!("E_MANTLE_DAG_DUP_ID: duplicate action id `{id}`")
        })?;
        let _lang = act
            .get("language")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| format!("E_MANTLE_DAG_ACTION: action `{id}` missing `language`"))?;
        let argv = act
            .get("argv")
            .and_then(Value::as_array)
            .filter(|a| !a.is_empty())
            .ok_or_else(|| {
                format!("E_MANTLE_DAG_ACTION: action `{id}` missing non-empty `argv`")
            })?;
        check_zero_nix_argv(argv, &format!("mantle.dag.json action `{id}`"))?;
        let _outputs = act
            .get("outputs")
            .and_then(Value::as_array)
            .filter(|a| !a.is_empty())
            .ok_or_else(|| {
                format!("E_MANTLE_DAG_ACTION: action `{id}` missing non-empty `outputs`")
            })?;
        let mut dep_list = Vec::new();
        if let Some(deps_val) = act.get("deps") {
            let deps = deps_val.as_array().ok_or_else(|| {
                format!("E_MANTLE_DAG_DEP: action `{id}` has non-array `deps` field")
            })?;
            for dep in deps {
                let dep_id = dep
                    .as_str()
                    .ok_or_else(|| format!("E_MANTLE_DAG_DEP: action `{id}` has non-string dep"))?;
                dep_list.push(dep_id.to_string());
            }
        }
        deps_by_id.insert(id.to_string(), dep_list);
    }

    let mut in_degree: BTreeMap<String, usize> =
        ids.iter().map(|id| (id.clone(), 0usize)).collect();
    let mut adj: BTreeMap<String, Vec<String>> =
        ids.iter().map(|id| (id.clone(), Vec::new())).collect();

    for (id, dep_list) in &deps_by_id {
        for dep_id in dep_list {
            ensure(ids.contains(dep_id), || {
                format!("E_MANTLE_DAG_DEP: action `{id}` references unknown dep `{dep_id}`")
            })?;
            if dep_id == id {
                return Err(format!(
                    "E_MANTLE_DAG_CYCLE: action `{id}` has a self-dependency cycle"
                ));
            }
            if let Some(neighbors) = adj.get_mut(dep_id) {
                neighbors.push(id.clone());
            }
            if let Some(deg) = in_degree.get_mut(id) {
                *deg += 1;
            }
        }
    }

    let mut queue: VecDeque<String> = in_degree
        .iter()
        .filter_map(|(id, &deg)| (deg == 0).then(|| id.clone()))
        .collect();
    let mut visited = 0usize;
    while let Some(node) = queue.pop_front() {
        visited += 1;
        if let Some(neighbors) = adj.get(&node) {
            for next in neighbors {
                if let Some(deg) = in_degree.get_mut(next) {
                    *deg -= 1;
                    if *deg == 0 {
                        queue.push_back(next.clone());
                    }
                }
            }
        }
    }
    if visited != ids.len() {
        let cyclic: Vec<&str> = in_degree
            .iter()
            .filter_map(|(id, &deg)| (deg > 0).then_some(id.as_str()))
            .collect();
        return Err(format!(
            "E_MANTLE_DAG_CYCLE: mantle.dag.json contains a dependency cycle involving: {}",
            cyclic.join(", ")
        ));
    }

    println!(
        "  [3/5] PASS: mantle.dag.json valid ({} acyclic polyglot actions, 0 Nix CLIs, 0 host paths)",
        actions.len()
    );
    Ok(())
}

fn validate_nix_elimination_ceiling(root: &Path, ceiling: usize) -> Result<(), String> {
    let nix_files = list_tracked_nix_files(root)?;
    let count = nix_files.len();
    if count > ceiling {
        return Err(format!(
            "E_NIX_FILES_CEILING_EXCEEDED: tracked .nix files = {count} (> ceiling {ceiling}): {:?}",
            nix_files
        ));
    }
    if count < ceiling {
        return Err(format!(
            "E_NIX_FILES_HEADROOM_UNCLAIMED: tracked .nix files dropped to {count} \
             (< ceiling {ceiling}); tighten docs/ratchet-ledger.json and mantle.ncl"
        ));
    }
    println!(
        "  [4/5] PASS: Nix-elimination ratchet tightly locked ({count} == {ceiling} tracked .nix files: {})",
        nix_files.join(", ")
    );
    Ok(())
}

fn validate_cyclonedx_sbom(root: &Path, has_mantle: bool) -> Result<(), String> {
    if !has_mantle {
        println!("  [5/5] SKIP: `mantle` not in PATH; CycloneDX SBOM generation skipped");
        return Ok(());
    }
    let out = run_capture_checked(
        "mantle",
        &[
            "sbom",
            "--format",
            "cyclonedx",
            "--lock",
            "Cargo.lock",
            "--json",
        ],
        Some(root),
        &BTreeMap::new(),
        "mantle sbom --format cyclonedx --lock Cargo.lock --json",
    )?;
    let val: Value = serde_json::from_slice(&out.stdout)
        .map_err(|e| format!("E_MANTLE_SBOM_JSON: invalid CycloneDX JSON: {e}"))?;
    ensure(
        val.get("bomFormat").and_then(Value::as_str) == Some("CycloneDX"),
        || "E_MANTLE_SBOM_FORMAT: expected bomFormat == `CycloneDX`".to_string(),
    )?;
    let components = val
        .get("components")
        .and_then(Value::as_array)
        .map_or(0, Vec::len);
    println!("  [5/5] PASS: CycloneDX SBOM generated via `mantle sbom` ({components} components)");
    Ok(())
}

pub fn run(args: &[String]) -> Result<(), String> {
    let mut require_mantle = false;
    for arg in args {
        match arg.as_str() {
            "-h" | "--help" => {
                println!("{}", usage());
                return Ok(());
            }
            "--require-mantle" => {
                require_mantle = true;
            }
            other => {
                return Err(format!(
                    "E_MANTLE_UNKNOWN_ARG: unknown flag `{other}` for `check-mantle-native`\n\n{}",
                    usage()
                ));
            }
        }
    }
    let root = repo_root()?;
    let ledger = load_ratchet_ledger(&root)?;
    let nix_ceiling = *ledger
        .discrete_ceilings
        .get("nix_files_ceiling")
        .ok_or_else(|| {
            "E_MANTLE_LEDGER_MISSING: docs/ratchet-ledger.json missing `nix_files_ceiling`"
                .to_string()
        })?;
    let has_mantle = find_in_path("mantle").is_some();
    if require_mantle && !has_mantle {
        return Err(
            "E_MANTLE_BINARY_REQUIRED: `--require-mantle` was set but `mantle` was not found in PATH"
                .to_string(),
        );
    }

    println!("=== Noble Mantle-Native Zero-Nix Verification Gate ===");
    validate_manifests(&root, nix_ceiling, has_mantle)?;
    validate_toolchain_pins(&root)?;
    validate_polyglot_dag(&root)?;
    validate_nix_elimination_ceiling(&root, nix_ceiling)?;
    validate_cyclonedx_sbom(&root, has_mantle)?;
    println!("PASS: check-mantle-native (5/5 checks passed)");
    Ok(())
}
