#![forbid(unsafe_code)]
//! `cargo xtask readme`: renders facts derived from the tree into marked regions of the docs.
//!
//! A region is `<!-- gen:KEY -->VALUE<!-- /gen -->`. The text between the markers is owned by
//! this module: `cargo xtask readme` rewrites it, and `cargo xtask readme --check` fails when it
//! differs from what the tree says. Everything outside a region is hand-written and is copied
//! through byte for byte.
//!
//! Markers are matched in the raw text, code spans included, so a doc listed in
//! [`GENERATED_DOC_PATHS`] cannot quote the marker syntax literally.
//!
//! Each fact has exactly one source: the TCB footprint report, the reviewed Verus property pins,
//! the proof directory, the `noble-pcc` line-count ceiling, or the admitter facade's sources. A
//! key the renderer does not know is an error, so a region can never hold a figure that nothing
//! checks.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use noble_ci_gates::tcb_footprint::build_tcb_footprint_report;

use crate::hygiene::PCC_PROD_LOC_CEILING;
use crate::public_release::{collect_live_docs_metrics, format_with_commas};
use crate::util::repo_root;

/// Docs whose marked regions are rendered and checked.
pub const GENERATED_DOC_PATHS: &[&str] = &["README.md"];

/// Facts every generated doc must carry in a region. These are the figures Gate 16 looks for, so
/// they cannot be dropped from a doc or retyped by hand outside a region without failing the check.
pub const REQUIRED_KEYS: &[&str] = &[
    "verus.obligations-verified",
    "verus.spec-fns",
    "verus.consts",
    "lean.files",
    "loc.noble-pcc-ceiling",
];

const OPEN_PREFIX: &str = "<!-- gen:";
const OPEN_SUFFIX: &str = " -->";
const CLOSE: &str = "<!-- /gen -->";
const MAX_KEY_LEN: usize = 64;
const PCC_SELF_SRC: &str = "tools/noble-pcc-self/src";

/// Every renderable fact, keyed by the name used in a region marker.
pub type Facts = BTreeMap<&'static str, String>;

/// One marked region of a doc.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Region<'a> {
    pub key: &'a str,
    pub value: &'a str,
    /// 1-indexed line of the opening marker.
    pub line: usize,
    value_start: usize,
    value_end: usize,
}

/// Result of rendering one doc.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RenderedDoc {
    pub text: String,
    pub region_count: usize,
    /// One message per region whose text differed from the tree.
    pub stale: Vec<String>,
}

fn line_of(text: &str, offset: usize) -> usize {
    text.as_bytes()
        .iter()
        .take(offset)
        .filter(|&&b| b == b'\n')
        .count()
        + 1
}

fn is_valid_key(key: &str) -> bool {
    !key.is_empty()
        && key.len() <= MAX_KEY_LEN
        && key
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'.' || b == b'-')
}

/// Code lines of the standalone admitter facade: lines in `src/*.rs` that are neither blank nor
/// `//` comments.
///
/// This is the definition the facade's own ceiling test enforces
/// (`minimal_tcb_loc_and_zero_dep_gate` in `tools/noble-pcc-self/tests/minimal_admitter_parity.rs`),
/// so the rendered figure is the one that test compares against its limit. It is not the footprint
/// report's production-LOC count, which keeps comments and blank lines.
fn pcc_self_code_lines(root: &Path) -> Result<usize, String> {
    let dir = root.join(PCC_SELF_SRC);
    let entries =
        fs::read_dir(&dir).map_err(|e| format!("read_dir {} failed: {e}", dir.display()))?;
    let mut code_lines = 0usize;
    for entry in entries {
        let path = entry
            .map_err(|e| format!("read_dir {} failed: {e}", dir.display()))?
            .path();
        if path.extension().and_then(|s| s.to_str()) != Some("rs") {
            continue;
        }
        let src = fs::read_to_string(&path)
            .map_err(|e| format!("failed reading {}: {e}", path.display()))?;
        code_lines += src
            .lines()
            .filter(|line| {
                let trimmed = line.trim();
                !trimmed.is_empty() && !trimmed.starts_with("//")
            })
            .count();
    }
    if code_lines == 0 {
        return Err(format!("found zero code lines under {PCC_SELF_SRC}"));
    }
    Ok(code_lines)
}

/// Compute every fact from the tree at `root`.
pub fn collect_facts(root: &Path) -> Result<Facts, String> {
    let report = build_tcb_footprint_report(root)?;
    let deps = &report.option_b_receipt_dependencies;
    let crates = &deps.rust_crates;
    let totals = &deps.totals;
    let outside = &report.separate_disclosure_outside_option_b_admission;
    let metrics = collect_live_docs_metrics(root, PCC_PROD_LOC_CEILING)?;

    let counts: [(&'static str, usize); 17] = [
        ("loc.noble-pcc-elf-core", crates.noble_pcc_elf_core.prod_loc),
        ("loc.noble-ssa-ast", crates.noble_ssa_ast.prod_loc),
        ("loc.noble-verify-core", crates.noble_verify_core.prod_loc),
        (
            "loc.noble-witness-check",
            crates.noble_witness_check.prod_loc,
        ),
        ("loc.noble-pcc", crates.noble_pcc.prod_loc),
        ("loc.tcb-total", totals.option_b_live_rust_tcb_prod_loc),
        (
            "loc.bare-metal-core",
            totals.option_b_zero_posix_nostd_userland_prod_loc,
        ),
        (
            "loc.lean-base-defs",
            totals.option_b_lean_minimal_base_defs_loc,
        ),
        ("loc.lean-base-core", totals.option_b_lean_base_core7_loc),
        (
            "loc.lean-base-closure",
            totals.option_b_lean_base_transitive_loc,
        ),
        ("loc.noble-pcc-core", outside.noble_pcc_core_pvh_os.prod_loc),
        ("loc.noble-ssa", outside.noble_ssa.prod_loc),
        ("loc.noble-pcc-self-code", pcc_self_code_lines(root)?),
        ("loc.noble-pcc-ceiling", metrics.pcc_prod_loc_ceiling),
        ("verus.spec-fns", metrics.verus_spec_fns),
        ("verus.consts", metrics.verus_consts),
        ("lean.files", metrics.lean_file_count),
    ];

    let mut facts = Facts::new();
    for (key, n) in counts {
        facts.insert(key, format_with_commas(n));
    }
    let obligations = format_with_commas(metrics.verus_obligations);
    facts.insert(
        "verus.obligations-verified",
        format!("{obligations}/{obligations}"),
    );
    Ok(facts)
}

/// Find every region in `text`, in order. Malformed markup is an error: a marker that does not
/// parse would otherwise leave its figure unchecked.
pub fn parse_regions<'a>(rel_path: &str, text: &'a str) -> Result<Vec<Region<'a>>, Vec<String>> {
    let mut regions = Vec::new();
    let mut errors = Vec::new();
    let mut cursor = 0usize;

    while cursor < text.len() {
        let open = text[cursor..].find(OPEN_PREFIX).map(|i| cursor + i);
        let close = text[cursor..].find(CLOSE).map(|i| cursor + i);

        let Some(open_at) = open else {
            if let Some(close_at) = close {
                errors.push(format!(
                    "E_README_REGION: {rel_path}:{}: `{CLOSE}` without an opening marker",
                    line_of(text, close_at)
                ));
            }
            break;
        };
        if let Some(close_at) = close {
            if close_at < open_at {
                errors.push(format!(
                    "E_README_REGION: {rel_path}:{}: `{CLOSE}` without an opening marker",
                    line_of(text, close_at)
                ));
                cursor = close_at + CLOSE.len();
                continue;
            }
        }

        let line = line_of(text, open_at);
        let key_start = open_at + OPEN_PREFIX.len();
        let Some(key_len) = text[key_start..].find(OPEN_SUFFIX) else {
            errors.push(format!(
                "E_README_REGION: {rel_path}:{line}: opening marker is never terminated with `{OPEN_SUFFIX}`"
            ));
            break;
        };
        let key = &text[key_start..key_start + key_len];
        if !is_valid_key(key) {
            errors.push(format!(
                "E_README_REGION: {rel_path}:{line}: invalid region key (use a-z, 0-9, `.` and `-`, at most {MAX_KEY_LEN} bytes)"
            ));
            // Skip past this region's own close marker so it is not also reported as unopened.
            cursor = match text[key_start..].find(CLOSE) {
                Some(i) => key_start + i + CLOSE.len(),
                None => text.len(),
            };
            continue;
        }

        let value_start = key_start + key_len + OPEN_SUFFIX.len();
        let Some(value_len) = text[value_start..].find(CLOSE) else {
            errors.push(format!(
                "E_README_REGION: {rel_path}:{line}: region `{key}` is never closed with `{CLOSE}`"
            ));
            break;
        };
        let value_end = value_start + value_len;
        let value = &text[value_start..value_end];
        if value.contains(OPEN_PREFIX) {
            errors.push(format!(
                "E_README_REGION: {rel_path}:{line}: region `{key}` contains another opening marker (regions do not nest)"
            ));
            cursor = value_start;
            continue;
        }

        regions.push(Region {
            key,
            value,
            line,
            value_start,
            value_end,
        });
        cursor = value_end + CLOSE.len();
    }

    if errors.is_empty() {
        Ok(regions)
    } else {
        Err(errors)
    }
}

/// Render `text` against `facts`: every region's content is replaced by its fact.
pub fn render_doc(rel_path: &str, text: &str, facts: &Facts) -> Result<RenderedDoc, Vec<String>> {
    let regions = parse_regions(rel_path, text)?;
    let mut errors = Vec::new();

    for &required in REQUIRED_KEYS {
        if !regions.iter().any(|r| r.key == required) {
            errors.push(format!(
                "E_README_MISSING: {rel_path}: no `{OPEN_PREFIX}{required}{OPEN_SUFFIX}` region; this figure must be generated, not typed"
            ));
        }
    }

    let mut out = String::with_capacity(text.len());
    let mut stale = Vec::new();
    let mut copied_to = 0usize;
    for region in &regions {
        let Some(expected) = facts.get(region.key) else {
            errors.push(format!(
                "E_README_UNKNOWN_KEY: {rel_path}:{}: no fact named `{}` (see `cargo xtask readme --list`)",
                region.line, region.key
            ));
            continue;
        };
        out.push_str(&text[copied_to..region.value_start]);
        out.push_str(expected);
        copied_to = region.value_end;
        if region.value != expected {
            stale.push(format!(
                "E_README_STALE: {rel_path}:{}: `{}` says `{}`, the tree says `{expected}`",
                region.line, region.key, region.value
            ));
        }
    }
    out.push_str(&text[copied_to..]);

    if errors.is_empty() {
        Ok(RenderedDoc {
            text: out,
            region_count: regions.len(),
            stale,
        })
    } else {
        Err(errors)
    }
}

fn read_doc(root: &Path, rel_path: &str) -> Result<String, String> {
    let path = root.join(rel_path);
    let meta = fs::symlink_metadata(&path)
        .map_err(|e| format!("E_README_MISSING: {rel_path}: unreadable ({e})"))?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(format!(
            "E_README_MISSING: {rel_path}: must be a regular non-symlink file"
        ));
    }
    fs::read_to_string(&path).map_err(|e| format!("E_README_MISSING: {rel_path}: {e}"))
}

/// Check every generated doc under `root`. Returns the number of regions checked.
pub fn check_docs_at(root: &Path, facts: &Facts) -> Result<usize, Vec<String>> {
    let mut errors = Vec::new();
    let mut region_count = 0usize;
    for &rel_path in GENERATED_DOC_PATHS {
        let text = match read_doc(root, rel_path) {
            Ok(t) => t,
            Err(e) => {
                errors.push(e);
                continue;
            }
        };
        match render_doc(rel_path, &text, facts) {
            Ok(doc) => {
                region_count += doc.region_count;
                errors.extend(doc.stale);
            }
            Err(errs) => errors.extend(errs),
        }
    }
    if errors.is_empty() {
        Ok(region_count)
    } else {
        Err(errors)
    }
}

/// Rewrite every generated doc under `root`. Returns `(regions, regions_updated)`.
pub fn write_docs_at(root: &Path, facts: &Facts) -> Result<(usize, usize), Vec<String>> {
    let mut rendered = Vec::new();
    let mut errors = Vec::new();
    for &rel_path in GENERATED_DOC_PATHS {
        let text = match read_doc(root, rel_path) {
            Ok(t) => t,
            Err(e) => {
                errors.push(e);
                continue;
            }
        };
        match render_doc(rel_path, &text, facts) {
            Ok(doc) => rendered.push((rel_path, doc)),
            Err(errs) => errors.extend(errs),
        }
    }
    // Write nothing unless every doc rendered, so a malformed doc never leaves a partial update.
    if !errors.is_empty() {
        return Err(errors);
    }

    let mut region_count = 0usize;
    let mut updated = 0usize;
    for (rel_path, doc) in &rendered {
        region_count += doc.region_count;
        updated += doc.stale.len();
        if doc.stale.is_empty() {
            continue;
        }
        fs::write(root.join(rel_path), &doc.text)
            .map_err(|e| vec![format!("failed writing {rel_path}: {e}")])?;
    }
    Ok((region_count, updated))
}

enum Mode {
    Write,
    Check,
    List,
}

pub fn run(args: &[String]) -> Result<(), String> {
    let mut mode = Mode::Write;
    for arg in args {
        match arg.as_str() {
            "-h" | "--help" => {
                println!(
                    "\
Usage: cargo xtask readme [--check | --list]

Renders facts derived from the tree into the marked regions of README.md.
A region is `<!-- gen:KEY -->VALUE<!-- /gen -->`; text outside regions is never changed.

  (no flag)  Rewrite every region whose text differs from the tree.
  --check    Change nothing; fail if any region is stale, malformed or missing.
  --list     Print every fact key and its current value."
                );
                return Ok(());
            }
            "--check" => mode = Mode::Check,
            "--list" => mode = Mode::List,
            other => return Err(format!("unknown argument `{other}` for readme")),
        }
    }

    let root = repo_root()?;
    let facts = collect_facts(&root)?;

    match mode {
        Mode::List => {
            for (key, value) in &facts {
                println!("{key} = {value}");
            }
            Ok(())
        }
        Mode::Check => match check_docs_at(&root, &facts) {
            Ok(regions) => {
                println!(
                    "[README PASS] {regions} generated region(s) in {} doc(s) match the tree",
                    GENERATED_DOC_PATHS.len()
                );
                Ok(())
            }
            Err(errs) => {
                for e in &errs {
                    eprintln!("[README FAIL] {e}");
                }
                Err(format!(
                    "readme --check failed with {} problem(s); run `cargo xtask readme` and commit the result",
                    errs.len()
                ))
            }
        },
        Mode::Write => match write_docs_at(&root, &facts) {
            Ok((regions, updated)) => {
                println!(
                    "[README] {updated} of {regions} generated region(s) updated in {} doc(s)",
                    GENERATED_DOC_PATHS.len()
                );
                Ok(())
            }
            Err(errs) => {
                for e in &errs {
                    eprintln!("[README FAIL] {e}");
                }
                Err(format!("readme failed with {} problem(s)", errs.len()))
            }
        },
    }
}

