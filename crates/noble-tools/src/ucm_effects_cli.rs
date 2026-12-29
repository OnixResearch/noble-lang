#![forbid(unsafe_code)]
//! CLI handlers for `noble ucm effects` and capability-filtered UCM queries.
//!
//! Strictly outside Noble's TCB (`#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`,
//! ZERO `#[cfg(test)]`, ZERO `..` struct wildcards).
//!
//! Honest boundary: `noble ucm effects` derives static capabilities and conservative syntactic
//! constant-time classifications strictly from verified CAS `NFD1` DAGs, always reporting
//! `"execution_admitted": false` and never creating nonexistent `--store` directories.

use std::path::PathBuf;

use noble_store_core::storage_port::StoreError;
use noble_store_core::ucm_effects::{
    compute_transitive_term_effects, find_terms_by_effects, verify_capability_budget,
    EffectFilterMode, EffectMask, EffectQuery, StaticCtLevel, TermEffectSummary,
    TransitiveEffectProfile, E_UCM_CALLEE_NOT_FOUND, E_UCM_CAPABILITY_EXCEEDED,
    E_UCM_CT_LEVEL_BELOW_MIN, E_UCM_EFFECT_UNSUPPORTED_ROOT, E_UCM_INVALID_EFFECT_MASK,
    E_UCM_INVALID_EFFECT_QUERY, E_UCM_UNLINKED_SW_CALLEE, MAX_STATIC_CT_LEVEL,
    UCM_CT_CLASSIFICATION_NOTE,
};
use noble_store_core::ucm_namespace::{
    find_terms, TermQuery, E_UCM_TERM_NOT_FOUND, MAX_UCM_TERMS,
};
use serde_json::{json, Value};

use crate::ucm_cli::{
    emit_ucm_report, load_branch_snapshot, map_store_err, open_existing_store_if_present,
    resolve_term_selector, ucm_usage_err, BranchName, UcmCliError, UcmOutputFormat,
    DEFAULT_UCM_BRANCH, E_NUCM_AMBIGUOUS_HASH, E_NUCM_BRANCH_NOT_FOUND, UCM_CLI_USAGE,
};

/// Frozen JSON schema identifier for single-term `noble ucm effects <path|#hash>`.
pub const UCM_EFFECTS_SCHEMA_V1: &str = "noble.ucm-effects.v1";

/// Frozen JSON schema identifier for namespace query `noble ucm effects --store <dir>`.
pub const UCM_EFFECTS_QUERY_SCHEMA_V1: &str = "noble.ucm-effects-query.v1";

const EFFECTS_USAGE: &str = "\
usage:
  noble ucm effects <path|#hash> --store <dir> [--branch main] [--max-effect <csv>] [--min-ct <0..2>] [--pure] [--json]
  noble ucm effects --store <dir> [--branch main] [--prefix <p>] [--max-effect <csv>] [--min-ct <0..2>] [--pure] [--json]";

struct ParsedEffectsFlags {
    selector: Option<String>,
    store: Option<PathBuf>,
    branch: Option<String>,
    prefix: Option<String>,
    max_effect: Option<String>,
    min_ct: Option<String>,
    pure_only: bool,
    format: UcmOutputFormat,
    help: bool,
}

impl ParsedEffectsFlags {
    const fn new() -> Self {
        Self {
            selector: None,
            store: None,
            branch: None,
            prefix: None,
            max_effect: None,
            min_ct: None,
            pure_only: false,
            format: UcmOutputFormat::Text,
            help: false,
        }
    }
}

fn map_effects_store_err(err: StoreError) -> UcmCliError {
    if let StoreError::Storage(ref msg) = err {
        let extra_codes = [
            E_UCM_INVALID_EFFECT_MASK,
            E_UCM_INVALID_EFFECT_QUERY,
            E_UCM_EFFECT_UNSUPPORTED_ROOT,
            E_UCM_CAPABILITY_EXCEEDED,
            E_UCM_CT_LEVEL_BELOW_MIN,
            E_UCM_CALLEE_NOT_FOUND,
            E_UCM_UNLINKED_SW_CALLEE,
        ];
        for code in extra_codes {
            if msg.starts_with(code) {
                return UcmCliError::fail(code, msg.clone());
            }
        }
    }
    map_store_err(err)
}

fn assign_once_str(
    slot: &mut Option<String>,
    val: &str,
    flag: &str,
) -> Result<(), UcmCliError> {
    if val.is_empty() {
        return Err(ucm_usage_err(format!(
            "{flag} requires a non-empty value for `noble ucm effects`"
        )));
    }
    if slot.is_some() {
        return Err(ucm_usage_err(format!(
            "duplicate {flag} for `noble ucm effects`"
        )));
    }
    *slot = Some(val.to_string());
    Ok(())
}

fn assign_once_path(
    slot: &mut Option<PathBuf>,
    val: &str,
    flag: &str,
) -> Result<(), UcmCliError> {
    if val.is_empty() {
        return Err(ucm_usage_err(format!(
            "{flag} requires a non-empty path for `noble ucm effects`"
        )));
    }
    if slot.is_some() {
        return Err(ucm_usage_err(format!(
            "duplicate {flag} for `noble ucm effects`"
        )));
    }
    *slot = Some(PathBuf::from(val));
    Ok(())
}

fn split_effects_eq_flag(raw: &str) -> Option<(&str, &str)> {
    let (flag, val) = raw.split_once('=')?;
    match flag {
        "--store" | "--branch" | "--prefix" | "--max-effect" | "--min-ct" => Some((flag, val)),
        _ => None,
    }
}

fn assign_effects_flag(
    parsed: &mut ParsedEffectsFlags,
    flag: &str,
    val: &str,
) -> Result<(), UcmCliError> {
    match flag {
        "--store" => assign_once_path(&mut parsed.store, val, flag),
        "--branch" => assign_once_str(&mut parsed.branch, val, flag),
        "--prefix" => assign_once_str(&mut parsed.prefix, val, flag),
        "--max-effect" => assign_once_str(&mut parsed.max_effect, val, flag),
        "--min-ct" => assign_once_str(&mut parsed.min_ct, val, flag),
        other => Err(ucm_usage_err(format!(
            "unknown flag `{other}` for `noble ucm effects`"
        ))),
    }
}

fn parse_effects_flags(args: &[String]) -> Result<ParsedEffectsFlags, UcmCliError> {
    let mut parsed = ParsedEffectsFlags::new();
    let mut i: usize = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => {
                parsed.help = true;
                i = i.saturating_add(1);
            }
            "--json" => {
                parsed.format = UcmOutputFormat::Json;
                i = i.saturating_add(1);
            }
            "--pure" => {
                parsed.pure_only = true;
                i = i.saturating_add(1);
            }
            "--store" | "--branch" | "--prefix" | "--max-effect" | "--min-ct" => {
                let val = args.get(i.saturating_add(1)).ok_or_else(|| {
                    ucm_usage_err(format!("{arg} requires a value for `noble ucm effects`"))
                })?;
                if val.starts_with("--") {
                    return Err(ucm_usage_err(format!(
                        "{arg} requires a value before flag `{val}` for `noble ucm effects`"
                    )));
                }
                assign_effects_flag(&mut parsed, arg, val)?;
                i = i.saturating_add(2);
            }
            other => {
                if let Some((flag, val)) = split_effects_eq_flag(other) {
                    assign_effects_flag(&mut parsed, flag, val)?;
                } else if other.starts_with('-') {
                    return Err(ucm_usage_err(format!(
                        "unknown argument `{other}` for `noble ucm effects`"
                    )));
                } else if other.is_empty() {
                    return Err(ucm_usage_err(
                        "empty positional selector for `noble ucm effects`",
                    ));
                } else if parsed.selector.is_some() {
                    return Err(ucm_usage_err(format!(
                        "unexpected extra positional argument `{other}` for `noble ucm effects`\n{EFFECTS_USAGE}"
                    )));
                } else {
                    parsed.selector = Some(other.to_string());
                }
                i = i.saturating_add(1);
            }
        }
    }
    Ok(parsed)
}

fn parse_min_ct_opt(raw: Option<&str>) -> Result<Option<u8>, UcmCliError> {
    match raw {
        None => Ok(None),
        Some(text) => {
            let value = text.parse::<u8>().map_err(|_| {
                ucm_usage_err(format!(
                    "invalid --min-ct `{text}`: expected integer 0..={MAX_STATIC_CT_LEVEL}"
                ))
            })?;
            let _ = StaticCtLevel::from_u8(value).map_err(map_effects_store_err)?;
            Ok(Some(value))
        }
    }
}

fn resolve_filter_mode(
    pure_only: bool,
    max_effect_raw: Option<&str>,
) -> Result<EffectFilterMode, UcmCliError> {
    if pure_only && max_effect_raw.is_some() {
        return Err(ucm_usage_err(
            "cannot combine `--pure` with `--max-effect` for `noble ucm effects`",
        ));
    }
    if pure_only {
        return Ok(EffectFilterMode::PureOnly);
    }
    match max_effect_raw {
        None => Ok(EffectFilterMode::Any),
        Some(csv) => {
            let mask = EffectMask::parse_csv(csv).map_err(map_effects_store_err)?;
            Ok(EffectFilterMode::WithinBudget(mask))
        }
    }
}

fn filter_mode_label(mode: EffectFilterMode) -> String {
    match mode {
        EffectFilterMode::Any => "any".to_string(),
        EffectFilterMode::PureOnly => "pure".to_string(),
        EffectFilterMode::WithinBudget(mask) => mask.to_string(),
    }
}

fn profile_fields_json(profile: &TransitiveEffectProfile) -> Value {
    json!({
        "path": profile.term_path(),
        "dag_blob": profile.dag_blob().to_hex(),
        "dag_root": profile.dag_root().to_hex(),
        "profile_digest": profile.profile_digest().to_hex(),
        "arity": profile.arity(),
        "node_count": profile.node_count(),
        "direct_effects": profile.direct_effects().to_labels(),
        "direct_effects_mask": profile.direct_effects().raw(),
        "transitive_effects": profile.transitive_effects().to_labels(),
        "transitive_effects_mask": profile.transitive_effects().raw(),
        "is_pure": profile.transitive_effects().is_pure(),
        "direct_ct_level": profile.direct_ct_level(),
        "static_ct_level": profile.static_ct_level(),
        "static_ct_class": profile.static_ct_class().as_str(),
        "callee_chain_count": profile.callee_chain_count(),
        "callee_paths": profile.callee_paths(),
        "advisory_role_hints": profile.advisory_role_hints(),
    })
}

fn summary_to_json(summary: &TermEffectSummary) -> Value {
    profile_fields_json(summary.profile())
}

fn resolve_effects_selector(
    store: &noble_store_core::local_disk::LocalOfflineStore,
    snap: &noble_store_core::ucm_namespace::NamespaceSnapshot,
    selector: &str,
) -> Result<(TransitiveEffectProfile, Vec<String>), UcmCliError> {
    if let Some(hash_prefix) = selector.strip_prefix('#') {
        let query = TermQuery {
            prefix: None,
            hash_prefix: Some(hash_prefix.to_ascii_lowercase()),
            signature_digest: None,
            spec_id: None,
        };
        let matches = find_terms(snap, &query).map_err(map_effects_store_err)?;
        let Some(first) = matches.first() else {
            return Err(UcmCliError::fail(
                E_UCM_TERM_NOT_FOUND,
                format!("no term matching hash prefix `#{hash_prefix}`"),
            ));
        };
        let same_dag = matches.iter().all(|m| {
            m.binding.dag_root == first.binding.dag_root
                && m.binding.dag_blob == first.binding.dag_blob
        });
        if !same_dag {
            return Err(UcmCliError::fail(
                E_NUCM_AMBIGUOUS_HASH,
                format!(
                    "hash prefix `#{hash_prefix}` matched {} distinct terms; provide a longer prefix",
                    matches.len()
                ),
            ));
        }
        let first_profile = compute_transitive_term_effects(store, snap, &first.path)
            .map_err(map_effects_store_err)?;
        let mut aliases: Vec<String> = Vec::new();
        for m in matches.iter().skip(1) {
            let alias_profile = compute_transitive_term_effects(store, snap, &m.path)
                .map_err(map_effects_store_err)?;
            if m.binding.callee_roots != first.binding.callee_roots
                || alias_profile.transitive_effects() != first_profile.transitive_effects()
                || alias_profile.static_ct_level() != first_profile.static_ct_level()
            {
                return Err(UcmCliError::fail(
                    E_NUCM_AMBIGUOUS_HASH,
                    format!(
                        "hash prefix `#{hash_prefix}` matched aliases `{}` and `{}` with divergent \
                         callee_roots, transitive_effects, or static_ct_level; specify an exact path",
                        first.path, m.path
                    ),
                ));
            }
            if aliases.len() >= MAX_UCM_TERMS {
                return Err(UcmCliError::fail(
                    E_NUCM_AMBIGUOUS_HASH,
                    format!(
                        "hash prefix `#{hash_prefix}` exceeded maximum {MAX_UCM_TERMS} aliases"
                    ),
                ));
            }
            aliases.push(m.path.clone());
        }
        Ok((first_profile, aliases))
    } else {
        let (resolved_path, _binding, aliases) = resolve_term_selector(snap, selector)?;
        let profile = compute_transitive_term_effects(store, snap, &resolved_path)
            .map_err(map_effects_store_err)?;
        Ok((profile, aliases))
    }
}

fn run_single_term_effects(
    store: &noble_store_core::local_disk::LocalOfflineStore,
    snap: &noble_store_core::ucm_namespace::NamespaceSnapshot,
    branch: &BranchName,
    selector: &str,
    filter_mode: EffectFilterMode,
    min_ct_opt: Option<u8>,
    format: UcmOutputFormat,
) -> Result<(), UcmCliError> {
    let (profile, aliases) = resolve_effects_selector(store, snap, selector)?;

    let budget_checked = !matches!(filter_mode, EffectFilterMode::Any) || min_ct_opt.is_some();
    if budget_checked {
        let allowed_budget = match filter_mode {
            EffectFilterMode::Any => EffectMask::all(),
            EffectFilterMode::PureOnly => EffectMask::pure(),
            EffectFilterMode::WithinBudget(mask) => mask,
        };
        let required_ct = match min_ct_opt {
            Some(level) => level,
            None => 0,
        };
        verify_capability_budget(&profile, allowed_budget, required_ct)
            .map_err(map_effects_store_err)?;
    }

    let json_val = json!({
        "schema": UCM_EFFECTS_SCHEMA_V1,
        "ok": true,
        "branch": branch.as_str(),
        "path": profile.term_path(),
        "aliases": aliases,
        "dag_blob": profile.dag_blob().to_hex(),
        "dag_root": profile.dag_root().to_hex(),
        "profile_digest": profile.profile_digest().to_hex(),
        "arity": profile.arity(),
        "node_count": profile.node_count(),
        "direct_effects": profile.direct_effects().to_labels(),
        "direct_effects_mask": profile.direct_effects().raw(),
        "transitive_effects": profile.transitive_effects().to_labels(),
        "transitive_effects_mask": profile.transitive_effects().raw(),
        "is_pure": profile.transitive_effects().is_pure(),
        "direct_ct_level": profile.direct_ct_level(),
        "static_ct_level": profile.static_ct_level(),
        "static_ct_class": profile.static_ct_class().as_str(),
        "callee_chain_count": profile.callee_chain_count(),
        "callee_paths": profile.callee_paths(),
        "advisory_role_hints": profile.advisory_role_hints(),
        "budget_checked": budget_checked,
        "ct_classification_note": UCM_CT_CLASSIFICATION_NOTE,
        "execution_admitted": profile.execution_admitted(),
    });
    let rows = [
        ("branch", branch.as_str().to_string()),
        ("path", profile.term_path().to_string()),
        ("dag_root", profile.dag_root().to_hex()),
        ("direct_effects", profile.direct_effects().to_string()),
        ("transitive_effects", profile.transitive_effects().to_string()),
        (
            "static_ct_level",
            format!("{} ({})", profile.static_ct_level(), profile.static_ct_class()),
        ),
        ("callee_chain_count", profile.callee_chain_count().to_string()),
        ("budget_checked", budget_checked.to_string()),
        ("ct_note", UCM_CT_CLASSIFICATION_NOTE.to_string()),
    ];
    emit_ucm_report(format, &json_val, "Noble UCM Effects", &rows)
}

fn run_namespace_effects_query(
    store: &noble_store_core::local_disk::LocalOfflineStore,
    snap: &noble_store_core::ucm_namespace::NamespaceSnapshot,
    branch: &BranchName,
    filter_mode: EffectFilterMode,
    min_ct_opt: Option<u8>,
    prefix: Option<String>,
    format: UcmOutputFormat,
) -> Result<(), UcmCliError> {
    let query = EffectQuery {
        filter_mode,
        min_ct_level: min_ct_opt,
        path_prefix: prefix.clone(),
    };
    let matches = find_terms_by_effects(store, snap, &query).map_err(map_effects_store_err)?;
    let matches_json: Vec<Value> = matches.iter().map(summary_to_json).collect();
    let filter_desc = filter_mode_label(filter_mode);
    let json_val = json!({
        "schema": UCM_EFFECTS_QUERY_SCHEMA_V1,
        "ok": true,
        "branch": branch.as_str(),
        "prefix": prefix,
        "filter_mode": filter_desc,
        "min_ct_level": min_ct_opt,
        "match_count": matches.len(),
        "matches": matches_json,
        "ct_classification_note": UCM_CT_CLASSIFICATION_NOTE,
        "execution_admitted": false,
    });
    let mut rows: Vec<(&str, String)> = vec![
        ("branch", branch.as_str().to_string()),
        ("filter_mode", filter_desc),
        ("match_count", matches.len().to_string()),
        ("ct_note", UCM_CT_CLASSIFICATION_NOTE.to_string()),
    ];
    if let Some(level) = min_ct_opt {
        rows.push(("min_ct_level", level.to_string()));
    }
    if let Some(ref pfx) = prefix {
        rows.push(("prefix", pfx.clone()));
    }
    emit_ucm_report(format, &json_val, "Noble UCM Effects Query", &rows)
}

/// CLI entrypoint for `noble ucm effects`.
pub fn run_ucm_effects_cli(args: &[String]) -> Result<(), UcmCliError> {
    let parsed = parse_effects_flags(args)?;
    if parsed.help {
        println!("{EFFECTS_USAGE}\n\n{UCM_CLI_USAGE}");
        return Ok(());
    }

    let store_dir = parsed.store.ok_or_else(|| {
        ucm_usage_err(format!(
            "missing required `--store <dir>` for `noble ucm effects`\n{EFFECTS_USAGE}"
        ))
    })?;
    let branch_raw = match parsed.branch.as_deref() {
        Some(name) => name,
        None => DEFAULT_UCM_BRANCH,
    };
    let branch = BranchName::parse(branch_raw)?;
    let filter_mode = resolve_filter_mode(parsed.pure_only, parsed.max_effect.as_deref())?;
    let min_ct_opt = parse_min_ct_opt(parsed.min_ct.as_deref())?;

    if parsed.selector.is_some() && parsed.prefix.is_some() {
        return Err(ucm_usage_err(
            "cannot combine `--prefix` with a positional `<path|#hash>` selector in `noble ucm effects`",
        ));
    }

    let Some(store) = open_existing_store_if_present(&store_dir)? else {
        return Err(UcmCliError::fail(
            E_NUCM_BRANCH_NOT_FOUND,
            format!(
                "store `{}` does not exist or is not initialized (run `noble ucm init`)",
                store_dir.display()
            ),
        ));
    };
    let (_head, snap) = load_branch_snapshot(&store, &store_dir, &branch)?;

    match parsed.selector {
        Some(ref selector) => run_single_term_effects(
            &store,
            &snap,
            &branch,
            selector,
            filter_mode,
            min_ct_opt,
            parsed.format,
        ),
        None => run_namespace_effects_query(
            &store,
            &snap,
            &branch,
            filter_mode,
            min_ct_opt,
            parsed.prefix,
            parsed.format,
        ),
    }
}
