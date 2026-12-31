use std::path::{Path, PathBuf};

use noble_verify_core::npkg_core::NPKG_MAX_FILE_BYTES;
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_ext::recipe::{
    alpha_rename_nssa_ident, compute_alpha_canonical_ssa_blake3, evaluate_semantic_early_cutoff,
    validate_blake3_hex64, NobleRecipeV1, NobleRecipeV1Params, RecipeTransformKind,
    SemanticCutoffDecision, MAX_RECIPE_JSON_BYTES,
};
use serde::Deserialize;
use serde_json::{json, Value};

use super::common::*;

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RecipeAlphaParams {
    from: String,
    to: String,
}

fn print_recipe_usage() {
    eprintln!(
        "usage: noble recipe <action> [args...]\n\
         \n\
         Actions:\n\
           inspect --recipe <PATH> [--json]\n\
               Parse & verify recipe_blake3 of a noble-recipe/v1 JSON file (NOT execution admission).\n\
           cutoff --old <RECIPE_A> --new <RECIPE_B> [--json]\n\
               Evaluate Noble 4-layer semantic early cutoff between two verified recipes.\n\
           verify --recipe <PATH> --toolchain-blake3 <64-HEX> [--input <PATH>] [--output <PATH>] [--out <PATH>] [--json]\n\
               Deterministically replay pure transforms (AstAlphaRefactor) or verify supplied output\n\
               bytes against expected_output_blake3 and pinned_toolchain_blake3 fail-closed.\n\
           replay-alpha --input <PATH> --from <IDENT> --to <IDENT> [--contract-id <64-HEX>] [--abi-id <64-HEX>] [--toolchain-blake3 <64-HEX>] [--out <PATH>] [--recipe-out <PATH>] [--json]\n\
               Replay token-boundary-safe .nssa alpha-rename, emit a verified noble-recipe/v1, and\n\
               confirm AstAlphaIdenticalSkipAll early cutoff."
    );
}

fn load_verified_recipe_file(path: &Path, label: &str) -> Result<NobleRecipeV1, CliError> {
    let bytes = read_regular_file_bounded(path, MAX_RECIPE_JSON_BYTES as u64, label)?;
    NobleRecipeV1::from_json_bytes(&bytes).map_err(|err| CliError::fail(err.code, err.message))
}

pub(crate) fn cutoff_metadata(
    decision: &SemanticCutoffDecision,
) -> (&'static str, bool, bool, bool, Value) {
    match decision {
        SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
            canonical_ssa_blake3,
        } => (
            "ast_alpha_identical_skip_all",
            true,
            true,
            false,
            json!({ "canonical_ssa_blake3": canonical_ssa_blake3 }),
        ),
        SemanticCutoffDecision::ContractPreservedReuseCallers {
            contract_id,
            abi_id,
        } => (
            "contract_preserved_reuse_callers",
            false,
            true,
            false,
            json!({ "contract_id": contract_id, "abi_id": abi_id }),
        ),
        SemanticCutoffDecision::ContractPreservedNewAbi {
            contract_id,
            old_abi_id,
            new_abi_id,
        } => (
            "contract_preserved_new_abi",
            true,
            false,
            true,
            json!({
                "contract_id": contract_id,
                "old_abi_id": old_abi_id,
                "new_abi_id": new_abi_id,
            }),
        ),
        SemanticCutoffDecision::FullReverifyRequired { reason } => (
            "full_reverify_required",
            false,
            false,
            true,
            json!({ "reason": reason }),
        ),
    }
}

pub(crate) fn cmd_recipe(args: &[String]) -> Result<(), CliError> {
    dispatch_subcommand_table(
        args,
        "noble recipe",
        "inspect | cutoff | verify | replay-alpha",
        print_recipe_usage,
        &[
            ("inspect", cmd_recipe_inspect),
            ("cutoff", cmd_recipe_cutoff),
            ("verify", cmd_recipe_verify),
            ("replay-alpha", cmd_recipe_replay_alpha),
        ],
    )
}

fn cmd_recipe_inspect(args: &[String]) -> Result<(), CliError> {
    let mut recipe_path: Option<PathBuf> = None;
    let format = parse_value_flags_and_json(
        args,
        "noble recipe inspect",
        vec![("--recipe", ValueFlagSlot::Path(&mut recipe_path))],
    )?;
    let path = recipe_path
        .ok_or_else(|| CliError::usage("usage: noble recipe inspect --recipe <PATH> [--json]"))?;

    let recipe = load_verified_recipe_file(&path, "recipe")?;
    let NobleRecipeV1 {
        schema,
        parent_blake3,
        parent_canonical_ssa_blake3,
        parent_contract_id,
        parent_abi_id,
        pinned_toolchain_blake3,
        transform,
        rule_hashes,
        params_canonical_json,
        expected_output_blake3,
        expected_canonical_ssa_blake3,
        expected_contract_id,
        expected_abi_id,
        recipe_blake3,
    } = recipe;
    const NOTICE: &str = "Recipe digest verified ONLY — inspection is NOT kernel verification or execution admission.";

    match format {
        OutputFormat::Json => {
            let out = json!({
                "schema": schema,
                "recipe_blake3": recipe_blake3,
                "transform": transform.as_str(),
                "rule_count": rule_hashes.len(),
                "rule_hashes": rule_hashes,
                "pinned_toolchain_blake3": pinned_toolchain_blake3,
                "parent_blake3": parent_blake3,
                "expected_output_blake3": expected_output_blake3,
                "params_canonical_json": params_canonical_json,
                "parent_layer_identity": {
                    "canonical_ssa_blake3": parent_canonical_ssa_blake3,
                    "contract_id": parent_contract_id,
                    "abi_id": parent_abi_id,
                },
                "expected_layer_identity": {
                    "canonical_ssa_blake3": expected_canonical_ssa_blake3,
                    "contract_id": expected_contract_id,
                    "abi_id": expected_abi_id,
                },
                "verified_recipe_digest": true,
                "execution_admitted": false,
                "notice": NOTICE,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => print_kv_report(
            &format!("Noble Recipe Inspection ({})", path.display()),
            22,
            &[
                ("NOTICE", NOTICE.to_string()),
                ("schema", schema),
                ("recipe_blake3", recipe_blake3),
                ("transform", transform.as_str().to_string()),
                ("rule_count", rule_hashes.len().to_string()),
                ("pinned_toolchain_b3", pinned_toolchain_blake3),
                ("parent_blake3", parent_blake3),
                ("expected_output_blake3", expected_output_blake3),
                ("parent_ssa_blake3", parent_canonical_ssa_blake3),
                ("expected_ssa_blake3", expected_canonical_ssa_blake3),
                ("parent_contract_id", parent_contract_id),
                ("expected_contract_id", expected_contract_id),
                ("parent_abi_id", parent_abi_id),
                ("expected_abi_id", expected_abi_id),
                ("verified_recipe_digest", "true".to_string()),
                ("execution_admitted", "false".to_string()),
            ],
        ),
    }
    Ok(())
}

fn read_and_verify_recipe_parent(
    in_file: &Path,
    expected_parent_b3: &str,
) -> Result<Vec<u8>, CliError> {
    let input_bytes = read_regular_file_bounded(in_file, MAX_MANIFEST_FILE_BYTES, "input")?;
    let actual_parent_b3 = encode_hex(blake3::hash(&input_bytes).as_bytes());
    ensure_cli_ok(
        actual_parent_b3 == expected_parent_b3,
        "E_RECIPE_PARENT_MISMATCH",
        || {
            format!(
                "input BLAKE3 `{actual_parent_b3}` disagrees with recipe parent_blake3 `{expected_parent_b3}`"
            )
        },
    )?;
    Ok(input_bytes)
}

fn cmd_recipe_cutoff(args: &[String]) -> Result<(), CliError> {
    let mut old_path: Option<PathBuf> = None;
    let mut new_path: Option<PathBuf> = None;
    let format = parse_value_flags_and_json(
        args,
        "noble recipe cutoff",
        vec![
            ("--old", ValueFlagSlot::Path(&mut old_path)),
            ("--new", ValueFlagSlot::Path(&mut new_path)),
        ],
    )?;
    let old_file = old_path.ok_or_else(|| {
        CliError::usage("usage: noble recipe cutoff --old <RECIPE_A> --new <RECIPE_B> [--json]")
    })?;
    let new_file = new_path.ok_or_else(|| {
        CliError::usage("usage: noble recipe cutoff --old <RECIPE_A> --new <RECIPE_B> [--json]")
    })?;

    let old_recipe = load_verified_recipe_file(&old_file, "old recipe")?;
    let new_recipe = load_verified_recipe_file(&new_file, "new recipe")?;
    let decision = evaluate_semantic_early_cutoff(
        &old_recipe.expected_layer_identity(),
        &new_recipe.expected_layer_identity(),
    )
    .map_err(|err| CliError::fail(err.code, err.message))?;

    let (decision_str, skip_lean_source_proof, skip_caller_reverify, reverify_target_abi, detail) =
        cutoff_metadata(&decision);

    match format {
        OutputFormat::Json => {
            let out = json!({
                "schema": SCHEMA_NOBLE_RECIPE_V1,
                "old_recipe_blake3": old_recipe.recipe_blake3,
                "new_recipe_blake3": new_recipe.recipe_blake3,
                "decision": decision_str,
                "skip_lean_source_proof": skip_lean_source_proof,
                "skip_caller_reverify": skip_caller_reverify,
                "reverify_target_abi": reverify_target_abi,
                "detail": detail,
                "execution_admitted": false,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => print_kv_report(
            "Noble 4-Layer Semantic Early Cutoff",
            22,
            &[
                ("old_recipe_blake3", old_recipe.recipe_blake3),
                ("new_recipe_blake3", new_recipe.recipe_blake3),
                ("decision", decision_str.to_string()),
                ("skip_lean_source_proof", skip_lean_source_proof.to_string()),
                ("skip_caller_reverify", skip_caller_reverify.to_string()),
                ("reverify_target_abi", reverify_target_abi.to_string()),
            ],
        ),
    }
    Ok(())
}

fn cmd_recipe_verify(args: &[String]) -> Result<(), CliError> {
    let mut recipe_path: Option<PathBuf> = None;
    let mut input_path: Option<PathBuf> = None;
    let mut output_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut toolchain_blake3: Option<String> = None;
    let format = parse_value_flags_and_json(
        args,
        "noble recipe verify",
        vec![
            ("--recipe", ValueFlagSlot::Path(&mut recipe_path)),
            ("--input", ValueFlagSlot::Path(&mut input_path)),
            ("--output", ValueFlagSlot::Path(&mut output_path)),
            ("--out", ValueFlagSlot::Path(&mut out_path)),
            (
                "--toolchain-blake3",
                ValueFlagSlot::Str(&mut toolchain_blake3),
            ),
        ],
    )?;

    let recipe_file = recipe_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble recipe verify --recipe <PATH> --toolchain-blake3 <64-HEX> [--input <PATH>] [--output <PATH>] [--out <PATH>] [--json]",
        )
    })?;
    let actual_toolchain = toolchain_blake3.ok_or_else(|| {
        CliError::usage(
            "usage: noble recipe verify --recipe <PATH> --toolchain-blake3 <64-HEX> [--input <PATH>] [--output <PATH>] [--out <PATH>] [--json]",
        )
    })?;
    validate_blake3_hex64(&actual_toolchain, "toolchain_blake3")
        .map_err(|err| CliError::fail(err.code, err.message))?;

    let recipe = load_verified_recipe_file(&recipe_file, "recipe")?;

    let (replayed_mode, verified_output_bytes) = match (&input_path, &output_path) {
        (Some(in_file), None) => {
            let input_bytes = read_and_verify_recipe_parent(in_file, &recipe.parent_blake3)?;
            match recipe.transform {
                RecipeTransformKind::AstAlphaRefactor => {
                    reject_duplicate_json_keys(&recipe.params_canonical_json)?;
                    let params: RecipeAlphaParams =
                        serde_json::from_str(&recipe.params_canonical_json).map_err(|e| {
                            CliError::fail(
                                "E_RECIPE_INVALID_PARAMS",
                                format!("invalid AstAlphaRefactor params_canonical_json: {e}"),
                            )
                        })?;
                    let RecipeAlphaParams { from, to } = params;
                    let src = std::str::from_utf8(&input_bytes).map_err(|e| {
                        CliError::fail(
                            "E_RECIPE_INPUT_UTF8",
                            format!("input .nssa file is not valid UTF-8: {e}"),
                        )
                    })?;
                    let renamed = alpha_rename_nssa_ident(src, &from, &to)
                        .map_err(|err| CliError::fail(err.code, err.message))?;
                    let actual_canon = compute_alpha_canonical_ssa_blake3(&renamed);
                    if actual_canon != recipe.expected_canonical_ssa_blake3 {
                        return Err(CliError::fail(
                            "E_RECIPE_CANON_SSA_MISMATCH",
                            format!(
                                "replayed canonical_ssa_blake3 `{actual_canon}` disagrees with recipe expected `{}`",
                                recipe.expected_canonical_ssa_blake3
                            ),
                        ));
                    }
                    recipe
                        .verify_replayed_output(renamed.as_bytes(), &actual_toolchain)
                        .map_err(|err| CliError::fail(err.code, err.message))?;
                    ("replayed_ast_alpha_refactor", renamed.into_bytes())
                }
                RecipeTransformKind::AstContractRefactor
                | RecipeTransformKind::PeepholeRewriteTrace
                | RecipeTransformKind::LowerX86Regalloc
                | RecipeTransformKind::LowerAarch64Lap
                | RecipeTransformKind::SpecializePolicy
                | RecipeTransformKind::PackFatNpkgV2
                | RecipeTransformKind::GenerateWordTable => {
                    return Err(CliError::fail(
                        "E_RECIPE_REPLAY_REQUIRES_OUTPUT",
                        format!(
                            "transform `{}` cannot be replayed directly inside `noble`; pass --output <PATH> to verify externally produced bytes",
                            recipe.transform.as_str()
                        ),
                    ));
                }
            }
        }
        (maybe_in, Some(out_file_in)) => {
            if let Some(in_file) = maybe_in {
                let _ = read_and_verify_recipe_parent(in_file, &recipe.parent_blake3)?;
            }
            let output_bytes =
                read_regular_file_bounded(out_file_in, NPKG_MAX_FILE_BYTES, "output artifact")?;
            recipe
                .verify_replayed_output(&output_bytes, &actual_toolchain)
                .map_err(|err| CliError::fail(err.code, err.message))?;
            ("verified_supplied_output", output_bytes)
        }
        (None, None) => {
            return Err(CliError::usage(
                "noble recipe verify requires --input <PATH> (for AstAlphaRefactor replay) and/or --output <PATH>",
            ));
        }
    };

    if let Some(dest) = &out_path {
        write_regular_file_no_symlink(dest, &verified_output_bytes, "verified output")?;
    }

    let cutoff = evaluate_semantic_early_cutoff(
        &recipe.parent_layer_identity(),
        &recipe.expected_layer_identity(),
    )
    .map_err(|err| CliError::fail(err.code, err.message))?;
    let (cutoff_str, skip_lean_source_proof, skip_caller_reverify, reverify_target_abi, detail) =
        cutoff_metadata(&cutoff);
    let output_blake3 = encode_hex(blake3::hash(&verified_output_bytes).as_bytes());

    match format {
        OutputFormat::Json => {
            let out = json!({
                "verified": true,
                "mode": replayed_mode,
                "schema": recipe.schema,
                "recipe_blake3": recipe.recipe_blake3,
                "transform": recipe.transform.as_str(),
                "output_size_bytes": verified_output_bytes.len(),
                "output_blake3": output_blake3,
                "toolchain_blake3": actual_toolchain,
                "verified_recipe_digest": true,
                "verified_output_blake3": true,
                "verified_toolchain_blake3": true,
                "cutoff_decision": cutoff_str,
                "skip_lean_source_proof": skip_lean_source_proof,
                "skip_caller_reverify": skip_caller_reverify,
                "reverify_target_abi": reverify_target_abi,
                "cutoff_detail": detail,
                "execution_admitted": false,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!("VERIFIED noble-recipe/v1 ({replayed_mode})");
            println!("  recipe_blake3          : {}", recipe.recipe_blake3);
            println!("  transform              : {}", recipe.transform.as_str());
            println!("  output_blake3          : {output_blake3}");
            println!(
                "  output_size_bytes      : {} B",
                verified_output_bytes.len()
            );
            println!("  toolchain_blake3       : {actual_toolchain}");
            println!("  cutoff_decision        : {cutoff_str}");
            println!("  skip_lean_source_proof : {skip_lean_source_proof}");
            println!("  skip_caller_reverify   : {skip_caller_reverify}");
            println!("  execution_admitted     : false");
        }
    }
    Ok(())
}

pub(crate) fn resolve_optional_blake3_hex64(
    opt: Option<String>,
    field: &str,
    default_fn: impl FnOnce() -> String,
) -> Result<String, CliError> {
    match opt {
        Some(hex) => {
            validate_blake3_hex64(&hex, field)
                .map_err(|err| CliError::fail(err.code, err.message))?;
            Ok(hex)
        }
        None => Ok(default_fn()),
    }
}

fn cmd_recipe_replay_alpha(args: &[String]) -> Result<(), CliError> {
    let mut input_path: Option<PathBuf> = None;
    let mut from_ident: Option<String> = None;
    let mut to_ident: Option<String> = None;
    let mut contract_id: Option<String> = None;
    let mut abi_id: Option<String> = None;
    let mut toolchain_blake3: Option<String> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut recipe_out_path: Option<PathBuf> = None;
    let format = parse_value_flags_and_json(
        args,
        "noble recipe replay-alpha",
        vec![
            ("--input", ValueFlagSlot::Path(&mut input_path)),
            ("--from", ValueFlagSlot::Str(&mut from_ident)),
            ("--to", ValueFlagSlot::Str(&mut to_ident)),
            ("--contract-id", ValueFlagSlot::Str(&mut contract_id)),
            ("--abi-id", ValueFlagSlot::Str(&mut abi_id)),
            (
                "--toolchain-blake3",
                ValueFlagSlot::Str(&mut toolchain_blake3),
            ),
            ("--out", ValueFlagSlot::Path(&mut out_path)),
            ("--recipe-out", ValueFlagSlot::Path(&mut recipe_out_path)),
        ],
    )?;

    let in_file = input_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble recipe replay-alpha --input <PATH> --from <IDENT> --to <IDENT> [--contract-id <64-HEX>] [--abi-id <64-HEX>] [--toolchain-blake3 <64-HEX>] [--out <PATH>] [--recipe-out <PATH>] [--json]",
        )
    })?;
    let from = from_ident
        .ok_or_else(|| CliError::usage("noble recipe replay-alpha requires --from <IDENT>"))?;
    let to = to_ident
        .ok_or_else(|| CliError::usage("noble recipe replay-alpha requires --to <IDENT>"))?;

    let raw_bytes = read_regular_file_bounded(&in_file, MAX_MANIFEST_FILE_BYTES, "input .nssa")?;
    let src = String::from_utf8(raw_bytes).map_err(|e| {
        CliError::fail(
            "E_RECIPE_INPUT_UTF8",
            format!("input .nssa file is not valid UTF-8: {e}"),
        )
    })?;
    let renamed = alpha_rename_nssa_ident(&src, &from, &to)
        .map_err(|err| CliError::fail(err.code, err.message))?;

    let parent_blake3 = encode_hex(blake3::hash(src.as_bytes()).as_bytes());
    let expected_output_blake3 = encode_hex(blake3::hash(renamed.as_bytes()).as_bytes());
    let parent_canon = compute_alpha_canonical_ssa_blake3(&src);
    let expected_canon = compute_alpha_canonical_ssa_blake3(&renamed);

    let resolved_contract = resolve_optional_blake3_hex64(contract_id, "contract_id", || {
        encode_hex(blake3::hash(b"noble-recipe-replay-alpha/default-contract/v1").as_bytes())
    })?;
    let resolved_abi = resolve_optional_blake3_hex64(abi_id, "abi_id", || {
        encode_hex(blake3::hash(b"noble-recipe-replay-alpha/default-abi/v1").as_bytes())
    })?;
    let resolved_toolchain =
        resolve_optional_blake3_hex64(toolchain_blake3, "toolchain_blake3", || {
            encode_hex(blake3::hash(b"noble-recipe-replay-alpha/default-toolchain/v1").as_bytes())
        })?;

    let params_json = serde_json::to_string(&json!({ "from": from, "to": to }))
        .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;

    let recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: parent_blake3.clone(),
        parent_canonical_ssa_blake3: parent_canon.clone(),
        parent_contract_id: resolved_contract.clone(),
        parent_abi_id: resolved_abi.clone(),
        pinned_toolchain_blake3: resolved_toolchain.clone(),
        transform: RecipeTransformKind::AstAlphaRefactor,
        rule_hashes: Vec::new(),
        params_canonical_json: params_json,
        expected_output_blake3: expected_output_blake3.clone(),
        expected_canonical_ssa_blake3: expected_canon.clone(),
        expected_contract_id: resolved_contract,
        expected_abi_id: resolved_abi,
    })
    .map_err(|err| CliError::fail(err.code, err.message))?;

    recipe
        .verify_replayed_output(renamed.as_bytes(), &resolved_toolchain)
        .map_err(|err| CliError::fail(err.code, err.message))?;
    let cutoff = evaluate_semantic_early_cutoff(
        &recipe.parent_layer_identity(),
        &recipe.expected_layer_identity(),
    )
    .map_err(|err| CliError::fail(err.code, err.message))?;
    let (cutoff_str, skip_lean_source_proof, skip_caller_reverify, reverify_target_abi, detail) =
        cutoff_metadata(&cutoff);

    let canonical_recipe_json = recipe.to_canonical_json();
    for (dest_opt, bytes, label) in [
        (&out_path, renamed.as_bytes(), "alpha-renamed output"),
        (
            &recipe_out_path,
            canonical_recipe_json.as_bytes(),
            "canonical recipe JSON",
        ),
    ] {
        if let Some(dest) = dest_opt {
            write_regular_file_no_symlink(dest, bytes, label)?;
        }
    }

    let raw_bytes_changed = src != renamed;
    match format {
        OutputFormat::Json => {
            let recipe_val: Value = serde_json::from_str(&canonical_recipe_json)
                .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
            let out = json!({
                "schema": SCHEMA_NOBLE_RECIPE_V1,
                "recipe_blake3": recipe.recipe_blake3,
                "parent_blake3": parent_blake3,
                "expected_output_blake3": expected_output_blake3,
                "canonical_ssa_blake3": expected_canon,
                "raw_bytes_changed": raw_bytes_changed,
                "cutoff_decision": cutoff_str,
                "skip_lean_source_proof": skip_lean_source_proof,
                "skip_caller_reverify": skip_caller_reverify,
                "reverify_target_abi": reverify_target_abi,
                "cutoff_detail": detail,
                "execution_admitted": false,
                "recipe": recipe_val,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => print_kv_report(
            "ALPHA-RENAMED .nssa (noble-recipe/v1)",
            22,
            &[
                ("recipe_blake3", recipe.recipe_blake3),
                ("parent_blake3", parent_blake3),
                ("expected_output_blake3", expected_output_blake3),
                ("canonical_ssa_blake3", expected_canon),
                ("raw_bytes_changed", raw_bytes_changed.to_string()),
                ("cutoff_decision", cutoff_str.to_string()),
                ("skip_lean_source_proof", skip_lean_source_proof.to_string()),
                ("skip_caller_reverify", skip_caller_reverify.to_string()),
                ("execution_admitted", "false".to_string()),
            ],
        ),
    }
    Ok(())
}
