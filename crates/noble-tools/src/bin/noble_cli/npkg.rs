use std::path::PathBuf;

use noble_tools::workflow_cli::{is_unpkg_magic, E_UNPKG_NOT_NPKG};
use noble_verify_core::npkg_core::{
    verify_npkg_container_bytes, verify_npkg_structural_bytes, NpkgContainerFormat,
    NpkgContainerView, NpkgCoreAuth, NPKG_MAX_FILE_BYTES,
};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_ext::npkg_recipe::{
    diff_npkg_provenance, evaluate_npkg_upgrade_gate, NpkgCompactWitnessKind,
    NpkgCompactWitnessTrustRole, NpkgCompactWitnessV1, NpkgRecipeProvenanceV1, NpkgSemanticDiff,
    NpkgSliceRecipeEntry, NpkgSliceSemanticDiff, NpkgUpgradeDecision, E_NPKG_RECIPE_MISSING_FIELD,
    E_NPKG_RECIPE_MISSING_SLICE, E_NPKG_RECIPE_SLICE_MISMATCH,
    E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE, E_NPKG_WITNESS_SLICE_MISMATCH,
};
use noble_verify_ext::recipe::{
    compute_alpha_canonical_ssa_blake3, validate_blake3_hex64, NobleRecipeV1, NobleRecipeV1Params,
    E_RECIPE_TOOLCHAIN_MISMATCH,
};
use serde_json::{json, Value};

use super::common::*;
use super::recipe::{cutoff_metadata, resolve_optional_blake3_hex64};

fn print_npkg_usage() {
    eprintln!(
        "usage: noble npkg <action> [args...]\n\
         \n\
         Actions:\n\
           diff --old <A.npkg> --new <B.npkg> [--required-contract-id <64-HEX>] [--json]\n\
               Verify both .npkg containers and embedded noble-npkg-recipe-provenance/v1,\n\
               compute the 4-layer semantic diff and fail-closed upgrade decision\n\
               (execution_admitted=false).\n\
           reproduce --npkg <PKG.npkg> --source <SRC.nssa> --toolchain-blake3 <64-HEX> [--json]\n\
               Verify .npkg structure, embedded provenance, alpha-canonical .nssa source,\n\
               pinned toolchain, per-slice digests, and reproduced provenance_blake3\n\
               (exits non-zero on any mismatch; execution_admitted=false).\n\
           inspect-witness --npkg <PKG.npkg> [--json]\n\
               Verify .npkg structure, parse and verify embedded noble-npkg-compact-witness/v1,\n\
               bind against matching slice digest, and report transport_pointer_or_trace_only\n\
               metadata (exits non-zero on tamper or invalid witness; execution_admitted=false)."
    );
}

pub(crate) fn cmd_npkg(args: &[String]) -> Result<(), CliError> {
    dispatch_subcommand_table(
        args,
        "noble npkg",
        "diff | reproduce | inspect-witness",
        print_npkg_usage,
        &[
            ("diff", cmd_npkg_diff),
            ("reproduce", cmd_npkg_reproduce),
            ("inspect-witness", cmd_npkg_inspect_witness),
        ],
    )
}

fn open_verified_npkg_view<'a>(
    raw_npkg: &'a [u8],
    label: &str,
) -> Result<NpkgContainerView<'a>, CliError> {
    if is_unpkg_magic(raw_npkg) {
        return Err(CliError::fail(
            E_UNPKG_NOT_NPKG,
            format!(
                "{label} carries unverified .unpkg magic (`UNPK\\x01\\x00\\x00\\x00`), not .npkg"
            ),
        ));
    }
    let structural = verify_npkg_structural_bytes(raw_npkg).map_err(|e| {
        CliError::fail(
            e.code,
            format!("{label} structural verification failed: {e}"),
        )
    })?;
    verify_npkg_container_bytes(
        raw_npkg,
        &NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: *structural.spec_id(),
            expected_exec_text_blake3: *structural.exec_text_blake3(),
            expected_artifact_blake3: Some(*structural.artifact_blake3()),
        },
    )
    .map_err(|e| {
        CliError::fail(
            e.code,
            format!("{label} container view binding failed: {e}"),
        )
    })
}

fn load_verified_npkg_with_provenance<'a>(
    raw_npkg: &'a [u8],
    label: &str,
) -> Result<(NpkgContainerView<'a>, NpkgRecipeProvenanceV1), CliError> {
    let view = open_verified_npkg_view(raw_npkg, label)?;
    let prov = NpkgRecipeProvenanceV1::extract_from_npkg_metadata(view.metadata_slice())
        .map_err(|e| CliError::fail(e.code, format!("{label} provenance parse failed: {e}")))?
        .ok_or_else(|| {
            CliError::fail(
                E_NPKG_RECIPE_MISSING_FIELD,
                format!("{label} lacks required embedded `recipe_provenance` in .npkg metadata"),
            )
        })?;
    prov.verify_against_npkg_view(&view, raw_npkg)
        .map_err(|e| CliError::fail(e.code, format!("{label} provenance binding failed: {e}")))?;
    verify_npkg_header_matches_provenance(&view, &prov, label)?;
    Ok((view, prov))
}

fn verify_npkg_header_matches_provenance(
    view: &NpkgContainerView<'_>,
    prov: &NpkgRecipeProvenanceV1,
    label: &str,
) -> Result<(), CliError> {
    let checks: [(&str, &str, String, &str); 3] = [
        (
            E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
            "contract_id",
            encode_hex(view.contract_id()),
            &prov.package_recipe.expected_contract_id,
        ),
        (
            E_NPKG_RECIPE_SLICE_MISMATCH,
            "abi_id",
            encode_hex(view.abi_id()),
            &prov.package_recipe.expected_abi_id,
        ),
        (
            E_NPKG_RECIPE_SLICE_MISMATCH,
            "artifact_blake3",
            encode_hex(view.artifact_blake3()),
            &prov.package_recipe.expected_output_blake3,
        ),
    ];
    for (code, field, actual, expected) in checks {
        ensure_cli_ok(actual == expected, code, || {
            format!("{label} container header {field} `{actual}` disagrees with provenance `{expected}`")
        })?;
    }
    Ok(())
}

fn cmd_npkg_diff(args: &[String]) -> Result<(), CliError> {
    let mut old_path: Option<PathBuf> = None;
    let mut new_path: Option<PathBuf> = None;
    let mut required_contract_id: Option<String> = None;
    let format = parse_value_flags_and_json(
        args,
        "noble npkg diff",
        vec![
            ("--old", ValueFlagSlot::Path(&mut old_path)),
            ("--new", ValueFlagSlot::Path(&mut new_path)),
            (
                "--required-contract-id",
                ValueFlagSlot::Str(&mut required_contract_id),
            ),
        ],
    )?;
    let old_file = old_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble npkg diff --old <A.npkg> --new <B.npkg> [--required-contract-id <64-HEX>] [--json]",
        )
    })?;
    let new_file = new_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble npkg diff --old <A.npkg> --new <B.npkg> [--required-contract-id <64-HEX>] [--json]",
        )
    })?;

    let old_bytes = read_regular_file_bounded(&old_file, NPKG_MAX_FILE_BYTES, "old .npkg")?;
    let new_bytes = read_regular_file_bounded(&new_file, NPKG_MAX_FILE_BYTES, "new .npkg")?;

    let (_old_view, old_prov) = load_verified_npkg_with_provenance(&old_bytes, "old .npkg")?;
    let (_new_view, new_prov) = load_verified_npkg_with_provenance(&new_bytes, "new .npkg")?;

    let effective_required_contract =
        resolve_optional_blake3_hex64(required_contract_id, "required_contract_id", || {
            old_prov.package_recipe.expected_contract_id.clone()
        })?;

    let diff = diff_npkg_provenance(&old_prov, &new_prov)
        .map_err(|e| CliError::fail(e.code, e.message))?;
    let upgrade_res =
        evaluate_npkg_upgrade_gate(&effective_required_contract, &old_prov, &new_prov);

    let NpkgSemanticDiff {
        package_cutoff,
        package_transform,
        callers_affected,
        slice_diffs,
        added_isa_profiles,
        removed_isa_profiles,
    } = diff;
    let (pkg_cutoff_str, _, _, _, pkg_cutoff_detail) = cutoff_metadata(&package_cutoff);

    let slice_diff_rows: Vec<Value> = slice_diffs
        .iter()
        .map(|sd| {
            let NpkgSliceSemanticDiff {
                isa_profile,
                old_slice_blake3,
                new_slice_blake3,
                byte_len_delta,
                transform_kind,
                rule_hashes,
                cutoff,
            } = sd;
            let (sd_cutoff_str, _, _, _, sd_cutoff_detail) = cutoff_metadata(cutoff);
            json!({
                "isa_profile": isa_profile,
                "old_slice_blake3": old_slice_blake3,
                "new_slice_blake3": new_slice_blake3,
                "byte_len_delta": byte_len_delta,
                "transform_kind": transform_kind.as_str(),
                "rule_hashes": rule_hashes,
                "cutoff": sd_cutoff_str,
                "cutoff_detail": sd_cutoff_detail,
            })
        })
        .collect();

    let (
        decision_label,
        decision_variant,
        compatible,
        hotswap_compatible,
        decision_detail,
        gate_err,
    ) = match &upgrade_res {
        Ok(NpkgUpgradeDecision::ReuseCachedNoReprove {
            canonical_ssa_blake3,
        }) => (
            "reuse_cached_no_reprove",
            "ReuseCachedNoReprove",
            true,
            true,
            json!({ "canonical_ssa_blake3": canonical_ssa_blake3 }),
            None,
        ),
        Ok(NpkgUpgradeDecision::HotSwapCallersUnaffected {
            contract_id,
            abi_id,
        }) => (
            "hot_swap_callers_unaffected",
            "HotSwapCallersUnaffected",
            true,
            true,
            json!({ "contract_id": contract_id, "abi_id": abi_id }),
            None,
        ),
        Ok(NpkgUpgradeDecision::ReverifyTargetAbiOnly {
            contract_id,
            old_abi_id,
            new_abi_id,
        }) => (
            "reverify_target_abi_only",
            "ReverifyTargetAbiOnly",
            true,
            false,
            json!({
                "contract_id": contract_id,
                "old_abi_id": old_abi_id,
                "new_abi_id": new_abi_id,
            }),
            None,
        ),
        Err(err) => (
            "reprove_and_relink_callers",
            "ReproveAndRelinkCallers",
            false,
            false,
            json!({
                "error_code": err.code,
                "reason": err.message,
            }),
            Some((err.code, err.message.clone())),
        ),
    };

    const NOTICE: &str = "4-layer semantic .npkg diff & upgrade-gate check ONLY — execution_admitted is strictly false until live authenticated admission.";
    match format {
        OutputFormat::Json => {
            let out = json!({
                "schema": SCHEMA_NPKG_RECIPE_PROVENANCE_V1,
                "old_provenance_blake3": old_prov.provenance_blake3,
                "new_provenance_blake3": new_prov.provenance_blake3,
                "required_contract_id": effective_required_contract,
                "old_contract_id": old_prov.package_recipe.expected_contract_id,
                "new_contract_id": new_prov.package_recipe.expected_contract_id,
                "package_transform": package_transform.as_str(),
                "package_cutoff": pkg_cutoff_str,
                "package_cutoff_detail": pkg_cutoff_detail,
                "callers_affected": callers_affected,
                "upgrade_decision": decision_label,
                "upgrade_decision_variant": decision_variant,
                "upgrade_decision_detail": decision_detail,
                "compatible": compatible,
                "hotswap_compatible": hotswap_compatible,
                "slice_diffs": slice_diff_rows,
                "added_isa_profiles": added_isa_profiles,
                "removed_isa_profiles": removed_isa_profiles,
                "execution_admitted": false,
                "notice": NOTICE,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!("Noble .npkg 4-Layer Semantic Diff");
            println!("  NOTICE                 : {NOTICE}");
            println!("  old_provenance_blake3  : {}", old_prov.provenance_blake3);
            println!("  new_provenance_blake3  : {}", new_prov.provenance_blake3);
            println!("  required_contract_id   : {effective_required_contract}");
            println!("  package_cutoff         : {pkg_cutoff_str}");
            println!("  callers_affected       : {callers_affected}");
            println!("  upgrade_decision       : {decision_variant} ({decision_label})");
            println!("  compatible             : {compatible}");
            println!("  hotswap_compatible     : {hotswap_compatible}");
            println!("  slice_diffs            : {}", slice_diffs.len());
            for sd in &slice_diffs {
                println!(
                    "    - {} delta={} B old={} new={}",
                    sd.isa_profile, sd.byte_len_delta, sd.old_slice_blake3, sd.new_slice_blake3
                );
            }
            println!("  execution_admitted     : false");
        }
    }

    if let Some((code, msg)) = gate_err {
        return Err(CliError::fail(code, msg));
    }
    Ok(())
}

fn cmd_npkg_reproduce(args: &[String]) -> Result<(), CliError> {
    let mut npkg_path: Option<PathBuf> = None;
    let mut source_path: Option<PathBuf> = None;
    let mut toolchain_blake3: Option<String> = None;
    let format = parse_value_flags_and_json(
        args,
        "noble npkg reproduce",
        vec![
            ("--npkg", ValueFlagSlot::Path(&mut npkg_path)),
            ("--source", ValueFlagSlot::Path(&mut source_path)),
            (
                "--toolchain-blake3",
                ValueFlagSlot::Str(&mut toolchain_blake3),
            ),
        ],
    )?;
    let npkg_file = npkg_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble npkg reproduce --npkg <PKG.npkg> --source <SRC.nssa> --toolchain-blake3 <64-HEX> [--json]",
        )
    })?;
    let src_file = source_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble npkg reproduce --npkg <PKG.npkg> --source <SRC.nssa> --toolchain-blake3 <64-HEX> [--json]",
        )
    })?;
    let actual_toolchain = toolchain_blake3.ok_or_else(|| {
        CliError::usage(
            "usage: noble npkg reproduce --npkg <PKG.npkg> --source <SRC.nssa> --toolchain-blake3 <64-HEX> [--json]",
        )
    })?;
    validate_blake3_hex64(&actual_toolchain, "toolchain_blake3")
        .map_err(|e| CliError::fail(e.code, e.message))?;

    let npkg_bytes = read_regular_file_bounded(&npkg_file, NPKG_MAX_FILE_BYTES, "npkg container")?;
    let src_bytes = read_regular_file_bounded(&src_file, MAX_MANIFEST_FILE_BYTES, "source .nssa")?;
    let src_str = String::from_utf8(src_bytes).map_err(|e| {
        CliError::fail(
            "E_RECIPE_INPUT_UTF8",
            format!("source .nssa is not valid UTF-8: {e}"),
        )
    })?;

    let (view, prov) = load_verified_npkg_with_provenance(&npkg_bytes, "npkg")?;
    if prov.slice_recipes.is_empty() {
        return Err(CliError::fail(
            E_NPKG_RECIPE_MISSING_SLICE,
            "npkg provenance must include at least one slice_recipes entry",
        ));
    }
    let view_contract_hex = encode_hex(view.contract_id());
    verify_npkg_header_matches_provenance(&view, &prov, "npkg")?;
    let actual_source_raw_b3 = encode_hex(blake3::hash(src_str.as_bytes()).as_bytes());
    let actual_canon_ssa_b3 = compute_alpha_canonical_ssa_blake3(&src_str);

    let pkg_toolchain_matched = prov.package_recipe.pinned_toolchain_blake3 == actual_toolchain;
    let pkg_ssa_matched = prov.package_recipe.parent_canonical_ssa_blake3 == actual_canon_ssa_b3
        && prov.package_recipe.expected_canonical_ssa_blake3 == actual_canon_ssa_b3;
    let actual_payload_b3 = encode_hex(view.structure().payload_blake3());
    let pkg_payload_matched = prov.package_recipe.expected_output_blake3 == actual_payload_b3;

    let pkg_parent_b3 =
        if prov.package_recipe.parent_blake3 == prov.package_recipe.parent_canonical_ssa_blake3 {
            actual_canon_ssa_b3.clone()
        } else {
            actual_source_raw_b3.clone()
        };
    let reproduced_pkg_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: pkg_parent_b3,
        parent_canonical_ssa_blake3: actual_canon_ssa_b3.clone(),
        parent_contract_id: prov.package_recipe.parent_contract_id.clone(),
        parent_abi_id: prov.package_recipe.parent_abi_id.clone(),
        pinned_toolchain_blake3: actual_toolchain.clone(),
        transform: prov.package_recipe.transform,
        rule_hashes: prov.package_recipe.rule_hashes.clone(),
        params_canonical_json: prov.package_recipe.params_canonical_json.clone(),
        expected_output_blake3: actual_payload_b3.clone(),
        expected_canonical_ssa_blake3: actual_canon_ssa_b3.clone(),
        expected_contract_id: prov.package_recipe.expected_contract_id.clone(),
        expected_abi_id: prov.package_recipe.expected_abi_id.clone(),
    })
    .map_err(|e| CliError::fail(e.code, e.message))?;

    let mut slice_reports: Vec<Value> = Vec::with_capacity(prov.slice_recipes.len());
    let mut reproduced_slices: Vec<NpkgSliceRecipeEntry> =
        Vec::with_capacity(prov.slice_recipes.len());
    let mut all_slices_matched = true;

    for entry in &prov.slice_recipes {
        let NpkgSliceRecipeEntry {
            isa_profile,
            slice_exec_blake3,
            slice_len_bytes,
            recipe,
        } = entry;

        let live_slice_bytes: &[u8] = match view.format() {
            NpkgContainerFormat::SingleIsaV1 => view.exec_text_slice(),
            NpkgContainerFormat::FatMultiIsaV1 | NpkgContainerFormat::FatMultiIsaV2 => {
                let Some(found) = view
                    .fat_slices()
                    .iter()
                    .find(|sl| sl.isa_profile().as_str() == isa_profile.as_str())
                else {
                    return Err(CliError::fail(
                        "E_NPKG_REPRODUCE_SLICE_MISSING",
                        format!("NFAT slice `{isa_profile}` missing from container"),
                    ));
                };
                found.payload_slice()
            }
        };

        if recipe.expected_contract_id != view_contract_hex {
            return Err(CliError::fail(
                E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
                format!(
                    "slice `{isa_profile}` expected_contract_id `{}` disagrees with container header contract_id `{view_contract_hex}`",
                    recipe.expected_contract_id
                ),
            ));
        }
        if recipe.expected_output_blake3 != *slice_exec_blake3 {
            return Err(CliError::fail(
                E_NPKG_RECIPE_SLICE_MISMATCH,
                format!(
                    "slice `{isa_profile}` recipe.expected_output_blake3 `{}` disagrees with slice_exec_blake3 `{slice_exec_blake3}`",
                    recipe.expected_output_blake3
                ),
            ));
        }

        let live_slice_b3 = encode_hex(blake3::hash(live_slice_bytes).as_bytes());
        let live_slice_len = u64::try_from(live_slice_bytes.len()).map_err(|_| {
            CliError::fail("E_NPKG_REPRODUCE_INVALID", "live slice length overflow")
        })?;
        let slice_tc_ok = recipe.pinned_toolchain_blake3 == actual_toolchain;
        let slice_ssa_ok = recipe.parent_canonical_ssa_blake3 == actual_canon_ssa_b3
            && recipe.expected_canonical_ssa_blake3 == actual_canon_ssa_b3;
        let slice_bytes_ok =
            &live_slice_b3 == slice_exec_blake3 && live_slice_len == *slice_len_bytes;
        let slice_replay_ok = recipe
            .verify_replayed_output(live_slice_bytes, &actual_toolchain)
            .is_ok();
        let slice_matched = slice_tc_ok && slice_ssa_ok && slice_bytes_ok && slice_replay_ok;
        if !slice_matched {
            all_slices_matched = false;
        }

        let slice_parent_b3 = if recipe.parent_blake3 == recipe.parent_canonical_ssa_blake3 {
            actual_canon_ssa_b3.clone()
        } else {
            actual_source_raw_b3.clone()
        };
        let rebuilt_slice_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
            parent_blake3: slice_parent_b3,
            parent_canonical_ssa_blake3: actual_canon_ssa_b3.clone(),
            parent_contract_id: recipe.parent_contract_id.clone(),
            parent_abi_id: recipe.parent_abi_id.clone(),
            pinned_toolchain_blake3: actual_toolchain.clone(),
            transform: recipe.transform,
            rule_hashes: recipe.rule_hashes.clone(),
            params_canonical_json: recipe.params_canonical_json.clone(),
            expected_output_blake3: live_slice_b3.clone(),
            expected_canonical_ssa_blake3: actual_canon_ssa_b3.clone(),
            expected_contract_id: recipe.expected_contract_id.clone(),
            expected_abi_id: recipe.expected_abi_id.clone(),
        })
        .map_err(|e| CliError::fail(e.code, e.message))?;

        let rebuilt_entry = NpkgSliceRecipeEntry::new(
            isa_profile.clone(),
            live_slice_b3.clone(),
            live_slice_len,
            rebuilt_slice_recipe,
        )
        .map_err(|e| CliError::fail(e.code, e.message))?;
        reproduced_slices.push(rebuilt_entry);

        slice_reports.push(json!({
            "isa_profile": isa_profile,
            "expected_slice_blake3": slice_exec_blake3,
            "actual_slice_blake3": live_slice_b3,
            "slice_len_bytes": live_slice_len,
            "toolchain_matched": slice_tc_ok,
            "source_canonical_ssa_matched": slice_ssa_ok,
            "replay_output_verified": slice_replay_ok,
            "matched": slice_matched,
        }));
    }

    let reproduced_prov = NpkgRecipeProvenanceV1::build(reproduced_pkg_recipe, reproduced_slices)
        .map_err(|e| CliError::fail(e.code, e.message))?;
    let provenance_matched = reproduced_prov.provenance_blake3 == prov.provenance_blake3;
    let matched = pkg_toolchain_matched
        && pkg_ssa_matched
        && pkg_payload_matched
        && all_slices_matched
        && provenance_matched;

    const NOTICE: &str = "Deterministic .npkg provenance reproduction check ONLY — execution_admitted is strictly false.";
    match format {
        OutputFormat::Json => {
            let out = json!({
                "schema": SCHEMA_NPKG_RECIPE_PROVENANCE_V1,
                "matched": matched,
                "provenance_blake3_matched": provenance_matched,
                "expected_provenance_blake3": prov.provenance_blake3,
                "reproduced_provenance_blake3": reproduced_prov.provenance_blake3,
                "source_raw_blake3": actual_source_raw_b3,
                "source_canonical_ssa_blake3": actual_canon_ssa_b3,
                "expected_canonical_ssa_blake3": prov.package_recipe.expected_canonical_ssa_blake3,
                "source_canonical_ssa_matched": pkg_ssa_matched,
                "toolchain_blake3": actual_toolchain,
                "expected_toolchain_blake3": prov.package_recipe.pinned_toolchain_blake3,
                "toolchain_matched": pkg_toolchain_matched,
                "payload_blake3": actual_payload_b3,
                "payload_matched": pkg_payload_matched,
                "slices": slice_reports,
                "execution_admitted": false,
                "notice": NOTICE,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => print_kv_report(
            &format!(
                "Noble .npkg Reproducibility Check ({})",
                npkg_file.display()
            ),
            26,
            &[
                ("NOTICE", NOTICE.to_string()),
                ("matched", matched.to_string()),
                ("provenance_blake3_matched", provenance_matched.to_string()),
                ("expected_provenance_b3", prov.provenance_blake3.clone()),
                (
                    "reproduced_provenance_b3",
                    reproduced_prov.provenance_blake3.clone(),
                ),
                ("source_canonical_ssa_ok", pkg_ssa_matched.to_string()),
                ("toolchain_matched", pkg_toolchain_matched.to_string()),
                ("slices_verified", slice_reports.len().to_string()),
                ("execution_admitted", "false".to_string()),
            ],
        ),
    }

    if !matched {
        if !pkg_toolchain_matched {
            return Err(CliError::fail(
                E_RECIPE_TOOLCHAIN_MISMATCH,
                format!(
                    "toolchain mismatch: provenance pins `{}`, got `{actual_toolchain}`",
                    prov.package_recipe.pinned_toolchain_blake3
                ),
            ));
        }
        if !pkg_ssa_matched {
            return Err(CliError::fail(
                "E_NPKG_REPRODUCE_SOURCE_MISMATCH",
                format!(
                    "source canonical SSA mismatch: provenance expects `{}`, got `{actual_canon_ssa_b3}`",
                    prov.package_recipe.expected_canonical_ssa_blake3
                ),
            ));
        }
        return Err(CliError::fail(
            "E_NPKG_REPRODUCE_MISMATCH",
            format!(
                "reproduced provenance_blake3 `{}` disagrees with embedded `{}`",
                reproduced_prov.provenance_blake3, prov.provenance_blake3
            ),
        ));
    }
    Ok(())
}

fn cmd_npkg_inspect_witness(args: &[String]) -> Result<(), CliError> {
    let mut npkg_path: Option<PathBuf> = None;
    let format = parse_value_flags_and_json(
        args,
        "noble npkg inspect-witness",
        vec![("--npkg", ValueFlagSlot::Path(&mut npkg_path))],
    )?;
    let npkg_file = npkg_path.ok_or_else(|| {
        CliError::usage("usage: noble npkg inspect-witness --npkg <PKG.npkg> [--json]")
    })?;

    let npkg_bytes = read_regular_file_bounded(&npkg_file, NPKG_MAX_FILE_BYTES, "npkg container")?;
    let view = open_verified_npkg_view(&npkg_bytes, "npkg")?;
    let witness_bytes = view.witness_slice();
    ensure_cli_ok(!witness_bytes.is_empty(), "E_NPKG_WITNESS_MISSING", || {
        format!(
            ".npkg container `{}` has no embedded witness section",
            npkg_file.display()
        )
    })?;

    let compact = NpkgCompactWitnessV1::from_json_bytes(witness_bytes)
        .map_err(|e| CliError::fail(e.code, format!("invalid compact witness: {e}")))?;

    let trust_role_str = match compact.trust_role() {
        NpkgCompactWitnessTrustRole::TransportPointerOrTraceOnly => {
            "transport_pointer_or_trace_only"
        }
    };

    // If embedded recipe provenance is present, verify it against the container view too.
    let maybe_prov = NpkgRecipeProvenanceV1::extract_from_npkg_metadata(view.metadata_slice())
        .map_err(|e| CliError::fail(e.code, format!("embedded provenance invalid: {e}")))?;
    if let Some(ref prov) = maybe_prov {
        prov.verify_against_npkg_view(&view, &npkg_bytes)
            .map_err(|e| CliError::fail(e.code, format!("embedded provenance mismatch: {e}")))?;
    }

    let candidate_slices: Vec<(String, String)> = match view.format() {
        NpkgContainerFormat::SingleIsaV1 => vec![(
            "single_isa_v1".to_string(),
            encode_hex(view.exec_text_blake3()),
        )],
        NpkgContainerFormat::FatMultiIsaV1 | NpkgContainerFormat::FatMultiIsaV2 => view
            .fat_slices()
            .iter()
            .map(|sl| {
                (
                    sl.isa_profile().as_str().to_string(),
                    encode_hex(sl.artifact_blake3()),
                )
            })
            .collect(),
    };

    let (bound_slice_isa, bound_slice_blake3) = match &compact.witness_kind {
        NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
            base_slice_blake3: _,
            optimized_slice_blake3,
            base_receipt_blake3: _,
            rule_hashes: _,
            rule_offsets: _,
            ct_checked_final_program: _,
            step_bound_non_increasing: _,
            byte_len_before: _,
            byte_len_after: _,
        } => {
            let Some((isa, slice_b3)) = candidate_slices
                .iter()
                .find(|(_, b3)| compact.verify_against_slice_digest(b3).is_ok())
            else {
                return Err(CliError::fail(
                    E_NPKG_WITNESS_SLICE_MISMATCH,
                    format!(
                        "ProvedRewriteTraceWitness optimized_slice_blake3 `{optimized_slice_blake3}` matches no slice in .npkg container"
                    ),
                ));
            };
            (isa.clone(), slice_b3.clone())
        }
        NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
            full_proof_blake3: _,
            manifest_castore_root: _,
            chunk_count: _,
            total_logical_bytes: _,
            shared_base_chunks: _,
        } => {
            let (isa, slice_b3) = candidate_slices.first().cloned().ok_or_else(|| {
                CliError::fail(
                    E_NPKG_WITNESS_SLICE_MISMATCH,
                    "container has no slices to bind against compact witness",
                )
            })?;
            compact
                .verify_against_slice_digest(&slice_b3)
                .map_err(|e| CliError::fail(e.code, e.message))?;
            (isa, slice_b3)
        }
    };

    let compact_witness_bytes = witness_bytes.len();
    let (kind_str, kind_variant, full_witness_bytes_ref, detail_json) = match &compact.witness_kind
    {
        NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
            full_proof_blake3,
            manifest_castore_root,
            chunk_count,
            total_logical_bytes,
            shared_base_chunks,
        } => (
            "chunked_castore_manifest_ref",
            "ChunkedCastoreManifestRef",
            *total_logical_bytes,
            json!({
                "full_proof_blake3": full_proof_blake3,
                "manifest_castore_root": manifest_castore_root,
                "chunk_count": chunk_count,
                "total_logical_bytes": total_logical_bytes,
                "shared_base_chunks": shared_base_chunks,
            }),
        ),
        NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
            base_slice_blake3,
            optimized_slice_blake3,
            base_receipt_blake3,
            rule_hashes,
            rule_offsets,
            ct_checked_final_program,
            step_bound_non_increasing,
            byte_len_before,
            byte_len_after,
        } => (
            "proved_rewrite_trace_witness",
            "ProvedRewriteTraceWitness",
            u64::from(*byte_len_before),
            json!({
                "base_slice_blake3": base_slice_blake3,
                "optimized_slice_blake3": optimized_slice_blake3,
                "base_receipt_blake3": base_receipt_blake3,
                "rule_count": rule_hashes.len(),
                "rule_hashes": rule_hashes,
                "rule_offsets": rule_offsets,
                "ct_checked_final_program": ct_checked_final_program,
                "step_bound_non_increasing": step_bound_non_increasing,
                "byte_len_before": byte_len_before,
                "byte_len_after": byte_len_after,
            }),
        ),
    };

    const NOTICE: &str = "Compact .npkg witness is strictly transport_pointer_or_trace_only — NEVER standalone execution admission (execution_admitted=false).";
    match format {
        OutputFormat::Json => {
            let out = json!({
                "schema": compact.schema,
                "witness_blake3": compact.witness_blake3,
                "witness_kind": kind_str,
                "witness_kind_variant": kind_variant,
                "trust_role": trust_role_str,
                "execution_admitted": false,
                "compact_witness_bytes": compact_witness_bytes,
                "full_witness_reference_bytes": full_witness_bytes_ref,
                "bound_slice_isa": bound_slice_isa,
                "bound_slice_blake3": bound_slice_blake3,
                "slice_binding_verified": true,
                "provenance_present": maybe_prov.is_some(),
                "provenance_blake3": maybe_prov.as_ref().map(|p| p.provenance_blake3.as_str()),
                "detail": detail_json,
                "notice": NOTICE,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!(
                "Noble .npkg Compact Witness Inspection ({})",
                npkg_file.display()
            );
            println!("  NOTICE                       : {NOTICE}");
            println!("  schema                       : {}", compact.schema);
            println!(
                "  witness_blake3               : {}",
                compact.witness_blake3
            );
            println!("  witness_kind                 : {kind_variant} ({kind_str})");
            println!("  trust_role                   : {trust_role_str}");
            println!("  compact_witness_bytes        : {compact_witness_bytes} B");
            println!("  full_witness_reference_bytes : {full_witness_bytes_ref} B");
            println!("  bound_slice_isa              : {bound_slice_isa}");
            println!("  bound_slice_blake3           : {bound_slice_blake3}");
            println!("  provenance_present           : {}", maybe_prov.is_some());
            println!("  execution_admitted           : false");
        }
    }
    Ok(())
}
