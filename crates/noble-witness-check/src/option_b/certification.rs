use super::{
    decode_strict_hex_32, parse_ssa_checked, req_wc, verify_spec_profile_manifest_json, werr,
    LeanTrustOptions, OptionBPinnedBaseClosure, OptionBStandaloneRequest, PinnedToolchain,
    WitnessCheckError, E_OPTB_SPEC_VERIFICATION_REQUIRED,
};
use noble_pcc::release::{
    certify_option_b_export_from_ssa, spec_manifest::parse_untrusted_spec_profile_manifest_json,
    ArtifactByteListLayout, BehavioralSpecPin, ConsumerStoreWorldSpec,
    OptionBExportConsumerSsaCertifyRequest, OptionBProgBindingMode,
};
pub fn certify_store_world_export(
    req: &OptionBStandaloneRequest<'_>,
    nonvacuous_theorem_name: &str,
) -> Result<noble_pcc::release::ReleaseReceipt, WitnessCheckError> {
    let (Some(src), Some(prog_def_name), Some(entry_pre_def_name), Some(cfg)) = (
        req.ssa_source,
        req.prog_def_name,
        req.entry_pre_def_name,
        req.live_replay,
    ) else {
        return Err(werr(
            "E_USAGE",
            "--nonvacuous-theorem requires --ssa, --prog-def, --entry-pre-def and --live-replay",
        ));
    };
    let (parsed, manifest, artifact_blake3) = (
        parse_ssa_checked(src, req.expected_candidate_ssa_blake3)?,
        verify_spec_profile_manifest_json(req.manifest_json, req.pubkey, req.resolved_sw_imports)?,
        decode_strict_hex_32(req.expected_artifact_blake3, "artifact_blake3")?,
    );
    if let Some(hex) = req.expected_prop_merkle_blake3 {
        req_wc!(
            &decode_strict_hex_32(hex, "expected_prop_merkle")?
                == manifest.target_theorem_ast_blake3(),
            "E_RELEASE_OPTB_MANIFEST_MISMATCH",
            "theorem digest mismatch"
        );
    }
    let pin = match (req.spec_def_name, req.spec_ast_blake3) {
        (None, None) if req.require_spec_verified => {
            return Err(werr(
                E_OPTB_SPEC_VERIFICATION_REQUIRED,
                "missing frozen spec digest",
            ))
        }
        (None, None) => None,
        (Some(_), None) => {
            return Err(werr("E_OPTB_BINDING_MISMATCH", "missing --spec-ast-blake3"))
        }
        (name, Some(hex)) => {
            let p = BehavioralSpecPin {
                expected_ast_blake3: decode_strict_hex_32(hex, "spec_ast_blake3")?,
            };
            req_wc!(
                !name.is_some_and(|n| n != p.definition_name()),
                "E_OPTB_BINDING_MISMATCH",
                "spec def must be content-addressed"
            );
            Some(p)
        }
    };
    certify_option_b_export_from_ssa(
        PinnedToolchain::verify(&cfg.lean_bin, &LeanTrustOptions::default())?,
        cfg.timeout_ms,
        OptionBExportConsumerSsaCertifyRequest {
            raw_ndjson: req.raw_ndjson,
            consumer_spec: ConsumerStoreWorldSpec {
                parsed_ssa: &parsed,
                spec_id: *manifest.spec_id(),
                contract_id: *manifest.contract_id(),
                abi_id: *manifest.abi_id(),
                artifact_blake3,
                artifact_len: req.artifact_len,
                artifact_layout: if req.artifact_chunked {
                    ArtifactByteListLayout::ChunkedListOfLists
                } else {
                    ArtifactByteListLayout::FlatListUInt8
                },
                theorem_name: req.target_theorem,
                artifact_def_name: req.artifact_def_name,
                prog_def_name,
                entry_pre_def_name,
                max_stack_bytes: manifest.max_stack_bytes(),
                prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
                nonvacuous_theorem_name,
                behavioral_spec: pin.as_ref(),
            },
            pinned_base: &OptionBPinnedBaseClosure::compiled_in_store_world(),
            untrusted_manifest: &parse_untrusted_spec_profile_manifest_json(req.manifest_json)?,
            pinned_lms_pubkey: req.pubkey,
            admitted_sw_imports: req.resolved_sw_imports,
        },
    )
}
