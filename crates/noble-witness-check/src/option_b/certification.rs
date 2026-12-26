use super::*;
use crate::dec32;
use noble_pcc::release::spec_manifest::parse_untrusted_spec_profile_manifest_json as parse_man;
pub fn certify_store_world_export(
    r: &OptionBStandaloneRequest<'_>,
    nonvacuous_theorem_name: &str,
) -> WRes<ReleaseReceipt> {
    let (Some(src), Some(prog_def_name), Some(entry_pre_def_name), Some(cfg)) = (
        r.ssa_source,
        r.prog_def_name,
        r.entry_pre_def_name,
        r.live_replay,
    ) else {
        return Err(werr(
            "E_USAGE",
            "missing --ssa/--prog-def/--entry-pre-def/--live-replay",
        ));
    };
    let parsed = parse_ssa_checked(src, r.expected_candidate_ssa_blake3)?;
    let (m, artifact_blake3) = verify_manifest_and_artifact(r)?;
    let pin = match (r.spec_def_name, r.spec_ast_blake3) {
        (None, None) if r.require_spec_verified => {
            return Err(werr(E_OPTB_SPEC_VERIFICATION_REQUIRED, "spec"))
        }
        (None, None) => None,
        (Some(_), None) => return Err(werr(BM, "spec_ast")),
        (nm, Some(hex)) => {
            let p = BehavioralSpecPin {
                expected_ast_blake3: dec32!(hex, "spec_ast"),
            };
            req_wc!(
                !nm.is_some_and(|n| n != p.definition_name()),
                BM,
                "spec def"
            );
            Some(p)
        }
    };
    let artifact_layout = if r.artifact_chunked {
        ArtifactByteListLayout::ChunkedListOfLists
    } else {
        ArtifactByteListLayout::FlatListUInt8
    };
    certify_option_b_export_from_ssa(
        PinnedToolchain::verify(&cfg.lean_bin, &LeanTrustOptions::default())?,
        cfg.timeout_ms,
        OptionBExportConsumerSsaCertifyRequest {
            raw_ndjson: r.raw_ndjson,
            consumer_spec: ConsumerStoreWorldSpec {
                parsed_ssa: &parsed,
                spec_id: *m.spec_id(),
                contract_id: *m.contract_id(),
                abi_id: *m.abi_id(),
                artifact_blake3,
                artifact_len: r.artifact_len,
                artifact_layout,
                theorem_name: r.target_theorem,
                artifact_def_name: r.artifact_def_name,
                prog_def_name,
                entry_pre_def_name,
                max_stack_bytes: m.max_stack_bytes(),
                prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
                nonvacuous_theorem_name,
                behavioral_spec: pin.as_ref(),
            },
            pinned_base: &OptionBPinnedBaseClosure::compiled_in_store_world(),
            untrusted_manifest: &parse_man(r.manifest_json)?,
            pinned_lms_pubkey: r.pubkey,
            admitted_sw_imports: r.resolved_sw_imports,
        },
    )
}
