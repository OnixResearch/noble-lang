//! Live consumer-owned StoreWorld proofs. Structural checks cannot construct this result.
use super::{
    decode_strict_hex_32, parse_store_world_ssa_with_resolver, verify_spec_profile_manifest_json,
    werr, BuiltinCalleeResolver, LeanTrustOptions, OptionBPinnedBaseClosure,
    OptionBStandaloneRequest, PinnedToolchain, WitnessCheckError,
    E_OPTB_SPEC_VERIFICATION_REQUIRED,
};

/// Never infer the execution obligation or any of its definitions from the export. The
/// separately supplied entry witness must inhabit the exact precondition at the signed bound.
pub fn certify_store_world_export(
    req: &OptionBStandaloneRequest<'_>,
    nonvacuous_theorem_name: &str,
) -> Result<noble_pcc::release::ReleaseReceipt, WitnessCheckError> {
    use noble_pcc::release::spec_manifest::parse_untrusted_spec_profile_manifest_json;
    use noble_pcc::release::{
        certify_option_b_export_from_ssa, ArtifactByteListLayout, BehavioralSpecPin,
        ConsumerStoreWorldSpec, OptionBExportConsumerSsaCertifyRequest, OptionBProgBindingMode,
    };
    let (Some(src), Some(prog_def_name), Some(entry_pre_def_name), Some(cfg)) =
        (req.ssa_source, req.prog_def_name, req.entry_pre_def_name, req.live_replay)
    else {
        return Err(werr("E_USAGE", "--nonvacuous-theorem requires --ssa, --prog-def, --entry-pre-def and --live-replay"));
    };
    let parsed = parse_store_world_ssa_with_resolver(src, &BuiltinCalleeResolver::with_builtin_proved_kernels())
        .map_err(|e| werr("E_OPTB_SSA_PARSE_FAILED", format!("failed parsing --ssa: {e:?}")))?;
    if parsed.ssa_blake3() != req.expected_candidate_ssa_blake3 {
        return Err(werr("E_OPTB_BINDING_MISMATCH", "candidate SSA does not match parsed source"));
    }
    let manifest = verify_spec_profile_manifest_json(req.manifest_json, req.pubkey, req.resolved_sw_imports)
        .map_err(WitnessCheckError::from_denial)?;
    let artifact_blake3 = decode_strict_hex_32(req.expected_artifact_blake3, "artifact_blake3")?;
    if let Some(hex) = req.expected_prop_merkle_blake3 {
        if &decode_strict_hex_32(hex, "expected_prop_merkle")? != manifest.target_theorem_ast_blake3() {
            return Err(werr("E_RELEASE_OPTB_MANIFEST_MISMATCH", "expected theorem digest differs from signed profile"));
        }
    }
    let pin = match (req.spec_def_name, req.spec_ast_blake3) {
        (None, None) if req.require_spec_verified => return Err(werr(E_OPTB_SPEC_VERIFICATION_REQUIRED, "missing frozen spec digest")),
        (None, None) => None,
        (name, Some(hex)) => {
            let expected_ast_blake3 = decode_strict_hex_32(hex, "spec_ast_blake3")?;
            let pin = BehavioralSpecPin { expected_ast_blake3 };
            if name.is_some_and(|n| n != pin.definition_name()) {
                return Err(werr("E_OPTB_BINDING_MISMATCH", "spec definition must be content-addressed"));
            }
            Some(pin)
        }
        (Some(_), None) => return Err(werr("E_OPTB_BINDING_MISMATCH", "missing --spec-ast-blake3")),
    };
    let consumer_spec = ConsumerStoreWorldSpec {
        parsed_ssa: &parsed,
        spec_id: *manifest.spec_id(), contract_id: *manifest.contract_id(), abi_id: *manifest.abi_id(),
        artifact_blake3, artifact_len: req.artifact_len,
        artifact_layout: if req.artifact_chunked { ArtifactByteListLayout::ChunkedListOfLists } else { ArtifactByteListLayout::FlatListUInt8 },
        theorem_name: req.target_theorem, artifact_def_name: req.artifact_def_name, prog_def_name,
        entry_pre_def_name, max_stack_bytes: manifest.max_stack_bytes(),
        prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
        nonvacuous_theorem_name, behavioral_spec: pin.as_ref(),
    };
    let untrusted_manifest = parse_untrusted_spec_profile_manifest_json(req.manifest_json)
        .map_err(WitnessCheckError::from_denial)?;
    let strict_trust = LeanTrustOptions {
        expected_lean_blake3: None, expected_libleanshared_blake3: None,
        expected_lean_sha256: None, expected_libleanshared_sha256: None,
        allow_unpinned_lean: false, allow_unpinned_semantics: false,
        expected_source_closure: None, expected_olean_blake3: std::collections::BTreeMap::new(),
        require_pinned_oleans: false, allow_unpinned_base_cache: false,
    };
    let toolchain = PinnedToolchain::verify(&cfg.lean_bin, &strict_trust)
        .map_err(WitnessCheckError::from_denial)?;
    certify_option_b_export_from_ssa(toolchain, cfg.timeout_ms, OptionBExportConsumerSsaCertifyRequest {
        raw_ndjson: req.raw_ndjson, consumer_spec,
        pinned_base: &OptionBPinnedBaseClosure::compiled_in_store_world(),
        untrusted_manifest: &untrusted_manifest, pinned_lms_pubkey: req.pubkey,
        admitted_sw_imports: req.resolved_sw_imports,
    })
    .map_err(WitnessCheckError::from_denial)
}
