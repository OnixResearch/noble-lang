use super::*;
use alloc::borrow::ToOwned;
use noble_pcc::release::spec_manifest::parse_untrusted_spec_profile_manifest_json as parse_man;
use noble_verify_core::ports::HostIoPort;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn certify_store_world_export<P: HostIoPort>(
    io: &P,
    r: &OptionBStandaloneRequest<'_>,
    nonvacuous_theorem_name: &str,
) -> WRes<ReleaseReceipt> {
    let (src, prog_def_name, entry_pre_def_name, cfg) = match (
        r.ssa_source,
        r.prog_def_name,
        r.entry_pre_def_name,
        r.live_replay,
    ) {
        (Some(a), Some(b), Some(c), Some(d)) => (a, b, c, d),
        _ => {
            return Err(werr(
                "E_USAGE",
                "missing --ssa/--prog-def/--entry-pre-def/--live-replay".to_owned(),
            ))
        }
    };
    let parsed = parse_ssa_checked(src, r.expected_candidate_ssa_blake3)?;
    let (m, artifact_blake3) = verify_manifest_and_artifact(r)?;
    let pin = match (r.spec_def_name, r.spec_ast_blake3) {
        (None, None) if r.require_spec_verified => {
            return Err(werr(E_OPTB_SPEC_VERIFICATION_REQUIRED, "spec".to_owned()))
        }
        (None, None) => None,
        (Some(_), None) => return Err(werr(BM, "spec_ast".to_owned())),
        (nm, Some(hex)) => {
            let p = BehavioralSpecPin {
                expected_ast_blake3: h32(hex)?,
            };
            if let Some(n) = nm {
                let expected_dn = p.definition_name();
                if n != expected_dn.as_str() {
                    return Err(werr(BM, "spec def".to_owned()));
                }
            }
            Some(p)
        }
    };
    let trust = LeanTrustOptions {
        expected_lean_blake3: None,
        expected_libleanshared_blake3: None,
        expected_lean_sha256: None,
        expected_libleanshared_sha256: None,
        expected_source_closure: None,
        allow_unpinned_lean: false,
        allow_unpinned_semantics: false,
        require_pinned_oleans: false,
        allow_unpinned_base_cache: false,
        expected_olean_blake3: alloc::collections::BTreeMap::new(),
    };
    let tc = PinnedToolchain::verify(io, cfg.lean_bin.as_str(), &trust)?;
    let untrusted_manifest = parse_man(r.manifest_json)?;
    let pinned_base = base_sw();
    certify_option_b_export_from_ssa(
        io,
        tc,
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
                artifact_layout: if r.artifact_chunked {
                    ArtifactByteListLayout::ChunkedListOfLists
                } else {
                    ArtifactByteListLayout::FlatListUInt8
                },
                theorem_name: r.target_theorem,
                artifact_def_name: r.artifact_def_name,
                prog_def_name,
                entry_pre_def_name,
                max_stack_bytes: m.max_stack_bytes(),
                prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
                nonvacuous_theorem_name,
                behavioral_spec: pin.as_ref(),
            },
            pinned_base: &pinned_base,
            untrusted_manifest: &untrusted_manifest,
            pinned_lms_pubkey: r.pubkey,
            admitted_sw_imports: r.resolved_sw_imports,
        },
    )
}
