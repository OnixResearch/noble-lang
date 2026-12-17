//! Live consumer-owned StoreWorld proofs. Structural checks cannot construct this result.
use super::release_bundle::{
    certify_release_bundle_slices, CertifiedReleaseBundle, ClaimEvidenceTier,
    ReleaseSymbolSliceSpec, SymbolSliceEvidence, SymbolSliceKey,
    E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN, E_RELEASE_MISSING_SPEC_VERIFIED,
    E_RELEASE_NON_UNIVERSAL_EVIDENCE,
};
use super::{
    decode_strict_hex_32, encode_hex, parse_store_world_ssa_with_resolver,
    verify_spec_profile_manifest_json, werr, BTreeMap, BoundObligationSexp, BuiltinCalleeResolver,
    LeanTrustOptions, OptionBPinnedBaseClosure, OptionBStandaloneRequest, PinnedToolchain,
    Serialize, WitnessCheckError, E_OPTB_SPEC_VERIFICATION_REQUIRED,
};
use noble_pcc::release::receipt::VerificationDepth;

/// Never infer the execution obligation or any of its definitions from the export. The
/// separately supplied entry witness must inhabit the exact precondition at the signed bound.
pub fn certify_store_world_export(
    req: &OptionBStandaloneRequest<'_>,
    nonvacuous_theorem_name: &str,
) -> Result<noble_pcc::release::ReleaseReceipt, WitnessCheckError> {
    certify_with_profile(req, nonvacuous_theorem_name).map(|(receipt, _)| receipt)
}

pub(super) fn certify_with_profile(
    req: &OptionBStandaloneRequest<'_>,
    nonvacuous_theorem_name: &str,
) -> Result<(noble_pcc::release::ReleaseReceipt, noble_pcc::release::spec_manifest::VerifiedSpecProfileManifest), WitnessCheckError> {
    use noble_pcc::release::{
        certify_option_b_export_from_ssa, ArtifactByteListLayout, BehavioralSpecPin,
        ConsumerStoreWorldSpec, OptionBExportConsumerSsaCertifyRequest, OptionBProgBindingMode,
    };
    use noble_pcc::release::spec_manifest::parse_untrusted_spec_profile_manifest_json;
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
    if let Some(raw) = req.obligation_sexp {
        let ob = BoundObligationSexp::parse_and_verify_against_manifest(raw, &manifest)
            .map_err(|e| werr(e.code, e.message))?;
        if ob.artifact_blake3() != &artifact_blake3 || ob.target_theorem_ast_blake3() != manifest.target_theorem_ast_blake3() {
            return Err(werr("E_OPTB_BINDING_MISMATCH", "obligation disagrees with artifact or signed theorem"));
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
        expected_lean_blake3: None,
        expected_libleanshared_blake3: None,
        expected_lean_sha256: None,
        expected_libleanshared_sha256: None,
        allow_unpinned_lean: false,
        allow_unpinned_semantics: false,
        expected_source_closure: None,
        expected_olean_blake3: std::collections::BTreeMap::new(),
        require_pinned_oleans: false,
        allow_unpinned_base_cache: false,
    };
    let toolchain = PinnedToolchain::verify(&cfg.lean_bin, &strict_trust)
        .map_err(WitnessCheckError::from_denial)?;
    let receipt = certify_option_b_export_from_ssa(toolchain, cfg.timeout_ms, OptionBExportConsumerSsaCertifyRequest {
        raw_ndjson: req.raw_ndjson, consumer_spec, pinned_base: &OptionBPinnedBaseClosure::compiled_in_store_world(),
        untrusted_manifest: &untrusted_manifest, pinned_lms_pubkey: req.pubkey, admitted_sw_imports: req.resolved_sw_imports,
    }).map_err(WitnessCheckError::from_denial)?;
    Ok((receipt, manifest))
}

/// Inputs must come from the consumer, not be selected by the package. Each export is
/// checked again against the parsed source, signed profile and exact executable slice.
pub struct StoreWorldSymbolRequest<'a> {
    pub request: OptionBStandaloneRequest<'a>,
    pub nonvacuous_theorem: &'a str,
}

/// Proof of the individual StoreWorld symbol contracts, not of arbitrary composition.
/// The package hash prevents carrying this result to another image or ISA slice.
#[derive(Debug, Serialize)]
pub struct CertifiedStoreWorldSymbols<'a> {
    npkg_blake3: &'a str,
    receipts: BTreeMap<&'a str, noble_pcc::release::ReleaseReceipt>,
    proven_execution_bounds: BTreeMap<&'a str, crate::CertifiedExecutionBound>,
}

impl CertifiedStoreWorldSymbols<'_> {
    pub fn npkg_blake3(&self) -> &str { self.npkg_blake3 }
    pub fn receipts(&self) -> &BTreeMap<&str, noble_pcc::release::ReleaseReceipt> { &self.receipts }
    pub fn proven_execution_bounds(&self) -> &BTreeMap<&str, crate::CertifiedExecutionBound> { &self.proven_execution_bounds }
}

/// A separate, opt-in all-symbol proof path. A static witness is sufficient *input*:
/// we replay the exact export in each request, never trust its recorded depth or counts.
pub fn certify_npkg_store_world<'a>(
    pkg: &'a crate::VerifiedNpkgWitness,
    consumers: &BTreeMap<String, StoreWorldSymbolRequest<'_>>,
) -> Result<CertifiedStoreWorldSymbols<'a>, WitnessCheckError> {
    let coverage = || werr("E_NPKG_PROOF_COVERAGE", "one signed receipt and one consumer obligation required per exported symbol");
    let bundle = pkg.symbol_receipts().ok_or_else(coverage)?;
    let count = pkg.exported_symbol_count();
    if count == 0 || count != consumers.len() || count != bundle.symbols().len()
        || !bundle.all_exported_symbols_bound() || count != pkg.authenticated_symbol_count()
    {
        return Err(coverage());
    }
    let entries: BTreeMap<_, _> = bundle.symbols().iter().map(|s| (s.symbol_name(), s)).collect();
    let (mut receipts, mut proven_execution_bounds) = (BTreeMap::new(), BTreeMap::new());
    for symbol in pkg.symbols() {
        if let Some(pkg_isa) = pkg.target_isa() {
            if symbol.isa() != pkg_isa {
                return Err(werr(
                    E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                    format!(
                        "symbol `{}` ISA `{}` disagrees with verified package target_isa `{pkg_isa}`",
                        symbol.name(),
                        symbol.isa()
                    ),
                ));
            }
        }
        let (name, entry, input) = (symbol.name(), entries.get(symbol.name()).ok_or_else(coverage)?, consumers.get(symbol.name()).ok_or_else(coverage)?);
        let req = &input.request;
        let mismatch = || werr("E_NPKG_PROOF_MISMATCH", format!("consumer proof for `{name}` disagrees with packaged symbol, profile or receipt"));
        if symbol.slice_blake3() != req.expected_artifact_blake3 || entry.artifact_blake3() != symbol.slice_blake3() || entry.size_bytes() != req.artifact_len || usize::try_from(symbol.size()).ok() != Some(req.artifact_len) { return Err(mismatch()); }
        let (receipt, profile) = certify_with_profile(req, input.nonvacuous_theorem)?;
        if req.require_spec_verified {
            match receipt.verification_depth() {
                VerificationDepth::SpecVerified => {}
                VerificationDepth::CompilationVerified | VerificationDepth::StatementChecked => {
                    return Err(werr(
                        E_RELEASE_MISSING_SPEC_VERIFIED,
                        format!(
                            "symbol `{name}` achieved `{}` instead of required `spec_verified`",
                            receipt.verification_depth().as_str()
                        ),
                    ));
                }
            }
        }
        if entry.receipt_blake3() != receipt.receipt_blake3() || entry.claim_id() != receipt.claim_id() || entry.spec_id() != encode_hex(profile.spec_id()) || entry.abi_id() != encode_hex(profile.abi_id()) || entry.abi_id() != pkg.abi_id() || pkg.contract_id() != encode_hex(profile.contract_id()) || entry.stmt_blake3() != encode_hex(profile.target_theorem_ast_blake3()) || u64::from(symbol.stack_bound()) != profile.max_stack_bytes() { return Err(mismatch()); }
        let bound = crate::CertifiedExecutionBound::from_store_world_stack_receipt(&receipt, profile.max_stack_bytes(), req.target_theorem)?;
        receipts.insert(name, receipt);
        proven_execution_bounds.insert(name, bound);
    }
    if receipts.len() != count { return Err(coverage()); }
    Ok(CertifiedStoreWorldSymbols { npkg_blake3: pkg.npkg_blake3(), receipts, proven_execution_bounds })
}

/// Consumer-supplied per-symbol, per-ISA-slice request for strict release bundle admission.
pub struct ReleaseBundleSymbolRequest<'a> {
    pub symbol_request: StoreWorldSymbolRequest<'a>,
    pub target_isa: &'a str,
    pub evidence_tier: ClaimEvidenceTier,
}

/// Strict per-symbol, per-ISA-slice `spec_verified` release bundle certification over a verified
/// `.npkg` witness.
///
/// Rejects:
/// - Any symbol lacking consumer-derived `VerificationDepth::SpecVerified`
///   (`E_RELEASE_MISSING_SPEC_VERIFIED`),
/// - Any attempt to credit proof evidence across ISA slices or mismatched symbol/ABI/artifact
///   bindings (`E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN`),
/// - Any evidence tier weaker than `ClaimEvidenceTier::RelocatableUniversalNative`
///   (`E_RELEASE_NON_UNIVERSAL_EVIDENCE`).
pub fn certify_npkg_store_world_release_bundle(
    pkg: &crate::VerifiedNpkgWitness,
    consumers: &BTreeMap<SymbolSliceKey, ReleaseBundleSymbolRequest<'_>>,
) -> Result<CertifiedReleaseBundle, WitnessCheckError> {
    let bundle = pkg.symbol_receipts().ok_or_else(|| {
        werr(
            E_RELEASE_MISSING_SPEC_VERIFIED,
            "release bundle requires signed per-symbol receipts for every exported symbol",
        )
    })?;
    let count = pkg.exported_symbol_count();
    if count == 0
        || count != bundle.symbols().len()
        || !bundle.all_exported_symbols_bound()
        || count != pkg.authenticated_symbol_count()
    {
        return Err(werr(
            E_RELEASE_MISSING_SPEC_VERIFIED,
            "release bundle symbol receipt coverage is incomplete",
        ));
    }

    let entries: BTreeMap<_, _> = bundle
        .symbols()
        .iter()
        .map(|s| (s.symbol_name(), s))
        .collect();
    let mut required_slices = Vec::with_capacity(count);
    let mut provided_evidence = Vec::with_capacity(count);

    for symbol in pkg.symbols() {
        let sym_name = symbol.name();
        let sym_isa = symbol.isa();
        if let Some(pkg_isa) = pkg.target_isa() {
            if sym_isa != pkg_isa {
                return Err(werr(
                    E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                    format!(
                        "symbol `{sym_name}` ISA `{sym_isa}` disagrees with verified package target_isa `{pkg_isa}`"
                    ),
                ));
            }
        }
        let entry = entries.get(sym_name).ok_or_else(|| {
            werr(
                E_RELEASE_MISSING_SPEC_VERIFIED,
                format!("missing packaged receipt entry for `{sym_name}` on ISA `{sym_isa}`"),
            )
        })?;
        let key = SymbolSliceKey::new(sym_isa, sym_name);
        let Some(input) = consumers.get(&key) else {
            if let Some(other_key) = consumers
                .keys()
                .find(|k| k.symbol_name() == sym_name && k.isa() != sym_isa)
            {
                return Err(werr(
                    E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                    format!(
                        "symbol `{sym_name}` requires ISA `{sym_isa}`, cannot credit consumer input for ISA `{}`",
                        other_key.isa()
                    ),
                ));
            }
            return Err(werr(
                E_RELEASE_MISSING_SPEC_VERIFIED,
                format!("missing consumer certification input for ({sym_isa}, `{sym_name}`)"),
            ));
        };

        let ReleaseBundleSymbolRequest {
            ref symbol_request,
            target_isa,
            evidence_tier,
        } = *input;
        if target_isa != sym_isa {
            return Err(werr(
                E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                format!(
                    "consumer target_isa `{target_isa}` disagrees with packaged symbol `{sym_name}` ISA `{sym_isa}`"
                ),
            ));
        }
        if !evidence_tier.is_universal_relocatable_native() {
            return Err(werr(
                E_RELEASE_NON_UNIVERSAL_EVIDENCE,
                format!(
                    "slice ({sym_isa}, `{sym_name}`) claims `{}`; release admission requires `relocatable_universal_native`",
                    evidence_tier.as_str()
                ),
            ));
        }

        let req = &symbol_request.request;
        if !req.require_spec_verified || req.spec_ast_blake3.is_none() {
            return Err(werr(
                E_RELEASE_MISSING_SPEC_VERIFIED,
                format!(
                    "slice ({sym_isa}, `{sym_name}`) must set require_spec_verified=true with a pinned behavioral spec digest"
                ),
            ));
        }
        if symbol.slice_blake3() != req.expected_artifact_blake3
            || entry.artifact_blake3() != symbol.slice_blake3()
            || entry.size_bytes() != req.artifact_len
            || usize::try_from(symbol.size()).ok() != Some(req.artifact_len)
        {
            return Err(werr(
                E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                format!("slice ({sym_isa}, `{sym_name}`) artifact bytes disagree with consumer request"),
            ));
        }

        let (receipt, profile) = certify_with_profile(req, symbol_request.nonvacuous_theorem)?;
        if entry.receipt_blake3() != receipt.receipt_blake3()
            || entry.claim_id() != receipt.claim_id()
            || entry.spec_id() != encode_hex(profile.spec_id())
            || entry.abi_id() != encode_hex(profile.abi_id())
            || entry.abi_id() != pkg.abi_id()
            || pkg.contract_id() != encode_hex(profile.contract_id())
            || entry.stmt_blake3() != encode_hex(profile.target_theorem_ast_blake3())
            || u64::from(symbol.stack_bound()) != profile.max_stack_bytes()
        {
            return Err(werr(
                E_RELEASE_MISSING_SPEC_VERIFIED,
                format!("slice ({sym_isa}, `{sym_name}`) receipt/profile binding disagrees with packaged symbol"),
            ));
        }

        required_slices.push(ReleaseSymbolSliceSpec {
            symbol_name: sym_name.to_string(),
            isa: sym_isa.to_string(),
            abi_id: entry.abi_id().to_string(),
            spec_id: entry.spec_id().to_string(),
            artifact_blake3: symbol.slice_blake3().to_string(),
            stmt_blake3: entry.stmt_blake3().to_string(),
            stack_bound: u64::from(symbol.stack_bound()),
        });
        provided_evidence.push(SymbolSliceEvidence::from_certified_receipt(
            sym_name,
            sym_isa,
            &receipt,
            &profile,
            evidence_tier,
            true,
        ));
    }

    if consumers.len() != count {
        for key in consumers.keys() {
            let matched = pkg
                .symbols()
                .iter()
                .any(|s| s.name() == key.symbol_name() && s.isa() == key.isa());
            if !matched {
                let same_sym_other_isa = pkg
                    .symbols()
                    .iter()
                    .any(|s| s.name() == key.symbol_name() && s.isa() != key.isa());
                if same_sym_other_isa {
                    return Err(werr(
                        E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN,
                        format!(
                            "unexpected consumer input for `{}` targeting non-matching ISA `{}`",
                            key.symbol_name(),
                            key.isa()
                        ),
                    ));
                }
                return Err(werr(
                    E_RELEASE_MISSING_SPEC_VERIFIED,
                    format!(
                        "unexpected extra consumer input for unexported slice ({}, `{}`)",
                        key.isa(),
                        key.symbol_name()
                    ),
                ));
            }
        }
    }

    certify_release_bundle_slices(pkg.npkg_blake3(), &required_slices, &provided_evidence)
}
