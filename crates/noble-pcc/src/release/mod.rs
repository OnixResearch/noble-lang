pub mod base_olean_stage;
pub mod boundary_ledger;
pub mod check;
pub mod custody;
pub mod option_b_sandbox;
pub mod option_b_stmt_builder;
pub mod receipt;
mod runner;
pub mod spec_manifest;
pub use base_olean_stage::{
    compute_base_olean_stage_cache_key, BaseOleanCachePolicy, BaseOleanClosure, BaseOleanStageMode,
    BaseOleanStageSource, VerifiedBaseOleanStage, BASE_OLEAN_MANIFEST_DIGEST_DOMAIN,
    BASE_OLEAN_MANIFEST_FILE, BASE_OLEAN_MANIFEST_SCHEMA, BASE_OLEAN_MANIFEST_SCHEMA_V2,
    BASE_OLEAN_STAGE_KEY_DOMAIN, ENV_NOBLE_PCC_BASE_OLEANS_DIR,
    PINNED_RELEASE_SOURCE_CLOSURE_NOBLE_BASE_DEFS,
    PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439,
};
pub use boundary_ledger::{
    audit_untrusted_receipt_offline, compiled_in_permitted_axiom_entries,
    compute_boundary_ledger_blake3, verify_boundary_ledger_json, BoundaryAuditLedger,
    BoundaryLedgerDigestInput, BoundaryObligationContext, ClaimBoundLedgerContext,
    FourLayerIdentity, LegacyStatementToken, OfflineBoundaryAuditReport, PinnedAxiomEntry,
    PreflightEvidence, ProvenObligation, ResidualTcbDisclosure, VerificationTier,
    VerifiedBoundaryLedger, VerifiedPreflightToken, VermilionCoreBoundarySummary,
    BOUNDARY_LEDGER_DIGEST_DOMAIN, BOUNDARY_LEDGER_SCHEMA, OFFLINE_BOUNDARY_AUDIT_SCHEMA,
};
pub use check::{
    certify_linked_option_b_export_from_ssa, certify_linked_option_b_from_ssa, certify_option_b,
    certify_option_b_export, certify_option_b_export_from_ssa, certify_option_b_from_ssa,
    BoundObligation, OptionBCertifyRequest, OptionBConsumerSsaCertifyRequest,
    OptionBExportCertifyRequest, OptionBExportConsumerSsaCertifyRequest, ReleaseChecker,
    ReleaseEvidence, Subject,
};
pub use custody::{
    CustodyMode, PinnedToolchain, ReleaseDenial, LEGACY_DUAL_KERNEL_TRUST_MODEL,
    RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL,
};
pub use noble_verify_core::{
    evidence, linked_admission, pilot_binding, resource_bound, witness_envelope,
};
pub use option_b_sandbox::{
    preflight_check_option_b_lean_source, replay_option_b_export_triple_kernel_with_jobs,
    ConRonJobs, OptionBSandboxError, OptionBStatementAuthority, PreflightReport,
    E_OPTB_EXPECTED_DEF_VALUE_MISMATCH, E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX,
    E_OPTB_SPEC_BINDING_DISCONNECTED, E_OPTB_SPEC_VERIFICATION_REQUIRED,
    E_OPTB_TARGET_THEOREM_AST_MISMATCH, E_OPTB_UNBOUND_NONBASE_CONST, OPTB_PREFLIGHT_DIGEST_DOMAIN,
};
pub use option_b_stmt_builder::{
    build_consumer_linked_store_world_obligation, build_consumer_store_world_obligation,
    build_regalloc_linked_stmt_ast, build_store_world_linked_pcc_sound_stmt_ast,
    build_store_world_nonvacuous_companion_ast, build_store_world_pcc_sound_stmt_ast,
    build_store_world_prog_eq_companion_ast, store_world_entry_pre_to_optb_ast,
    store_world_prog_to_optb_ast, store_world_stmt_to_optb_ast, ArtifactByteListLayout,
    BehavioralSpecPin, ConsumerBuiltObligation, ConsumerStoreWorldSpec, OptionBProgBindingMode,
    E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED,
};
pub use receipt::{
    compute_certified_bound_blake3, compute_proven_bound_commitment,
    compute_receipt_blake3_with_metadata, FormatValidatedUnreplayed, ReleasePolicy, ReleaseReceipt,
    StatementAuthorityPolicy, UntrustedReceipt, VerificationDepth,
    CERTIFIED_BOUND_COMMITMENT_DOMAIN, RELEASE_RECEIPT_SCHEMA,
};
pub(crate) type RRes<T> = Result<T, ReleaseDenial>;
pub(crate) fn dn(code: &'static str, msg: impl Into<String>) -> ReleaseDenial {
    ReleaseDenial::new(code, msg)
}
pub(crate) fn hex32(bytes: &[u8; 32]) -> String {
    crate::pqc_lms::encode_hex(bytes)
}
#[derive(Clone, Copy, Debug, Default)]
pub struct NobleSsaAstParser;
impl pilot_binding::NssaSourceParserPort for NobleSsaAstParser {
    fn parse_and_hash_nssa(
        &self,
        src: &str,
    ) -> Result<pilot_binding::ConsumerParsedNssa, pilot_binding::PilotBindingError> {
        let e = |m: String| {
            pilot_binding::PilotBindingError::new(pilot_binding::E_PILOT_SOURCE_PARSE_FAILED, m)
        };
        let p = noble_ssa_ast::parse_store_world_ssa(src)
            .map_err(|x| e(format!("noble-ssa-ast parse failed: {x}")))?;
        let h: [u8; 32] = noble_verify_core::decode_hex(p.ssa_blake3())
            .map_err(|x| e(format!("invalid ssa_blake3 hex: {x}")))?
            .try_into()
            .map_err(|_| e("ssa_blake3 must be 32 bytes".into()))?;
        pilot_binding::ConsumerParsedNssa::new(p.fn_name(), h, p.arity(), p.num_slots())
    }
}
pub fn build_consumer_pilot_statement(
    nssa_source: &str,
    hints: &pilot_binding::LocationHints,
    loader_rx_bytes: &[u8],
    claimed_extent_len: u64,
    spec_id: Option<[u8; 32]>,
) -> Result<pilot_binding::ConsumerPilotStatement, pilot_binding::PilotBindingError> {
    pilot_binding::ConsumerPilotStatement::build(
        &NobleSsaAstParser,
        nssa_source,
        hints,
        loader_rx_bytes,
        claimed_extent_len,
        spec_id,
    )
}
