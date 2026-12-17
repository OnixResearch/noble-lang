#![forbid(unsafe_code)]
//! `#![no_std]` + `alloc` `.npkg` v3 Unconditional Embedded `NLD1` Replay & Default
//! `spec_verified` Admission for `noble-embed` (`r[NPKGV3-LOADER-01]`, `r[RELDEF-DEFAULT-01]`,
//! `r[RELDEF-KEYS-01]`).
//!
//! Enforces:
//! 1. Default admission requires live `#![no_std]` `NoStdLeanKernel` CIC replay of every
//!    embedded `NLD1` delta before any executable RX mapping (`mprotect(PROT_READ | PROT_EXEC)`).
//! 2. Attempting unreplayed auth without explicit opt-in fails closed with
//!    `E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`.
//! 3. Production release custody rejects `DEV_CI_LMS_PUBKEY_BLAKE3` fail-closed with
//!    `E_RELEASE_DEV_KEY_FORBIDDEN`.
//! 4. Legacy v1/v2 unreplayed containers fail closed with `E_NPKG_LEGACY_UNREPLAYED_RETIRED`.

use alloc::vec::Vec;

use noble_verify_core::npkg_v3_core::{
    enforce_default_spec_verified_mode, verify_npkg_v3_and_replay_nld1, NpkgV3Auth, NpkgV3Error,
    NpkgV3ReplayPolicy, NpkgV3SpecVerifiedView, ReleaseAdmissionMode, ReleaseKeyCustodyProfile,
    DEV_CI_LMS_PUBKEY_BLAKE3, E_NPKG_LEGACY_UNREPLAYED_RETIRED, E_NPKG_V3_MISSING_EMBEDDED_NLD1,
    E_NPKG_V3_UNBOUND_STATEMENT, E_RELEASE_DEV_KEY_FORBIDDEN,
    E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT,
};
use noble_verify_core::ports::{ExecMemoryPort, SealedExecRegion};
use noble_verify_core::pqc_lms::encode_hex;

use crate::EmbedError;

pub const EMBED_DEV_CI_LMS_PUBKEY_BLAKE3: [u8; 32] = DEV_CI_LMS_PUBKEY_BLAKE3;
pub const EMBED_E_NPKG_LEGACY_UNREPLAYED_RETIRED: &str = E_NPKG_LEGACY_UNREPLAYED_RETIRED;
pub const EMBED_E_NPKG_V3_MISSING_EMBEDDED_NLD1: &str = E_NPKG_V3_MISSING_EMBEDDED_NLD1;
pub const EMBED_E_NPKG_V3_UNBOUND_STATEMENT: &str = E_NPKG_V3_UNBOUND_STATEMENT;
pub const EMBED_E_RELEASE_DEV_KEY_FORBIDDEN: &str = E_RELEASE_DEV_KEY_FORBIDDEN;
pub const EMBED_E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT: &str =
    E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT;

/// Closed release admission policy for `noble-embed`.
///
/// Default (`RequireSpecVerified`) refuses unreplayed authentication with
/// `E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EmbedReleaseAdmissionPolicy {
    /// Default production policy: requires live `#![no_std]` `NoStdLeanKernel` `NLD1` replay.
    RequireSpecVerified,
    /// Explicit non-default opt-in (`--allow-unreplayed-auth-only`); callers MUST treat `admitted == false`.
    AllowUnreplayedAuthOnly,
}

impl EmbedReleaseAdmissionPolicy {
    pub const fn to_core_mode(self) -> ReleaseAdmissionMode {
        match self {
            Self::RequireSpecVerified => ReleaseAdmissionMode::RequireSpecVerifiedReplay,
            Self::AllowUnreplayedAuthOnly => ReleaseAdmissionMode::AllowUnreplayedAuthOnly,
        }
    }
}

/// Sealed, private-constructor `noble-embed` `.npkg` v3 replay binding.
///
/// Minted SOLELY by [`verify_npkg_v3_embed_nostd`] after 100% of embedded `NLD1` proofs
/// have been replayed by `#![no_std]` `NoStdLeanKernel`. `admitted()` and `spec_verified()`
/// are `true` ONLY when consumer-owned `expected_statements` bound 100% of exported symbols.
/// Intentionally implements ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedNpkgV3EmbedBinding {
    statement_bound: bool,
    npkg_blake3: [u8; 32],
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    proof_table_blake3: [u8; 32],
    exec_text_off: u64,
    exec_text_len: u64,
    replayed_symbol_count: usize,
    symbol_names: Vec<alloc::string::String>,
}

impl VerifiedNpkgV3EmbedBinding {
    pub const fn statement_bound(&self) -> bool { self.statement_bound }
    pub const fn admitted(&self) -> bool { self.statement_bound }
    pub const fn spec_verified(&self) -> bool { self.statement_bound }
    pub const fn independent_kernel_verified(&self) -> bool { false }
    pub const fn npkg_blake3(&self) -> &[u8; 32] { &self.npkg_blake3 }
    pub const fn spec_id(&self) -> &[u8; 32] { &self.spec_id }
    pub const fn contract_id(&self) -> &[u8; 32] { &self.contract_id }
    pub const fn abi_id(&self) -> &[u8; 32] { &self.abi_id }
    pub const fn artifact_blake3(&self) -> &[u8; 32] { &self.artifact_blake3 }
    pub const fn exec_text_blake3(&self) -> &[u8; 32] { &self.exec_text_blake3 }
    pub const fn proof_table_blake3(&self) -> &[u8; 32] { &self.proof_table_blake3 }
    pub const fn exec_text_off(&self) -> u64 { self.exec_text_off }
    pub const fn exec_text_len(&self) -> u64 { self.exec_text_len }
    pub const fn replayed_symbol_count(&self) -> usize { self.replayed_symbol_count }
    pub fn symbol_names(&self) -> &[alloc::string::String] { &self.symbol_names }
    pub fn npkg_blake3_hex(&self) -> alloc::string::String { encode_hex(&self.npkg_blake3) }
}

fn map_v3_embed_err(err: NpkgV3Error) -> EmbedError {
    EmbedError::new(err.code, err.message)
}

/// Enforces `noble-embed`'s default `spec_verified` admission policy when a caller tries to
/// use unreplayed authentication (`E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT`).
pub fn enforce_embed_default_spec_verified_policy(
    policy: EmbedReleaseAdmissionPolicy,
) -> Result<(), EmbedError> {
    enforce_default_spec_verified_mode(policy.to_core_mode()).map_err(map_v3_embed_err)
}

/// Pure `#![no_std]` `.npkg` v3 verification & UNCONDITIONAL embedded `NLD1` replay for
/// `noble-embed` (`r[NPKGV3-LOADER-01]`, `r[RELDEF-DEFAULT-01]`, `r[RELDEF-KEYS-01]`).
pub fn verify_npkg_v3_embed_nostd<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    replay_policy: &NpkgV3ReplayPolicy<'_>,
) -> Result<(VerifiedNpkgV3EmbedBinding, NpkgV3SpecVerifiedView<'a>), EmbedError> {
    let view = verify_npkg_v3_and_replay_nld1(npkg_bytes, auth, replay_policy)
        .map_err(map_v3_embed_err)?;
    let s = view.structure();
    let binding = VerifiedNpkgV3EmbedBinding {
        statement_bound: view.statement_bound(),
        npkg_blake3: *blake3::hash(npkg_bytes).as_bytes(),
        spec_id: *s.spec_id(),
        contract_id: *s.contract_id(),
        abi_id: *s.abi_id(),
        artifact_blake3: *s.artifact_blake3(),
        exec_text_blake3: *s.exec_text_blake3(),
        proof_table_blake3: *s.proof_table_blake3(),
        exec_text_off: s.exec_text_off(),
        exec_text_len: s.exec_text_len(),
        replayed_symbol_count: view.replayed_symbol_count(),
        symbol_names: s
            .symbols()
            .iter()
            .map(|sym| alloc::string::String::from(sym.name()))
            .collect(),
    };
    Ok((binding, view))
}

/// Verifies `.npkg` v3 via UNCONDITIONAL embedded `NLD1` `NoStdLeanKernel` CIC replay AND
/// consumer-owned statement binding (`expected_statements: Some(...)` covering 100% of symbols)
/// FIRST, and ONLY THEN stages and seals `exec_text` RX (`mprotect(PROT_READ | PROT_EXEC)`) via
/// `ExecMemoryPort` — guaranteeing `mprotect(RX)` is NEVER invoked on unbound, forged, tampered,
/// compromised-key, dev-key, or legacy unreplayed inputs!
pub fn verify_npkg_v3_and_seal_rx<M: ExecMemoryPort>(
    mem: &mut M,
    npkg_bytes: &[u8],
    auth: &NpkgV3Auth<'_>,
    replay_policy: &NpkgV3ReplayPolicy<'_>,
) -> Result<(VerifiedNpkgV3EmbedBinding, SealedExecRegion), EmbedError> {
    if replay_policy.expected_statements.is_none() {
        return Err(EmbedError::new(
            E_NPKG_V3_UNBOUND_STATEMENT,
            "refusing to seal .npkg v3 RX pages without consumer-owned expected_statements binding 100% of symbols",
        ));
    }
    let (binding, view) = verify_npkg_v3_embed_nostd(npkg_bytes, auth, replay_policy)?;
    if !binding.admitted() || !view.statement_bound() {
        return Err(EmbedError::new(
            E_NPKG_V3_UNBOUND_STATEMENT,
            "refusing to seal .npkg v3 RX pages: statement binding not established",
        ));
    }
    let exec_bytes = view.structure().exec_text_slice();
    let region = mem
        .alloc_rw_pages(exec_bytes.len())
        .map_err(|e| EmbedError::new(e.code, e.message))?;
    mem.write_code(region, 0, exec_bytes)
        .map_err(|e| EmbedError::new(e.code, e.message))?;
    let sealed = mem
        .seal_rx_and_flush(region)
        .map_err(|e| EmbedError::new(e.code, e.message))?;
    Ok((binding, sealed))
}

pub type EmbedReleaseKeyCustody = ReleaseKeyCustodyProfile;

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::collections::BTreeSet;
    use alloc::string::ToString;
    use noble_verify_core::npkg_v3_core::{
        build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol, E_NPKG_V3_REPLAY_FAILED,
    };
    use noble_verify_core::ports::{SimulatedWxMemoryPort, WxPageState};
    use noble_verify_core::{
        checkpoint_base_env, encode_delta_from_text_export, BaseCheckpointRoots, KernelCheckLimits,
        NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode,
    };

    #[test]
    fn embed_v3_enforces_default_spec_verified_and_blocks_rx_before_replay() {
        // Default policy refuses unreplayed auth fail-closed
        let def_err =
            enforce_embed_default_spec_verified_policy(EmbedReleaseAdmissionPolicy::RequireSpecVerified)
                .expect_err("default embed policy must reject unreplayed auth");
        assert_eq!(def_err.code, EMBED_E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT);
        enforce_embed_default_spec_verified_policy(
            EmbedReleaseAdmissionPolicy::AllowUnreplayedAuthOnly,
        )
        .expect("explicit opt-in allowed");

        let base_ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleBaseId\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"bvar\":0}\n",
            "{\"ie\":2,\"bvar\":1}\n",
            "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
            "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
            "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}\n",
            "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":2,\"type\":0}}\n",
            "{\"thm\":{\"levelParams\":[],\"name\":1,\"type\":4,\"value\":6}}\n"
        );
        let checkpoint = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            1024 * 1024,
            &KernelCheckLimits::default_nostd(),
        )
        .expect("checkpoint");
        let base_decls: BTreeSet<alloc::string::String> =
            ["NobleBaseId".to_string()].into_iter().collect();
        let full = alloc::format!(
            "{base_ndjson}{{\"in\":10,\"str\":{{\"pre\":0,\"str\":\"EmbedV3Thm\"}}}}\n\
             {{\"ie\":7,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
             {{\"thm\":{{\"levelParams\":[],\"name\":10,\"type\":4,\"value\":7}}}}\n"
        );
        let nld1 = encode_delta_from_text_export(&full, &base_decls, checkpoint.closure_blake3())
            .expect("nld1");

        let exec_text = [0xc3u8; 16];
        let payload = [0u8; 64];
        let syms = [NpkgV3BuildSymbol {
            name: "noble_embed_v3_fn",
            exec_offset: 0,
            size_bytes: 16,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: [0x11; 32],
            target_root: "EmbedV3Thm",
            nld1_bytes: &nld1,
        }];
        let valid_v3 = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &exec_text,
            payload_bytes: &payload,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &syms,
        })
        .expect("valid v3");

        let expected_stmt_ast = noble_verify_core::option_b_dag::OptionBNoStdExprAst::ForallE {
            ty: alloc::boxed::Box::new(noble_verify_core::option_b_dag::OptionBNoStdExprAst::Sort(0)),
            body: alloc::boxed::Box::new(
                noble_verify_core::option_b_dag::OptionBNoStdExprAst::ForallE {
                    ty: alloc::boxed::Box::new(
                        noble_verify_core::option_b_dag::OptionBNoStdExprAst::BVar(0),
                    ),
                    body: alloc::boxed::Box::new(
                        noble_verify_core::option_b_dag::OptionBNoStdExprAst::BVar(1),
                    ),
                },
            ),
        };
        let mut expected_stmts = alloc::collections::BTreeMap::new();
        expected_stmts.insert(
            (
                NpkgCoreIsaProfile::X86_64Avx2.as_str().to_string(),
                "noble_embed_v3_fn".to_string(),
            ),
            expected_stmt_ast,
        );

        let unbound_policy = NpkgV3ReplayPolicy {
            base_checkpoint: &checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: None,
            limits: KernelCheckLimits::default_nostd(),
        };
        let policy = NpkgV3ReplayPolicy {
            base_checkpoint: &checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: Some(&expected_stmts),
            limits: KernelCheckLimits::default_nostd(),
        };
        let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: None,
            expected_artifact_blake3: None,
        };

        // Negative (P0-1): unbound replay (`expected_statements: None`) MUST NEVER seal RX or mark admitted!
        let (unbound_binding, unbound_view) =
            verify_npkg_v3_embed_nostd(&valid_v3, &auth, &unbound_policy)
                .expect("unbound inspection returns unadmitted binding");
        assert!(!unbound_binding.statement_bound());
        assert!(!unbound_binding.admitted());
        assert!(!unbound_binding.spec_verified());
        assert!(!unbound_view.admitted());
        let mut unbound_port = SimulatedWxMemoryPort::new(64 * 1024);
        let unbound_err =
            verify_npkg_v3_and_seal_rx(&mut unbound_port, &valid_v3, &auth, &unbound_policy)
                .expect_err("unbound replay must NEVER seal RX pages");
        assert_eq!(unbound_err.code, EMBED_E_NPKG_V3_UNBOUND_STATEMENT);
        assert_eq!(unbound_port.allocated_bytes(), 0);

        // Positive: seals RX cleanly AFTER statement-bound replay passes.
        let mut port = SimulatedWxMemoryPort::new(64 * 1024);
        let (binding, sealed) =
            verify_npkg_v3_and_seal_rx(&mut port, &valid_v3, &auth, &policy).expect("seal RX");
        assert!(binding.statement_bound());
        assert!(binding.admitted());
        assert!(binding.spec_verified());
        assert!(!binding.independent_kernel_verified());
        assert_eq!(binding.replayed_symbol_count(), 1);
        assert!(port.allocated_bytes() > 0);
        assert_eq!(port.region_state(sealed.region_id()).unwrap(), WxPageState::RxClean);

        // Negative: forged theorem root MUST fail BEFORE any RW alloc or RX seal!
        let bad_syms = [NpkgV3BuildSymbol {
            target_root: "EmbedV3Forged",
            ..syms[0]
        }];
        let forged_v3 = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &exec_text,
            payload_bytes: &payload,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &bad_syms,
        })
        .expect("forged v3");
        let mut bad_port = SimulatedWxMemoryPort::new(64 * 1024);
        let forged_err = verify_npkg_v3_and_seal_rx(&mut bad_port, &forged_v3, &auth, &policy)
            .expect_err("forged v3 must never seal RX");
        assert_eq!(forged_err.code, E_NPKG_V3_REPLAY_FAILED);
        assert_eq!(bad_port.allocated_bytes(), 0);
    }
}
