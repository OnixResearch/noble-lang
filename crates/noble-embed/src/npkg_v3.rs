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
    enforce_default_spec_verified_mode, verify_npkg_v3_and_admit, verify_npkg_v3_and_replay_nld1,
    NpkgV3AdmissionPolicy, NpkgV3Admitted, NpkgV3Auth, NpkgV3Error, NpkgV3ReplayPolicy,
    NpkgV3SpecVerifiedView, ReleaseAdmissionMode, ReleaseKeyCustodyProfile,
    DEV_CI_LMS_PUBKEY_BLAKE3, E_NPKG_LEGACY_UNREPLAYED_RETIRED, E_NPKG_V3_BINDING_REQUIRED,
    E_NPKG_V3_MISSING_EMBEDDED_NLD1, E_NPKG_V3_UNAUTHENTICATED, E_NPKG_V3_UNBOUND_STATEMENT,
    E_RELEASE_DEV_KEY_FORBIDDEN, E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT,
};
use noble_verify_core::ports::{ExecMemoryPort, SealedExecRegion};
use noble_verify_core::pqc_lms::{ct_root_eq, encode_hex};

use crate::EmbedError;

pub const EMBED_DEV_CI_LMS_PUBKEY_BLAKE3: [u8; 32] = DEV_CI_LMS_PUBKEY_BLAKE3;
pub const EMBED_E_NPKG_LEGACY_UNREPLAYED_RETIRED: &str = E_NPKG_LEGACY_UNREPLAYED_RETIRED;
pub const EMBED_E_NPKG_V3_MISSING_EMBEDDED_NLD1: &str = E_NPKG_V3_MISSING_EMBEDDED_NLD1;
pub const EMBED_E_NPKG_V3_UNBOUND_STATEMENT: &str = E_NPKG_V3_UNBOUND_STATEMENT;
pub const EMBED_E_NPKG_V3_BINDING_REQUIRED: &str = E_NPKG_V3_BINDING_REQUIRED;
pub const EMBED_E_NPKG_V3_UNAUTHENTICATED: &str = E_NPKG_V3_UNAUTHENTICATED;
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
/// Minted SOLELY by [`verify_npkg_v3_embed_nostd`] (report) and [`verify_npkg_v3_embed_admitted`]
/// (admission) after 100% of embedded `NLD1` proofs have been replayed by `#![no_std]`
/// `NoStdLeanKernel`. Mirrors the core view:
/// `spec_verified()` needs consumer statements AND consumer code bindings for 100% of exported
/// symbols; `admitted()` additionally needs an authenticated publisher or byte pin.
/// Intentionally implements ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedNpkgV3EmbedBinding {
    statement_bound: bool,
    code_bound: bool,
    authenticated: bool,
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
    pub const fn code_bound(&self) -> bool { self.code_bound }
    pub const fn authenticated(&self) -> bool { self.authenticated }
    pub const fn spec_verified(&self) -> bool { self.statement_bound && self.code_bound }
    pub const fn admitted(&self) -> bool { self.spec_verified() && self.authenticated }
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

/// The embed binding for a replay `view` of `npkg_bytes` (flags copied from the view).
fn embed_binding(npkg_bytes: &[u8], view: &NpkgV3SpecVerifiedView<'_>) -> VerifiedNpkgV3EmbedBinding {
    let s = view.structure();
    VerifiedNpkgV3EmbedBinding {
        statement_bound: view.statement_bound(),
        code_bound: view.code_bound(),
        authenticated: view.authenticated(),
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
    }
}

/// Pure `#![no_std]` `.npkg` v3 verification & UNCONDITIONAL embedded `NLD1` replay for
/// `noble-embed` (`r[NPKGV3-LOADER-01]`, `r[RELDEF-DEFAULT-01]`, `r[RELDEF-KEYS-01]`).
///
/// Reports only: the result cannot be sealed RX. Use [`verify_npkg_v3_embed_admitted`] to admit.
pub fn verify_npkg_v3_embed_nostd<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    replay_policy: &NpkgV3ReplayPolicy<'_>,
) -> Result<(VerifiedNpkgV3EmbedBinding, NpkgV3SpecVerifiedView<'a>), EmbedError> {
    let view = verify_npkg_v3_and_replay_nld1(npkg_bytes, auth, replay_policy)
        .map_err(map_v3_embed_err)?;
    Ok((embed_binding(npkg_bytes, &view), view))
}

/// `noble-embed` admission: [`verify_npkg_v3_and_admit`] (consumer statements AND code bindings
/// for 100% of symbols, plus an authenticated publisher or byte pin) and the matching binding.
/// The returned [`NpkgV3Admitted`] is what [`seal_admitted_npkg_v3_rx`] requires.
pub fn verify_npkg_v3_embed_admitted<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<(VerifiedNpkgV3EmbedBinding, NpkgV3Admitted<'a>), EmbedError> {
    let admitted = verify_npkg_v3_and_admit(npkg_bytes, auth, policy).map_err(map_v3_embed_err)?;
    let binding = embed_binding(npkg_bytes, admitted.view());
    Ok((binding, admitted))
}

/// Stages an ADMITTED package's native-architecture exec image RW, then seals it RX
/// (`mprotect(PROT_READ | PROT_EXEC)`) via `ExecMemoryPort`. Only the symbols compiled for the
/// host architecture are copied; every other byte of a fat multi-ISA `exec_text` becomes a trap
/// filler, so another ISA's code is never executable here (audit F5). A package with no symbol
/// for the host architecture is refused (`E_NPKG_V3_EXEC_ARCH_ABSENT`). It takes
/// [`NpkgV3Admitted`], which only [`verify_npkg_v3_and_admit`] mints, so a statement-only,
/// code-unbound or unauthenticated replay cannot reach this call:
///
/// ```compile_fail,E0308
/// # use noble_embed::npkg_v3::seal_admitted_npkg_v3_rx;
/// # use noble_verify_core::npkg_v3_core::NpkgV3SpecVerifiedView;
/// # use noble_verify_core::ports::ExecMemoryPort;
/// # fn f<M: ExecMemoryPort>(mem: &mut M, view: &NpkgV3SpecVerifiedView<'_>) {
/// // A replay view is not an admission: E0308 (mismatched types).
/// let _ = seal_admitted_npkg_v3_rx(mem, view);
/// # }
/// ```
pub fn seal_admitted_npkg_v3_rx<M: ExecMemoryPort>(
    mem: &mut M,
    admitted: &NpkgV3Admitted<'_>,
) -> Result<SealedExecRegion, EmbedError> {
    let permit = admitted.mint_seal_permit().map_err(map_v3_embed_err)?;
    let exec_bytes = admitted
        .view()
        .structure()
        .native_exec_image()
        .map_err(map_v3_embed_err)?;
    if !permit.is_admitted() || !permit.matches_staged_bytes(&exec_bytes) {
        return Err(EmbedError::new(
            E_NPKG_V3_UNAUTHENTICATED,
            "SealPermit digest/length or provenance mismatch before RX sealing",
        ));
    }
    let region = mem
        .alloc_rw_pages(exec_bytes.len())
        .map_err(|e| EmbedError::new(e.code, e.message))?;
    mem.write_code(region, 0, &exec_bytes)
        .map_err(|e| EmbedError::new(e.code, e.message))?;
    let sealed = mem
        .seal_rx_and_flush(region)
        .map_err(|e| EmbedError::new(e.code, e.message))?;
    if sealed.byte_len() != permit.exec_len()
        || !ct_root_eq(&sealed.code_blake3(), permit.exec_image_blake3())
    {
        return Err(EmbedError::new(
            E_NPKG_V3_UNAUTHENTICATED,
            "sealed RX region digest/length diverged from SealPermit",
        ));
    }
    Ok(sealed)
}

/// Admits `.npkg` v3 ([`verify_npkg_v3_embed_admitted`]: UNCONDITIONAL embedded `NLD1` replay,
/// consumer statement AND code binding for 100% of symbols, and an authenticated publisher or
/// byte pin) FIRST, and ONLY THEN seals the native-architecture exec image RX
/// ([`seal_admitted_npkg_v3_rx`]), so
/// `mprotect(RX)` is never invoked on unbound, code-unbound, unauthenticated, forged, tampered,
/// compromised-key, dev-key or legacy unreplayed inputs (audit C1/C2/H1).
pub fn verify_npkg_v3_and_seal_rx<M: ExecMemoryPort>(
    mem: &mut M,
    npkg_bytes: &[u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<(VerifiedNpkgV3EmbedBinding, SealedExecRegion), EmbedError> {
    let (binding, admitted) = verify_npkg_v3_embed_admitted(npkg_bytes, auth, policy)?;
    let sealed = seal_admitted_npkg_v3_rx(mem, &admitted)?;
    Ok((binding, sealed))
}

pub type EmbedReleaseKeyCustody = ReleaseKeyCustodyProfile;

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::collections::BTreeSet;
    use alloc::string::ToString;
    use noble_code_bind_fixture::{CodeBindFixture, X86_ROOT, X86_ZERO_RET_FORMS};
    use noble_verify_core::npkg_v3_core::{
        build_npkg_v3_bytes, verify_npkg_v3_structural_bytes, NpkgV3BuildInputs,
        NpkgV3BuildSymbol, E_NPKG_V3_CODE_BINDING_MISMATCH, E_NPKG_V3_REPLAY_FAILED,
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
            payload_bytes: &exec_text,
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
            symbol_bindings: None,
            base_checkpoint: &checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: None,
            limits: KernelCheckLimits::default_nostd(),
        };
        let policy = NpkgV3ReplayPolicy {
            symbol_bindings: None,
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
        // Sealing takes `NpkgV3Admitted`, so this view cannot reach RX at all (compile-time; see
        // the `seal_admitted_npkg_v3_rx` compile_fail doctest).

        // Negative (audit C2/H1): `∀ P, P → P` matches the statement but says nothing about the
        // 16 RET bytes, and the keyless auth checked no byte pin. Replay succeeds; sealing never.
        let (stmt_binding, _) = verify_npkg_v3_embed_nostd(&valid_v3, &auth, &policy)
            .expect("statement-only replay inspection");
        assert!(stmt_binding.statement_bound());
        assert!(!stmt_binding.code_bound() && !stmt_binding.authenticated());
        assert!(!stmt_binding.spec_verified() && !stmt_binding.admitted());
        // Admission needs a binding map; one that misses the symbol fails before any allocation,
        // even with the bytes pinned.
        let no_bindings = alloc::collections::BTreeMap::new();
        let missing_binding = NpkgV3AdmissionPolicy {
            base_checkpoint: &checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: &expected_stmts,
            symbol_bindings: &no_bindings,
            limits: KernelCheckLimits::default_nostd(),
        };
        let valid_st = verify_npkg_v3_structural_bytes(&valid_v3).expect("structural");
        let valid_pin = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: Some(*valid_st.exec_text_blake3()),
            expected_artifact_blake3: Some(*valid_st.artifact_blake3()),
        };
        let mut stmt_port = SimulatedWxMemoryPort::new(64 * 1024);
        let stmt_err =
            verify_npkg_v3_and_seal_rx(&mut stmt_port, &valid_v3, &valid_pin, &missing_binding)
                .expect_err("statement-only theorems must never seal RX");
        assert_eq!(stmt_err.code, EMBED_E_NPKG_V3_BINDING_REQUIRED);
        assert_eq!(stmt_port.allocated_bytes(), 0);

        // Positive: a real Lean 4.35 theorem about the exact symbol bytes, consumer-pinned
        // semantics, and a byte pin -> seals RX.
        let fx = CodeBindFixture::get();
        let code: &[u8] = X86_ZERO_RET_FORMS[0];
        let build_bound = |exec: &[u8], proof_code: &[u8], root: &'static str| {
            build_npkg_v3_bytes(&NpkgV3BuildInputs {
                layout: NpkgFatLayoutMode::SingleIsa,
                elf_kind: NpkgElfKind::Dyn,
                spec_id: [0x11; 32],
                contract_id: [0x22; 32],
                abi_id: [0x33; 32],
                metadata_bytes: b"{}",
                exec_text_bytes: exec,
                payload_bytes: exec,
                witness_bytes: &[],
                approval_bytes: &[],
                symbols: &[NpkgV3BuildSymbol {
                    name: "noble_embed_v3_fn",
                    exec_offset: 0,
                    size_bytes: exec.len() as u32,
                    stack_bound_bytes: 0,
                    isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
                    spec_id: [0x11; 32],
                    target_root: root,
                    nld1_bytes: &fx.proof_for(proof_code).nld1,
                }],
            })
            .expect("code-bound v3")
        };
        let pinned = |npkg: &[u8]| {
            let st = verify_npkg_v3_structural_bytes(npkg).expect("structural");
            NpkgV3Auth::ProofReplayWithOptionalPins {
                expected_spec_id: None,
                expected_exec_text_blake3: Some(*st.exec_text_blake3()),
                expected_artifact_blake3: Some(*st.artifact_blake3()),
            }
        };
        let (bound_stmts, bindings) = fx.x86_policy_maps(&[(
            NpkgCoreIsaProfile::X86_64Avx2.as_str(),
            "noble_embed_v3_fn",
        )]);
        let bound_policy = NpkgV3AdmissionPolicy {
            base_checkpoint: &fx.checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: &bound_stmts,
            symbol_bindings: &bindings,
            limits: fx.limits,
        };
        let bound_v3 = build_bound(code, code, X86_ROOT);
        let mut port = SimulatedWxMemoryPort::new(64 * 1024);
        let (binding, sealed) =
            verify_npkg_v3_and_seal_rx(&mut port, &bound_v3, &pinned(&bound_v3), &bound_policy)
                .expect("seal RX");
        assert!(binding.statement_bound() && binding.code_bound() && binding.authenticated());
        assert!(binding.admitted());
        assert!(binding.spec_verified());
        assert!(!binding.independent_kernel_verified());
        assert_eq!(binding.replayed_symbol_count(), 1);
        assert!(port.allocated_bytes() > 0);
        assert_eq!(port.region_state(sealed.region_id()).unwrap(), WxPageState::RxClean);

        // Negative (H1): the same code-bound package without a byte pin is unauthenticated.
        let mut unauth_port = SimulatedWxMemoryPort::new(64 * 1024);
        let unauth_err =
            verify_npkg_v3_and_seal_rx(&mut unauth_port, &bound_v3, &auth, &bound_policy)
                .expect_err("unauthenticated keyless package must never seal RX");
        assert_eq!(unauth_err.code, EMBED_E_NPKG_V3_UNAUTHENTICATED);
        assert_eq!(unauth_port.allocated_bytes(), 0);

        // Negative (C2/M1): a valid proof about other bytes, pinned to the new bytes.
        let swapped_v3 = build_bound(X86_ZERO_RET_FORMS[1], code, X86_ROOT);
        let mut swap_port = SimulatedWxMemoryPort::new(64 * 1024);
        let swap_err = verify_npkg_v3_and_seal_rx(
            &mut swap_port,
            &swapped_v3,
            &pinned(&swapped_v3),
            &bound_policy,
        )
        .expect_err("proof about other bytes must never seal RX");
        assert_eq!(swap_err.code, E_NPKG_V3_CODE_BINDING_MISMATCH);
        assert_eq!(swap_port.allocated_bytes(), 0);

        // Negative: forged theorem root MUST fail BEFORE any RW alloc or RX seal!
        let forged_v3 = build_bound(code, code, "EmbedV3Forged");
        let mut bad_port = SimulatedWxMemoryPort::new(64 * 1024);
        let forged_err =
            verify_npkg_v3_and_seal_rx(&mut bad_port, &forged_v3, &pinned(&forged_v3), &bound_policy)
                .expect_err("forged v3 must never seal RX");
        assert_eq!(forged_err.code, E_NPKG_V3_REPLAY_FAILED);
        assert_eq!(bad_port.allocated_bytes(), 0);
    }

    #[test]
    fn f5_fat_package_seals_only_the_host_architecture_code() {
        use noble_verify_core::npkg_v3_core::{NpkgExecArch, E_NPKG_V3_EXEC_ARCH_ABSENT};

        let fx = CodeBindFixture::get();
        let x86 = X86_ZERO_RET_FORMS[0];
        let fat = fx.fat_npkg_v3(x86, "noble_embed_v3_fat");
        let structural = verify_npkg_v3_structural_bytes(&fat.bytes).expect("structural");
        let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: Some(*structural.exec_text_blake3()),
            expected_artifact_blake3: Some(*structural.artifact_blake3()),
        };
        let policy = NpkgV3AdmissionPolicy {
            base_checkpoint: &fx.checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: &fat.statements,
            symbol_bindings: &fat.bindings,
            limits: fx.limits,
        };
        let mut port = SimulatedWxMemoryPort::new(64 * 1024);
        let (binding, sealed) = verify_npkg_v3_and_seal_rx(&mut port, &fat.bytes, &auth, &policy)
            .expect("fat code-bound package seals");
        assert!(binding.admitted());
        assert_eq!(binding.replayed_symbol_count(), 2);

        let exec_text = structural.exec_text_slice();
        let mapped = port.read_sealed_bytes(sealed.region_id()).expect("sealed bytes");
        assert_eq!(mapped.len(), exec_text.len());
        assert_ne!(mapped, exec_text, "the other ISA's bytes must not be mapped");
        let native = structural.native_exec_image().expect("native image");
        assert_eq!(mapped, &native[..]);
        assert_eq!(&sealed.code_blake3(), blake3::hash(&native).as_bytes());
        match NpkgExecArch::native() {
            Some(NpkgExecArch::X86_64) => {
                assert_eq!(&mapped[..x86.len()], x86);
                assert!(mapped[x86.len()..].iter().all(|&b| b == 0xCC));
            }
            Some(NpkgExecArch::Aarch64) => {
                assert!(mapped[..fat.a64_offset].iter().all(|&b| b == 0x00));
            }
            Some(NpkgExecArch::Riscv64) | None => {}
        }

        // A package with no code for the host architecture never reaches RW allocation.
        let foreign = if NpkgExecArch::native() == Some(NpkgExecArch::Riscv64) {
            NpkgExecArch::X86_64
        } else {
            NpkgExecArch::Riscv64
        };
        let err = structural
            .exec_image_for_arch(foreign)
            .expect_err("no code for this architecture");
        assert_eq!(err.code, E_NPKG_V3_EXEC_ARCH_ABSENT);
    }
}
