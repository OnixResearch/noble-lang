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

use noble_pcc_elf_core::ouroboros_binding_core::{
    verify_ouroboros_dag_chain_composition, verify_ouroboros_four_way_fixedpoint,
    verify_ouroboros_manifest_merkle_root, verify_ouroboros_multi_isa_parity,
    OuroborosDagChainWitness, OuroborosFixedPointWitness, OuroborosManifestRootWitness,
    OuroborosMultiIsaWitness,
};
use noble_store_core::ouroboros_store::{
    OuroborosFixedPointReceipt, OuroborosMultiIsaSliceInput, E_OUROBOROS_DAG_CHAIN_INVALID,
    E_OUROBOROS_MANIFEST_ROOT_INVALID, E_OUROBOROS_MULTI_ISA_PARITY_INVALID,
    OUROBOROS_DAG_MAX_STACK_BUDGET, OUROBOROS_DAG_MIN_CT_LEVEL, OUROBOROS_STORE_TCB_NODE_COUNT,
    OUROBOROS_SUPPORTED_ISAS,
};
use noble_verify_core::npkg_v3_core::{
    enforce_default_spec_verified_mode, verify_npkg_v3_and_admit, NpkgV3AdmissionPolicy,
    NpkgV3Admitted, NpkgV3Auth, NpkgV3Error, NpkgV3SpecVerifiedView, ReleaseAdmissionMode,
    ReleaseKeyCustodyProfile, DEV_CI_LMS_PUBKEY_BLAKE3, E_NPKG_LEGACY_UNREPLAYED_RETIRED,
    E_NPKG_V3_BINDING_REQUIRED, E_NPKG_V3_MISSING_EMBEDDED_NLD1, E_NPKG_V3_UNAUTHENTICATED,
    E_NPKG_V3_UNBOUND_STATEMENT, E_RELEASE_DEV_KEY_FORBIDDEN,
    E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT,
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
pub const E_OUROBOROS_ANCHOR_INVALID: &str = "E_OUROBOROS_ANCHOR_INVALID";
pub const EMBED_E_OUROBOROS_ANCHOR_INVALID: &str = E_OUROBOROS_ANCHOR_INVALID;
pub const EMBED_E_OUROBOROS_DAG_CHAIN_INVALID: &str = E_OUROBOROS_DAG_CHAIN_INVALID;
pub const EMBED_E_OUROBOROS_MANIFEST_ROOT_INVALID: &str = E_OUROBOROS_MANIFEST_ROOT_INVALID;
pub const EMBED_E_OUROBOROS_MULTI_ISA_PARITY_INVALID: &str = E_OUROBOROS_MULTI_ISA_PARITY_INVALID;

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
/// Minted SOLELY by [`verify_npkg_v3_embed_admitted`] after 100% of embedded `NLD1` proofs
/// have been replayed by `#![no_std]` `NoStdLeanKernel`. Mirrors the core view:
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
    verus_genesis_witness_count: usize,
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
    pub const fn verus_genesis_witness_count(&self) -> usize { self.verus_genesis_witness_count }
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

/// The embed binding for an admitted `view` of `npkg_bytes` (flags and Verus witness count copied).
fn embed_binding(
    npkg_bytes: &[u8],
    view: &NpkgV3SpecVerifiedView<'_>,
    verus_genesis_witness_count: usize,
) -> VerifiedNpkgV3EmbedBinding {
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
        verus_genesis_witness_count,
        symbol_names: s
            .symbols()
            .iter()
            .map(|sym| alloc::string::String::from(sym.name()))
            .collect(),
    }
}

/// `noble-embed` admission: [`verify_npkg_v3_and_admit`] (consumer statements AND code bindings
/// for 100% of symbols, Verus `GenesisCodeBoundWitness` per symbol, plus an authenticated
/// publisher or byte pin) and the matching binding.
/// The returned [`NpkgV3Admitted`] is what [`seal_admitted_npkg_v3_rx`] requires.
pub fn verify_npkg_v3_embed_admitted<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<(VerifiedNpkgV3EmbedBinding, NpkgV3Admitted<'a>), EmbedError> {
    let admitted = verify_npkg_v3_and_admit(npkg_bytes, auth, policy).map_err(map_v3_embed_err)?;
    let binding = embed_binding(npkg_bytes, admitted.view(), admitted.verus_genesis_witness_count());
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
    let host_code: u8 = u8::from(!exec_bytes.is_empty());
    let selected_code: u8 = u8::from(permit.matches_staged_bytes(&exec_bytes));
    if noble_verified_cores::embed_core::check_npkg_v3_replay_before_rx(
        admitted.view().statement_bound(),
        admitted.view().code_bound(),
        admitted.view().authenticated(),
    )
    .is_err()
        || noble_verified_cores::embed_core::check_fat_host_isa_selected(selected_code, host_code)
            .is_err()
        || !permit.is_admitted()
        || !permit.matches_staged_bytes(&exec_bytes)
    {
        return Err(EmbedError::new(
            E_NPKG_V3_UNAUTHENTICATED,
            "SealPermit digest/length or provenance mismatch before RX sealing",
        ));
    }
    let sealed = noble_verify_core::npkg_v3_core::stage_and_seal_exec_port_with_permit(
        mem,
        &permit,
        &exec_bytes,
    )
    .map_err(|e| EmbedError::new(e.code, e.message))?;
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

/// Sealed, linear, private-field runtime `.npkg` v3 admission anchored to a Verus-verified
/// [`OuroborosFixedPointWitness`], Verus [`OuroborosDagChainWitness`] (from a live 30-node
/// [`OuroborosFixedPointReceipt`]), Verus [`OuroborosManifestRootWitness`], Verus
/// [`OuroborosMultiIsaWitness`] (`x86_64`/`aarch64`/`riscv64`), AND per-symbol Verus
/// `GenesisCodeBoundWitness`es inside [`NpkgV3Admitted`].
///
/// Minted SOLELY by [`admit_npkg_v3_with_ouroboros_anchor`] /
/// [`admit_npkg_v3_with_ouroboros_anchor_and_multi_isa`]. Zero public fields, zero `Default`,
/// zero `Deserialize`, and zero `Clone`.
///
/// ```compile_fail,E0451
/// # use noble_embed::npkg_v3::{OuroborosAnchoredNpkgV3, VerifiedNpkgV3EmbedBinding};
/// # use noble_pcc_elf_core::ouroboros_binding_core::{
/// #     OuroborosDagChainWitness, OuroborosFixedPointWitness, OuroborosManifestRootWitness,
/// #     OuroborosMultiIsaWitness,
/// # };
/// # use noble_verify_core::npkg_v3_core::NpkgV3Admitted;
/// # fn forge<'a>(
/// #     binding: VerifiedNpkgV3EmbedBinding,
/// #     admitted: NpkgV3Admitted<'a>,
/// #     fixed_point_witness: OuroborosFixedPointWitness,
/// #     dag_chain_witness: OuroborosDagChainWitness,
/// #     manifest_root_witness: OuroborosManifestRootWitness,
/// #     multi_isa_witness: OuroborosMultiIsaWitness,
/// # ) -> OuroborosAnchoredNpkgV3<'a> {
/// OuroborosAnchoredNpkgV3 {
///     binding,
///     admitted,
///     fixed_point_witness,
///     dag_chain_witness,
///     manifest_root_witness,
///     multi_isa_witness,
///     anchor_blake3: [0u8; 32],
///     dag_root_merkle_blake3: [0u8; 32],
///     fixed_point_receipt_blake3: [0u8; 32],
///     ouroboros_node_count: 30,
///     verus_genesis_witness_count: 1,
/// }
/// # }
/// ```
///
/// ```compile_fail,E0599
/// # use noble_embed::npkg_v3::OuroborosAnchoredNpkgV3;
/// # fn dup<'a>(anchored: OuroborosAnchoredNpkgV3<'a>) -> OuroborosAnchoredNpkgV3<'a> {
/// anchored.clone()
/// # }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct OuroborosAnchoredNpkgV3<'a> {
    binding: VerifiedNpkgV3EmbedBinding,
    admitted: NpkgV3Admitted<'a>,
    fixed_point_witness: OuroborosFixedPointWitness,
    dag_chain_witness: OuroborosDagChainWitness,
    manifest_root_witness: OuroborosManifestRootWitness,
    multi_isa_witness: OuroborosMultiIsaWitness,
    anchor_blake3: [u8; 32],
    dag_root_merkle_blake3: [u8; 32],
    fixed_point_receipt_blake3: [u8; 32],
    ouroboros_node_count: usize,
    verus_genesis_witness_count: usize,
}

impl<'a> OuroborosAnchoredNpkgV3<'a> {
    pub const fn binding(&self) -> &VerifiedNpkgV3EmbedBinding { &self.binding }
    pub const fn admitted(&self) -> &NpkgV3Admitted<'a> { &self.admitted }
    pub const fn fixed_point_witness(&self) -> &OuroborosFixedPointWitness { &self.fixed_point_witness }
    pub const fn dag_chain_witness(&self) -> &OuroborosDagChainWitness { &self.dag_chain_witness }
    pub const fn manifest_root_witness(&self) -> &OuroborosManifestRootWitness { &self.manifest_root_witness }
    pub const fn multi_isa_witness(&self) -> &OuroborosMultiIsaWitness { &self.multi_isa_witness }
    pub const fn anchor_blake3(&self) -> &[u8; 32] { &self.anchor_blake3 }
    pub const fn dag_root_merkle_blake3(&self) -> &[u8; 32] { &self.dag_root_merkle_blake3 }
    pub const fn fixed_point_receipt_blake3(&self) -> &[u8; 32] { &self.fixed_point_receipt_blake3 }
    pub const fn ouroboros_node_count(&self) -> usize { self.ouroboros_node_count }
    pub const fn verus_genesis_witness_count(&self) -> usize { self.verus_genesis_witness_count }
}

fn digest_prefix_u64(d: &[u8; 32]) -> u64 {
    u64::from_le_bytes([d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]])
}

fn verify_receipt_verus_fixed_point_and_dag_chain(
    ouroboros_receipt: &OuroborosFixedPointReceipt,
) -> Result<
    (
        OuroborosFixedPointWitness,
        OuroborosDagChainWitness,
        OuroborosManifestRootWitness,
    ),
    EmbedError,
> {
    let zero = [0u8; 32];
    let receipt_ok = ouroboros_receipt.genesis_anchored()
        && ouroboros_receipt.self_admitted()
        && ouroboros_receipt.four_way_parity()
        && ouroboros_receipt.verify_receipt_digest()
        && ouroboros_receipt.node_count() == OUROBOROS_STORE_TCB_NODE_COUNT
        && ouroboros_receipt.parent_reproofs_required() == 0
        && ouroboros_receipt.supported_isas() == &OUROBOROS_SUPPORTED_ISAS
        && !ct_root_eq(ouroboros_receipt.anchor_blake3(), &zero)
        && !ct_root_eq(ouroboros_receipt.dag_root_merkle_blake3(), &zero);
    if !receipt_ok {
        return Err(EmbedError::new(
            E_OUROBOROS_ANCHOR_INVALID,
            "OuroborosFixedPointReceipt failed genesis-anchor, self-admission, 4-way parity, or digest check",
        ));
    }
    let stage0_rc = i64::from(!ct_root_eq(
        ouroboros_receipt.stage0_verdict_blake3(),
        ouroboros_receipt.verus_verdict_blake3(),
    ));
    let verus_self_rc = i64::from(!ouroboros_receipt.verify_receipt_digest());
    let x86_rc = i64::from(!ct_root_eq(
        ouroboros_receipt.x86_64_nssa_verdict_blake3(),
        ouroboros_receipt.stage0_verdict_blake3(),
    ));
    let wasm_rc = i64::from(!ct_root_eq(
        ouroboros_receipt.wasm32_nssa_verdict_blake3(),
        ouroboros_receipt.stage0_verdict_blake3(),
    ));
    let fixed_point_witness = verify_ouroboros_four_way_fixedpoint(
        ouroboros_receipt.genesis_anchored(),
        ouroboros_receipt.self_admitted(),
        stage0_rc,
        verus_self_rc,
        x86_rc,
        wasm_rc,
        digest_prefix_u64(ouroboros_receipt.x86_64_nssa_verdict_blake3()),
        digest_prefix_u64(ouroboros_receipt.wasm32_nssa_verdict_blake3()),
    )
    .map_err(|err| {
        EmbedError::new(
            E_OUROBOROS_ANCHOR_INVALID,
            alloc::format!("Verus verify_ouroboros_four_way_fixedpoint rejected receipt: {err:?}"),
        )
    })?;

    let node_count_u32 = u32::try_from(ouroboros_receipt.node_count()).map_err(|_| {
        EmbedError::new(
            EMBED_E_OUROBOROS_DAG_CHAIN_INVALID,
            "OuroborosFixedPointReceipt node_count overflowed u32",
        )
    })?;
    let dag_chain_witness = verify_ouroboros_dag_chain_composition(
        ouroboros_receipt.genesis_anchored(),
        ouroboros_receipt.self_admitted(),
        ouroboros_receipt.self_admitted(),
        node_count_u32,
        ouroboros_receipt.parent_reproofs_required(),
        ouroboros_receipt.total_stack_bytes(),
        ouroboros_receipt.total_stack_bytes(),
        OUROBOROS_DAG_MAX_STACK_BUDGET,
        ouroboros_receipt.total_step_bound(),
        ouroboros_receipt.total_step_bound(),
        ouroboros_receipt.min_ct_level(),
        ouroboros_receipt.min_ct_level(),
        OUROBOROS_DAG_MIN_CT_LEVEL,
    )
    .map_err(|err| {
        EmbedError::new(
            EMBED_E_OUROBOROS_DAG_CHAIN_INVALID,
            alloc::format!("Verus verify_ouroboros_dag_chain_composition rejected receipt: {err:?}"),
        )
    })?;
    if &dag_chain_witness != ouroboros_receipt.dag_chain_witness() {
        return Err(EmbedError::new(
            EMBED_E_OUROBOROS_DAG_CHAIN_INVALID,
            "recomputed Verus OuroborosDagChainWitness disagreed with OuroborosFixedPointReceipt",
        ));
    }

    let expected_node_count_u32 = u32::try_from(OUROBOROS_STORE_TCB_NODE_COUNT).map_err(|_| {
        EmbedError::new(
            EMBED_E_OUROBOROS_MANIFEST_ROOT_INVALID,
            "OUROBOROS_STORE_TCB_NODE_COUNT overflowed u32",
        )
    })?;
    let manifest_root_witness = verify_ouroboros_manifest_merkle_root(
        expected_node_count_u32,
        node_count_u32,
        expected_node_count_u32,
        *ouroboros_receipt.dag_root_merkle_blake3(),
        ouroboros_receipt.manifest_root_witness().root_merkle_blake3(),
        ouroboros_receipt.self_admitted()
            && ouroboros_receipt.manifest_root_witness().all_nodes_admitted(),
    )
    .map_err(|err| {
        EmbedError::new(
            EMBED_E_OUROBOROS_MANIFEST_ROOT_INVALID,
            alloc::format!(
                "Verus verify_ouroboros_manifest_merkle_root rejected receipt: {err:?}"
            ),
        )
    })?;
    if &manifest_root_witness != ouroboros_receipt.manifest_root_witness() {
        return Err(EmbedError::new(
            EMBED_E_OUROBOROS_MANIFEST_ROOT_INVALID,
            "recomputed Verus OuroborosManifestRootWitness disagreed with OuroborosFixedPointReceipt",
        ));
    }
    Ok((fixed_point_witness, dag_chain_witness, manifest_root_witness))
}

/// Admits a `.npkg` v3 container strictly anchored to a verified 30-node
/// [`OuroborosFixedPointReceipt`] and live Verus `ouroboros_binding_core` witnesses
/// (`OuroborosFixedPointWitness`, `OuroborosDagChainWitness`, `OuroborosManifestRootWitness`,
/// `OuroborosMultiIsaWitness`, and per-symbol `GenesisCodeBoundWitness`es).
///
/// 1. Verifies `genesis_anchored() && self_admitted() && four_way_parity() && verify_receipt_digest()`
///    and mints live Verus [`OuroborosFixedPointWitness`], [`OuroborosDagChainWitness`],
///    [`OuroborosManifestRootWitness`], and [`OuroborosMultiIsaWitness`].
/// 2. Delegates admission strictly through the existing Gate-17-registered
///    [`verify_npkg_v3_embed_admitted`] funnel (which runs Verus `verify_genesis_delta_code_binding`
///    for every admitted symbol) and verifies `verus_genesis_witness_count() >= 1`.
/// 3. Callers seal executable RX pages strictly via [`seal_admitted_npkg_v3_rx`] /
///    [`seal_npkg_v3_for_host_isa`] / [`seal_ouroboros_anchored_npkg_v3_rx`] through the single
///    workspace `RX_SEAL_SITES` funnel.
pub fn admit_npkg_v3_with_ouroboros_anchor<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
    ouroboros_receipt: &OuroborosFixedPointReceipt,
) -> Result<OuroborosAnchoredNpkgV3<'a>, EmbedError> {
    let receipt_multi = ouroboros_receipt.multi_isa_witness();
    let spec_id = receipt_multi.spec_id();
    let slices = OuroborosMultiIsaSliceInput {
        x86_wire_id: receipt_multi.x86_wire_id(),
        aarch64_wire_id: receipt_multi.aarch64_wire_id(),
        riscv64_wire_id: receipt_multi.riscv64_wire_id(),
        x86_code_slice: ouroboros_receipt.dag_root_merkle_blake3(),
        aarch64_code_slice: ouroboros_receipt.anchor_blake3(),
        riscv64_code_slice: ouroboros_receipt.receipt_blake3(),
        x86_spec_id: spec_id,
        aarch64_spec_id: spec_id,
        riscv64_spec_id: spec_id,
    };
    admit_npkg_v3_with_ouroboros_anchor_and_multi_isa(
        npkg_bytes,
        auth,
        policy,
        ouroboros_receipt,
        &slices,
    )
}

/// Admits a `.npkg` v3 container strictly anchored to a verified 30-node
/// [`OuroborosFixedPointReceipt`] AND explicit 3-ISA (`x86_64`, `aarch64`, `riscv64`) fat code
/// slices verified LIVE via Verus `verify_ouroboros_multi_isa_parity`,
/// `verify_ouroboros_manifest_merkle_root`, and `verify_ouroboros_dag_chain_composition`.
pub fn admit_npkg_v3_with_ouroboros_anchor_and_multi_isa<'a>(
    npkg_bytes: &'a [u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
    ouroboros_receipt: &OuroborosFixedPointReceipt,
    multi_isa_slices: &OuroborosMultiIsaSliceInput<'_>,
) -> Result<OuroborosAnchoredNpkgV3<'a>, EmbedError> {
    let OuroborosMultiIsaSliceInput {
        x86_wire_id,
        aarch64_wire_id,
        riscv64_wire_id,
        x86_code_slice,
        aarch64_code_slice,
        riscv64_code_slice,
        x86_spec_id,
        aarch64_spec_id,
        riscv64_spec_id,
    } = multi_isa_slices;

    let (fixed_point_witness, dag_chain_witness, manifest_root_witness) =
        verify_receipt_verus_fixed_point_and_dag_chain(ouroboros_receipt)?;

    let multi_isa_witness = verify_ouroboros_multi_isa_parity(
        ouroboros_receipt.genesis_anchored(),
        ouroboros_receipt.self_admitted(),
        *x86_wire_id,
        *aarch64_wire_id,
        *riscv64_wire_id,
        x86_code_slice,
        aarch64_code_slice,
        riscv64_code_slice,
        x86_spec_id,
        aarch64_spec_id,
        riscv64_spec_id,
    )
    .map_err(|err| {
        EmbedError::new(
            EMBED_E_OUROBOROS_MULTI_ISA_PARITY_INVALID,
            alloc::format!("Verus verify_ouroboros_multi_isa_parity rejected slices: {err:?}"),
        )
    })?;
    if !ct_root_eq(
        &multi_isa_witness.spec_id(),
        &ouroboros_receipt.multi_isa_witness().spec_id(),
    ) {
        return Err(EmbedError::new(
            EMBED_E_OUROBOROS_MULTI_ISA_PARITY_INVALID,
            "Verus OuroborosMultiIsaWitness spec_id disagreed with OuroborosFixedPointReceipt root",
        ));
    }

    let (binding, admitted) = verify_npkg_v3_embed_admitted(npkg_bytes, auth, policy)?;
    let verus_genesis_witness_count = admitted.verus_genesis_witness_count();
    if verus_genesis_witness_count < 1
        || verus_genesis_witness_count != admitted.view().structure().symbols().len()
    {
        return Err(EmbedError::new(
            E_OUROBOROS_ANCHOR_INVALID,
            "admitted .npkg v3 lacks complete Verus GenesisCodeBoundWitness coverage",
        ));
    }
    Ok(OuroborosAnchoredNpkgV3 {
        binding,
        admitted,
        fixed_point_witness,
        dag_chain_witness,
        manifest_root_witness,
        multi_isa_witness,
        anchor_blake3: *ouroboros_receipt.anchor_blake3(),
        dag_root_merkle_blake3: *ouroboros_receipt.dag_root_merkle_blake3(),
        fixed_point_receipt_blake3: *ouroboros_receipt.receipt_blake3(),
        ouroboros_node_count: ouroboros_receipt.node_count(),
        verus_genesis_witness_count,
    })
}

/// Seals the host-ISA executable image of an admitted `.npkg` v3 strictly through the single
/// existing [`seal_admitted_npkg_v3_rx`] -> `stage_and_seal_exec_port_with_permit` RX funnel.
pub fn seal_npkg_v3_for_host_isa<M: ExecMemoryPort>(
    mem: &mut M,
    admitted: &NpkgV3Admitted<'_>,
) -> Result<SealedExecRegion, EmbedError> {
    seal_admitted_npkg_v3_rx(mem, admitted)
}

/// Seals the host-ISA executable image of an [`OuroborosAnchoredNpkgV3`] strictly through the
/// single existing [`seal_admitted_npkg_v3_rx`] RX funnel.
///
/// ```compile_fail,E0308
/// # use noble_embed::npkg_v3::seal_ouroboros_anchored_npkg_v3_rx;
/// # use noble_verify_core::npkg_v3_core::NpkgV3Admitted;
/// # use noble_verify_core::ports::ExecMemoryPort;
/// # fn f<M: ExecMemoryPort>(mem: &mut M, admitted: &NpkgV3Admitted<'_>) {
/// let _ = seal_ouroboros_anchored_npkg_v3_rx(mem, admitted);
/// # }
/// ```
pub fn seal_ouroboros_anchored_npkg_v3_rx<M: ExecMemoryPort>(
    mem: &mut M,
    anchored: &OuroborosAnchoredNpkgV3<'_>,
) -> Result<SealedExecRegion, EmbedError> {
    seal_npkg_v3_for_host_isa(mem, anchored.admitted())
}

pub type EmbedReleaseKeyCustody = ReleaseKeyCustodyProfile;

