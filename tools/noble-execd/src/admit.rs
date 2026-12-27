#![forbid(unsafe_code)]
//! Fail-closed `.npkg` admission built directly on trusted `noble-witness-check::verify_npkg_bytes`.
//!
//! `VerifiedAdmission` has strictly private fields and implements ZERO `Deserialize` / `Default`.
//! It can ONLY be minted by [`verify_npkg_bytes`] after full container, ELF64,
//! `.dynsym`, SP 800-208 LMS approval, and optional live triple-kernel replay checks pass.

const NPKG_PAYLOAD_OFF_HDR: usize = 176;
const NPKG_PAYLOAD_LEN_HDR: usize = 184;
const ELF_PT_LOAD: u32 = 1;

/// Closed admission kind distinguishing direct ELF execution from library zero-copy `mmap`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum AdmissionKind {
    Exec,
    Library,
}

/// Sealed, private-constructor verification verdict minted solely by [`verify_npkg_bytes`].
/// Intentionally does NOT implement `Deserialize` or `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedAdmission {
    npkg_blake3: [u8; 32],
    npkg_blake3_hex: String,
    header_blake3_hex: String,
    spec_id_hex: String,
    contract_id_hex: String,
    abi_id_hex: String,
    artifact_blake3_hex: String,
    exec_text_off: u64,
    exec_text_len: u64,
    exec_text_blake3_hex: String,
    executable_entry_vaddr: Option<u64>,
    is_live_replayed: bool,
    is_independent_kernel_verified: bool,
    verus_genesis_witness_count: usize,
    symbols: Vec<crate::rpc::protocol::SymbolWireEntry>,
    symtab_json: String,
}

impl VerifiedAdmission {
    pub const fn npkg_blake3(&self) -> [u8; 32] { self.npkg_blake3 }
    pub fn npkg_blake3_hex(&self) -> &str { &self.npkg_blake3_hex }
    pub fn header_blake3_hex(&self) -> &str { &self.header_blake3_hex }
    pub fn spec_id_hex(&self) -> &str { &self.spec_id_hex }
    pub fn contract_id_hex(&self) -> &str { &self.contract_id_hex }
    pub fn abi_id_hex(&self) -> &str { &self.abi_id_hex }
    pub fn artifact_blake3_hex(&self) -> &str { &self.artifact_blake3_hex }
    pub const fn exec_text_off(&self) -> u64 { self.exec_text_off }
    pub const fn exec_text_len(&self) -> u64 { self.exec_text_len }
    pub fn exec_text_blake3_hex(&self) -> &str { &self.exec_text_blake3_hex }
    pub const fn executable_entry_vaddr(&self) -> Option<u64> { self.executable_entry_vaddr }
    pub const fn is_live_replayed(&self) -> bool { self.is_live_replayed }
    pub const fn is_independent_kernel_verified(&self) -> bool { self.is_independent_kernel_verified }
    pub const fn verus_genesis_witness_count(&self) -> usize { self.verus_genesis_witness_count }
    pub fn symbols(&self) -> &[crate::rpc::protocol::SymbolWireEntry] { &self.symbols }
    pub fn symtab_json(&self) -> &str { &self.symtab_json }

    /// Enforce that `ExecAdmit` only succeeds when the ELF payload has a verified executable entry.
    pub fn ensure_executable_if_required(
        &self,
        kind: AdmissionKind,
    ) -> Result<(), crate::error::Failure> {
        match kind {
            AdmissionKind::Library => Ok(()),
            AdmissionKind::Exec => {
                if self.executable_entry_vaddr.is_none() {
                    return Err(crate::error::Failure::new(
                        crate::error::E_NOT_EXECUTABLE,
                        "verified .npkg ELF64 payload has no valid executable e_entry inside PF_X",
                    ));
                }
                Ok(())
            }
        }
    }
}

/// Extract the verified `payload` ELF64 slice from already-verified `.npkg` bytes and
/// re-assert its BLAKE3 digest against `expected_artifact_hex` (defense in depth).
pub fn extract_verified_payload_slice<'a>(
    npkg_bytes: &'a [u8],
    expected_artifact_hex: &str,
) -> Result<&'a [u8], crate::error::Failure> {
    let payload_off = noble_pcc_core::elf64_loader::read_u64_le(npkg_bytes, NPKG_PAYLOAD_OFF_HDR)
        .ok_or_else(|| {
            crate::error::Failure::new(
                crate::error::E_PAYLOAD_SLICE,
                "missing payload_off in .npkg header",
            )
        })?;
    let payload_len = noble_pcc_core::elf64_loader::read_u64_le(npkg_bytes, NPKG_PAYLOAD_LEN_HDR)
        .ok_or_else(|| {
            crate::error::Failure::new(
                crate::error::E_PAYLOAD_SLICE,
                "missing payload_len in .npkg header",
            )
        })?;
    if payload_len == 0 {
        return Err(crate::error::Failure::new(
            crate::error::E_PAYLOAD_SLICE,
            "empty ELF payload in .npkg",
        ));
    }
    let start = usize::try_from(payload_off).map_err(|_| {
        crate::error::Failure::new(crate::error::E_PAYLOAD_SLICE, "payload_off exceeds usize")
    })?;
    let len = usize::try_from(payload_len).map_err(|_| {
        crate::error::Failure::new(crate::error::E_PAYLOAD_SLICE, "payload_len exceeds usize")
    })?;
    let end = start.checked_add(len).ok_or_else(|| {
        crate::error::Failure::new(crate::error::E_PAYLOAD_SLICE, "payload end overflow")
    })?;
    let slice = npkg_bytes.get(start..end).ok_or_else(|| {
        crate::error::Failure::new(
            crate::error::E_PAYLOAD_SLICE,
            "payload slice out of .npkg bounds",
        )
    })?;
    let computed_hex = blake3::hash(slice).to_hex().to_string();
    if computed_hex != expected_artifact_hex {
        return Err(crate::error::Failure::new(
            crate::error::E_PAYLOAD_SLICE,
            format!("payload BLAKE3 `{computed_hex}` != verified `{expected_artifact_hex}`"),
        ));
    }
    Ok(slice)
}

fn inspect_executable_entry_for_isa(
    payload: &[u8],
    expected_isa: noble_pcc_core::elf64_loader::TargetIsa,
) -> Result<Option<u64>, crate::error::Failure> {
    let ehdr =
        noble_pcc_core::elf64_loader::parse_elf64_header_for_isa(payload, expected_isa).map_err(
            |e| {
                crate::error::Failure::new(
                    crate::error::E_PAYLOAD_SLICE,
                    format!("invalid ELF64 payload header: {e:?}"),
                )
            },
        )?;
    if ehdr.e_entry == 0 {
        return Ok(None);
    }
    let phoff = usize::try_from(ehdr.e_phoff).map_err(|_| {
        crate::error::Failure::new(crate::error::E_PAYLOAD_SLICE, "e_phoff exceeds usize")
    })?;
    let phent = usize::from(noble_pcc_core::elf64_loader::ELF64_PHENTSIZE);
    for idx in 0..usize::from(ehdr.e_phnum) {
        let base = idx
            .checked_mul(phent)
            .and_then(|o| phoff.checked_add(o))
            .ok_or_else(|| {
                crate::error::Failure::new(crate::error::E_PAYLOAD_SLICE, "phdr offset overflow")
            })?;
        let p_type = noble_pcc_core::elf64_loader::read_u32_le(payload, base).ok_or_else(|| {
            crate::error::Failure::new(crate::error::E_PAYLOAD_SLICE, "phdr p_type truncated")
        })?;
        if p_type != ELF_PT_LOAD {
            continue;
        }
        let p_flags = noble_pcc_core::elf64_loader::read_u32_le(payload, base.saturating_add(4))
            .ok_or_else(|| {
                crate::error::Failure::new(crate::error::E_PAYLOAD_SLICE, "phdr p_flags truncated")
            })?;
        if (p_flags & noble_pcc_core::elf64_loader::PF_X) == 0 {
            continue;
        }
        let p_vaddr = noble_pcc_core::elf64_loader::read_u64_le(payload, base.saturating_add(16))
            .ok_or_else(|| {
                crate::error::Failure::new(crate::error::E_PAYLOAD_SLICE, "phdr p_vaddr truncated")
            })?;
        let p_filesz = noble_pcc_core::elf64_loader::read_u64_le(payload, base.saturating_add(32))
            .ok_or_else(|| {
                crate::error::Failure::new(crate::error::E_PAYLOAD_SLICE, "phdr p_filesz truncated")
            })?;
        let seg_end = p_vaddr.checked_add(p_filesz).ok_or_else(|| {
            crate::error::Failure::new(crate::error::E_PAYLOAD_SLICE, "PF_X segment vaddr overflow")
        })?;
        if ehdr.e_entry >= p_vaddr && ehdr.e_entry < seg_end {
            return Ok(Some(ehdr.e_entry));
        }
    }
    Err(crate::error::Failure::new(
        crate::error::E_NOT_EXECUTABLE,
        format!(
            "ELF64 e_entry 0x{:x} does not fall within any PF_X PT_LOAD",
            ehdr.e_entry
        ),
    ))
}

fn inspect_executable_entry(payload: &[u8]) -> Result<Option<u64>, crate::error::Failure> {
    inspect_executable_entry_for_isa(payload, noble_pcc_core::elf64_loader::TargetIsa::X86_64)
}

/// Fail-closed production dev-key firewall rejecting the compiled-in CI dev LMS key.
pub fn reject_dev_ci_pubkey(
    pubkey: &noble_pcc::pqc_lms::LmsPublicKey,
) -> Result<(), crate::error::Failure> {
    let pubkey_bytes = pubkey.to_bytes();
    let is_non_dev_key =
        !noble_verify_core::npkg_v3_core::is_dev_ci_lms_pubkey_bytes(&pubkey_bytes);
    if noble_verified_cores::tools_runtime_core::check_execd_sandbox_and_rpc_gate(
        is_non_dev_key,
        true,
        pubkey_bytes.len() as u64,
        u64::MAX,
    )
    .is_err()
    {
        return Err(crate::error::Failure::new(
            noble_verify_core::npkg_v3_core::E_RELEASE_DEV_KEY_FORBIDDEN,
            format!(
                "CI dev LMS public key (blake3={}) is forbidden in noble-execd daemon admission",
                noble_verify_core::npkg_v3_core::DEV_CI_LMS_PUBKEY_BLAKE3_HEX
            ),
        ));
    }
    Ok(())
}

fn convert_verified_symbols(
    syms: &[noble_witness_check::VerifiedNpkgSymbol],
) -> Result<(Vec<crate::rpc::protocol::SymbolWireEntry>, String), crate::error::Failure> {
    let mut entries = Vec::with_capacity(syms.len());
    for s in syms {
        entries.push(crate::rpc::protocol::SymbolWireEntry {
            name: s.name().to_string(),
            offset: s.offset(),
            size: s.size(),
            stack_bound: s.stack_bound(),
            isa: s.isa().to_string(),
            vaddr: s.vaddr(),
            slice_blake3: s.slice_blake3().to_string(),
        });
    }
    let symtab_json = serde_json::to_string(&entries).map_err(|e| {
        crate::error::Failure::new(
            crate::error::E_PROTOCOL,
            format!("failed serializing verified symtab: {e}"),
        )
    })?;
    Ok((entries, symtab_json))
}

/// Fail-closed in-process `.npkg` verification delegating directly to `noble-witness-check`.
pub fn verify_npkg_bytes<'a>(
    npkg_bytes: &'a [u8],
    pubkey: &noble_pcc::pqc_lms::LmsPublicKey,
    replay_policy: noble_witness_check::NpkgReplayPolicy<'_>,
) -> Result<(VerifiedAdmission, &'a [u8]), crate::error::Failure> {
    reject_dev_ci_pubkey(pubkey)?;
    let require_proof = matches!(replay_policy, noble_witness_check::NpkgReplayPolicy::RequireLiveReplay(_));
    let witness = noble_witness_check::verify_npkg_bytes(&noble_witness_check::NpkgVerifyRequest {
        npkg_bytes,
        pubkey,
        manifest_override_json: None,
        symbol_receipts_override_json: None,
        replay_policy,
    })
    .map_err(|e| crate::error::Failure::from_witness(&e))?;

    // Default daemon policy authorizes signed code, not a theorem. Never substitute
    // successful replay of a package-selected statement for strict proof admission.
    // Signed code is all unverified text (audit F7); under the proof policy only bytes
    // outside every symbol span may be.
    if !witness.authenticated()
        || witness.exported_symbol_count() == 0
        || witness.authenticated_symbol_count() != witness.exported_symbol_count()
        || (require_proof && (!witness.admitted() || !witness.verified()
            || !witness.live_replayed() || !witness.independent_kernel_verified()
            || witness.verified_symbol_count() != witness.exported_symbol_count()
            || witness.unverified_symbol_bytes() != 0))
        || !witness.wx_clean()
    {
        return Err(crate::error::Failure::new(
            "E_NPKG_ADMISSION_INVARIANT",
            "package did not meet daemon authentication, coverage, W^X or proof policy",
        ));
    }

    let payload = extract_verified_payload_slice(npkg_bytes, witness.artifact_blake3())?;
    let executable_entry_vaddr = inspect_executable_entry(payload)?;
    let (symbols, symtab_json) = convert_verified_symbols(witness.symbols())?;
    let npkg_blake3 = *blake3::hash(npkg_bytes).as_bytes();
    let npkg_blake3_hex = blake3::Hash::from_bytes(npkg_blake3).to_hex().to_string();
    if npkg_blake3_hex != witness.npkg_blake3() {
        return Err(crate::error::Failure::new(
            "E_NPKG_DIGEST_INVARIANT",
            "recomputed npkg_blake3 disagreed with witness checker",
        ));
    }

    let admission = VerifiedAdmission {
        npkg_blake3,
        npkg_blake3_hex,
        header_blake3_hex: witness.header_blake3().to_string(),
        spec_id_hex: witness.spec_id().to_string(),
        contract_id_hex: witness.contract_id().to_string(),
        abi_id_hex: witness.abi_id().to_string(),
        artifact_blake3_hex: witness.artifact_blake3().to_string(),
        exec_text_off: witness.exec_text_off(),
        exec_text_len: witness.exec_text_len(),
        exec_text_blake3_hex: witness.exec_text_blake3().to_string(),
        executable_entry_vaddr,
        is_live_replayed: witness.live_replayed(),
        is_independent_kernel_verified: witness.independent_kernel_verified(),
        verus_genesis_witness_count: 0,
        symbols,
        symtab_json,
    };
    Ok((admission, payload))
}

/// Fail-closed error code returned when `.npkg` v3 daemon admission lacks a verified Verus
/// `GenesisCodeBoundWitness`.
pub const E_EXECD_VERUS_GENESIS_WITNESS_MISSING: &str = "E_EXECD_VERUS_GENESIS_WITNESS_MISSING";
/// Fail-closed error code returned when Ouroboros-anchored daemon admission fails Verus
/// `OuroborosFixedPointWitness` or receipt anchor validation.
pub const E_EXECD_OUROBOROS_ANCHOR_INVALID: &str = "E_EXECD_OUROBOROS_ANCHOR_INVALID";
/// Fail-closed error code returned when Ouroboros-anchored daemon admission fails Verus
/// `verify_ouroboros_dag_chain_composition` (`OuroborosDagChainWitness`).
pub const E_EXECD_OUROBOROS_DAG_CHAIN_INVALID: &str = "E_EXECD_OUROBOROS_DAG_CHAIN_INVALID";
/// Fail-closed error code returned when Ouroboros-anchored daemon admission fails Verus
/// `verify_ouroboros_manifest_merkle_root` (`OuroborosManifestRootWitness`).
pub const E_EXECD_OUROBOROS_MANIFEST_ROOT_INVALID: &str =
    "E_EXECD_OUROBOROS_MANIFEST_ROOT_INVALID";
/// Fail-closed error code returned when Ouroboros-anchored daemon admission fails Verus
/// `verify_ouroboros_multi_isa_parity` (`OuroborosMultiIsaWitness`).
pub const E_EXECD_OUROBOROS_MULTI_ISA_INVALID: &str = "E_EXECD_OUROBOROS_MULTI_ISA_INVALID";

/// Sealed, linear, private-field Ouroboros-anchored daemon admission carrying live Verus
/// `OuroborosFixedPointWitness`, `OuroborosDagChainWitness`, `OuroborosManifestRootWitness`,
/// `OuroborosMultiIsaWitness`, and per-symbol `GenesisCodeBoundWitness` coverage
/// (`VerifiedAdmission`).
///
/// Minted SOLELY by [`verify_npkg_v3_bytes_for_daemon_ouroboros_anchored`]. Zero public fields,
/// zero `pub fn new()`, zero `Default`, zero `Deserialize`, and zero `Clone`.
///
/// ```compile_fail,E0451
/// # use noble_execd::admit::{OuroborosAnchoredDaemonAdmission, VerifiedAdmission};
/// # use noble_pcc_core::ouroboros_binding_core::{
/// #     OuroborosDagChainWitness, OuroborosFixedPointWitness, OuroborosManifestRootWitness,
/// #     OuroborosMultiIsaWitness,
/// # };
/// # fn forge(
/// #     admission: VerifiedAdmission,
/// #     fixed_point_witness: OuroborosFixedPointWitness,
/// #     dag_chain_witness: OuroborosDagChainWitness,
/// #     manifest_root_witness: OuroborosManifestRootWitness,
/// #     multi_isa_witness: OuroborosMultiIsaWitness,
/// # ) -> OuroborosAnchoredDaemonAdmission {
/// OuroborosAnchoredDaemonAdmission {
///     admission,
///     fixed_point_witness,
///     dag_chain_witness,
///     manifest_root_witness,
///     multi_isa_witness,
///     anchor_blake3: [0u8; 32],
///     dag_root_merkle_blake3: [0u8; 32],
///     fixed_point_receipt_blake3: [0u8; 32],
/// }
/// # }
/// ```
///
/// ```compile_fail,E0599
/// # use noble_execd::admit::OuroborosAnchoredDaemonAdmission;
/// # fn dup(a: OuroborosAnchoredDaemonAdmission) -> OuroborosAnchoredDaemonAdmission {
/// a.clone()
/// # }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct OuroborosAnchoredDaemonAdmission {
    admission: VerifiedAdmission,
    fixed_point_witness: noble_pcc_core::ouroboros_binding_core::OuroborosFixedPointWitness,
    dag_chain_witness: noble_pcc_core::ouroboros_binding_core::OuroborosDagChainWitness,
    manifest_root_witness: noble_pcc_core::ouroboros_binding_core::OuroborosManifestRootWitness,
    multi_isa_witness: noble_pcc_core::ouroboros_binding_core::OuroborosMultiIsaWitness,
    anchor_blake3: [u8; 32],
    dag_root_merkle_blake3: [u8; 32],
    fixed_point_receipt_blake3: [u8; 32],
}

impl OuroborosAnchoredDaemonAdmission {
    pub const fn admission(&self) -> &VerifiedAdmission {
        &self.admission
    }

    pub const fn fixed_point_witness(
        &self,
    ) -> &noble_pcc_core::ouroboros_binding_core::OuroborosFixedPointWitness {
        &self.fixed_point_witness
    }

    pub const fn dag_chain_witness(
        &self,
    ) -> &noble_pcc_core::ouroboros_binding_core::OuroborosDagChainWitness {
        &self.dag_chain_witness
    }

    pub const fn manifest_root_witness(
        &self,
    ) -> &noble_pcc_core::ouroboros_binding_core::OuroborosManifestRootWitness {
        &self.manifest_root_witness
    }

    pub const fn multi_isa_witness(
        &self,
    ) -> &noble_pcc_core::ouroboros_binding_core::OuroborosMultiIsaWitness {
        &self.multi_isa_witness
    }

    pub const fn anchor_blake3(&self) -> &[u8; 32] {
        &self.anchor_blake3
    }

    pub const fn dag_root_merkle_blake3(&self) -> &[u8; 32] {
        &self.dag_root_merkle_blake3
    }

    pub const fn fixed_point_receipt_blake3(&self) -> &[u8; 32] {
        &self.fixed_point_receipt_blake3
    }
}

fn digest_prefix_u64(d: &[u8; 32]) -> u64 {
    u64::from_le_bytes([d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]])
}

/// Fail-closed Ouroboros-anchored `.npkg` v3 daemon admission enforcing LIVE Verus
/// `OuroborosDagChainWitness`, `OuroborosManifestRootWitness`, `OuroborosMultiIsaWitness`,
/// `OuroborosFixedPointWitness`, AND per-symbol `GenesisCodeBoundWitness`es before returning
/// [`OuroborosAnchoredDaemonAdmission`].
///
/// Delegates `.npkg` v3 replay strictly through the single Gate-17-registered
/// [`verify_npkg_v3_bytes_for_daemon`] funnel.
pub fn verify_npkg_v3_bytes_for_daemon_ouroboros_anchored<'a>(
    npkg_bytes: &'a [u8],
    auth: &noble_verify_core::npkg_v3_core::NpkgV3Auth<'_>,
    policy: &noble_verify_core::npkg_v3_core::NpkgV3AdmissionPolicy<'_>,
    ouroboros_receipt: &noble_store_core::ouroboros_store::OuroborosFixedPointReceipt,
    multi_isa_slices: &noble_store_core::ouroboros_store::OuroborosMultiIsaSliceInput<'_>,
) -> Result<(OuroborosAnchoredDaemonAdmission, &'a [u8]), crate::error::Failure> {
    let noble_store_core::ouroboros_store::OuroborosMultiIsaSliceInput {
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

    let zero = [0u8; 32];
    let receipt_ok = ouroboros_receipt.genesis_anchored()
        && ouroboros_receipt.self_admitted()
        && ouroboros_receipt.four_way_parity()
        && ouroboros_receipt.verify_receipt_digest()
        && ouroboros_receipt.node_count()
            == noble_store_core::ouroboros_store::OUROBOROS_STORE_TCB_NODE_COUNT
        && ouroboros_receipt.parent_reproofs_required() == 0
        && ouroboros_receipt.supported_isas()
            == &noble_store_core::ouroboros_store::OUROBOROS_SUPPORTED_ISAS
        && !noble_verify_core::pqc_lms::ct_root_eq(ouroboros_receipt.anchor_blake3(), &zero)
        && !noble_verify_core::pqc_lms::ct_root_eq(
            ouroboros_receipt.dag_root_merkle_blake3(),
            &zero,
        );
    if !receipt_ok {
        return Err(crate::error::Failure::new(
            E_EXECD_OUROBOROS_ANCHOR_INVALID,
            "OuroborosFixedPointReceipt failed genesis-anchor, 30-node, 4-way parity, or digest check",
        ));
    }

    let stage0_rc = i64::from(!noble_verify_core::pqc_lms::ct_root_eq(
        ouroboros_receipt.stage0_verdict_blake3(),
        ouroboros_receipt.verus_verdict_blake3(),
    ));
    let verus_self_rc = i64::from(!ouroboros_receipt.verify_receipt_digest());
    let x86_rc = i64::from(!noble_verify_core::pqc_lms::ct_root_eq(
        ouroboros_receipt.x86_64_nssa_verdict_blake3(),
        ouroboros_receipt.stage0_verdict_blake3(),
    ));
    let wasm_rc = i64::from(!noble_verify_core::pqc_lms::ct_root_eq(
        ouroboros_receipt.wasm32_nssa_verdict_blake3(),
        ouroboros_receipt.stage0_verdict_blake3(),
    ));
    let fixed_point_witness =
        noble_pcc_core::ouroboros_binding_core::verify_ouroboros_four_way_fixedpoint(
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
            crate::error::Failure::new(
                E_EXECD_OUROBOROS_ANCHOR_INVALID,
                format!("Verus verify_ouroboros_four_way_fixedpoint rejected receipt: {err:?}"),
            )
        })?;

    let node_count_u32 = u32::try_from(ouroboros_receipt.node_count()).map_err(|_| {
        crate::error::Failure::new(
            E_EXECD_OUROBOROS_DAG_CHAIN_INVALID,
            "OuroborosFixedPointReceipt node_count overflowed u32",
        )
    })?;
    let dag_chain_witness =
        noble_pcc_core::ouroboros_binding_core::verify_ouroboros_dag_chain_composition(
            ouroboros_receipt.genesis_anchored(),
            ouroboros_receipt.self_admitted(),
            ouroboros_receipt.self_admitted(),
            node_count_u32,
            ouroboros_receipt.parent_reproofs_required(),
            ouroboros_receipt.total_stack_bytes(),
            ouroboros_receipt.total_stack_bytes(),
            noble_store_core::ouroboros_store::OUROBOROS_DAG_MAX_STACK_BUDGET,
            ouroboros_receipt.total_step_bound(),
            ouroboros_receipt.total_step_bound(),
            ouroboros_receipt.min_ct_level(),
            ouroboros_receipt.min_ct_level(),
            noble_store_core::ouroboros_store::OUROBOROS_DAG_MIN_CT_LEVEL,
        )
        .map_err(|err| {
            crate::error::Failure::new(
                E_EXECD_OUROBOROS_DAG_CHAIN_INVALID,
                format!("Verus verify_ouroboros_dag_chain_composition rejected receipt: {err:?}"),
            )
        })?;
    if &dag_chain_witness != ouroboros_receipt.dag_chain_witness() {
        return Err(crate::error::Failure::new(
            E_EXECD_OUROBOROS_DAG_CHAIN_INVALID,
            "recomputed Verus OuroborosDagChainWitness disagreed with OuroborosFixedPointReceipt",
        ));
    }

    let expected_node_count_u32 = u32::try_from(
        noble_store_core::ouroboros_store::OUROBOROS_STORE_TCB_NODE_COUNT,
    )
    .map_err(|_| {
        crate::error::Failure::new(
            E_EXECD_OUROBOROS_MANIFEST_ROOT_INVALID,
            "OUROBOROS_STORE_TCB_NODE_COUNT overflowed u32",
        )
    })?;
    let manifest_root_witness =
        noble_pcc_core::ouroboros_binding_core::verify_ouroboros_manifest_merkle_root(
            expected_node_count_u32,
            node_count_u32,
            expected_node_count_u32,
            *ouroboros_receipt.dag_root_merkle_blake3(),
            ouroboros_receipt.manifest_root_witness().root_merkle_blake3(),
            ouroboros_receipt.self_admitted()
                && ouroboros_receipt.manifest_root_witness().all_nodes_admitted(),
        )
        .map_err(|err| {
            crate::error::Failure::new(
                E_EXECD_OUROBOROS_MANIFEST_ROOT_INVALID,
                format!("Verus verify_ouroboros_manifest_merkle_root rejected receipt: {err:?}"),
            )
        })?;
    if &manifest_root_witness != ouroboros_receipt.manifest_root_witness() {
        return Err(crate::error::Failure::new(
            E_EXECD_OUROBOROS_MANIFEST_ROOT_INVALID,
            "recomputed Verus OuroborosManifestRootWitness disagreed with OuroborosFixedPointReceipt",
        ));
    }

    let multi_isa_witness =
        noble_pcc_core::ouroboros_binding_core::verify_ouroboros_multi_isa_parity(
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
            crate::error::Failure::new(
                E_EXECD_OUROBOROS_MULTI_ISA_INVALID,
                format!("Verus verify_ouroboros_multi_isa_parity rejected 3-ISA slices: {err:?}"),
            )
        })?;
    if !noble_verify_core::pqc_lms::ct_root_eq(
        &multi_isa_witness.spec_id(),
        &ouroboros_receipt.multi_isa_witness().spec_id(),
    ) {
        return Err(crate::error::Failure::new(
            E_EXECD_OUROBOROS_MULTI_ISA_INVALID,
            "Verus OuroborosMultiIsaWitness spec_id disagreed with OuroborosFixedPointReceipt",
        ));
    }

    let (admission, payload) = verify_npkg_v3_bytes_for_daemon(npkg_bytes, auth, policy)?;
    if admission.verus_genesis_witness_count() < 1 {
        return Err(crate::error::Failure::new(
            E_EXECD_VERUS_GENESIS_WITNESS_MISSING,
            "Ouroboros-anchored daemon admission requires >= 1 Verus GenesisCodeBoundWitness",
        ));
    }
    Ok((
        OuroborosAnchoredDaemonAdmission {
            admission,
            fixed_point_witness,
            dag_chain_witness,
            manifest_root_witness,
            multi_isa_witness,
            anchor_blake3: *ouroboros_receipt.anchor_blake3(),
            dag_root_merkle_blake3: *ouroboros_receipt.dag_root_merkle_blake3(),
            fixed_point_receipt_blake3: *ouroboros_receipt.receipt_blake3(),
        },
        payload,
    ))
}

/// Production `.npkg` v3 daemon admission with UNCONDITIONAL `#![no_std]` `NoStdLeanKernel`
/// CIC replay of 100% of embedded per-symbol `NLD1` proof deltas before any RX mapping
/// (`r[NPKGV3-LOADER-01]`, `r[RELDEF-KEYS-01]`).
///
/// Rejects legacy unreplayed v1/v2 containers (`E_NPKG_LEGACY_UNREPLAYED_RETIRED`),
/// dev CI keys in production custody (`E_RELEASE_DEV_KEY_FORBIDDEN`), missing Verus
/// `GenesisCodeBoundWitness`es (`E_EXECD_VERUS_GENESIS_WITNESS_MISSING`), and compromised-key
/// forgeries fail-closed before minting [`VerifiedAdmission`]. A validly signed forgery is
/// caught because `policy` is an `NpkgV3AdmissionPolicy`, whose statements and code bindings are
/// required fields: each theorem must be about the symbol's exact bytes under the
/// consumer-pinned meaning closure (audit C1/C2). [`VerifiedAdmission`] is built only from the
/// resulting `NpkgV3Admitted`.
pub fn verify_npkg_v3_bytes_for_daemon<'a>(
    npkg_bytes: &'a [u8],
    auth: &noble_verify_core::npkg_v3_core::NpkgV3Auth<'_>,
    policy: &noble_verify_core::npkg_v3_core::NpkgV3AdmissionPolicy<'_>,
) -> Result<(VerifiedAdmission, &'a [u8]), crate::error::Failure> {
    let admitted =
        noble_verify_core::npkg_v3_core::verify_npkg_v3_and_admit(npkg_bytes, auth, policy)
            .map_err(|e| crate::error::Failure::new(e.code, e.message))?;
    if admitted.verus_genesis_witness_count() < 1 {
        return Err(crate::error::Failure::new(
            E_EXECD_VERUS_GENESIS_WITNESS_MISSING,
            "npkg v3 daemon admission requires >= 1 Verus GenesisCodeBoundWitness",
        ));
    }
    let admission = build_v3_daemon_admission(npkg_bytes, &admitted, false)?;
    Ok((admission, admitted.view().structure().payload_slice()))
}

/// Hosted daemon `.npkg` v3 admission requiring BOTH `#![no_std]` `NoStdLeanKernel` code-bound
/// admission AND live pinned Aeneas-verified `con-ron --verified --jobs=1` backstop replay of
/// EVERY embedded symbol proof delta before minting [`VerifiedAdmission`].
#[cfg(feature = "posix-host")]
pub fn verify_npkg_v3_bytes_for_daemon_with_con_ron<'a>(
    npkg_bytes: &'a [u8],
    auth: &noble_verify_core::npkg_v3_core::NpkgV3Auth<'_>,
    policy: &noble_verify_core::npkg_v3_core::NpkgV3AdmissionPolicy<'_>,
    base_ndjson: &[u8],
    con_ron_bin_override: Option<&std::path::Path>,
    timeout_ms: u64,
) -> Result<(VerifiedAdmission, &'a [u8]), crate::error::Failure> {
    let con_ron_override_str = match con_ron_bin_override {
        Some(p) => Some(p.to_str().ok_or_else(|| {
            crate::error::Failure::new("E_WITNESS_UNPINNED_KERNEL", "non-utf8 con-ron path")
        })?),
        None => None,
    };
    let io = noble_os_port::StdHostIoPort::new();
    let con_ron_admitted = noble_witness_check::con_ron_backstop::verify_npkg_v3_with_con_ron_backstop(
        &io,
        npkg_bytes,
        auth,
        policy,
        base_ndjson,
        con_ron_override_str,
        timeout_ms,
    )
    .map_err(|e| crate::error::Failure::new(e.code, e.message))?;
    let admitted = con_ron_admitted.into_admitted();
    let payload = admitted.view().structure().payload_slice();
    let admission = build_v3_daemon_admission(npkg_bytes, &admitted, true)?;
    Ok((admission, payload))
}

fn build_v3_daemon_admission(
    npkg_bytes: &[u8],
    admitted: &noble_verify_core::npkg_v3_core::NpkgV3Admitted<'_>,
    con_ron_verified: bool,
) -> Result<VerifiedAdmission, crate::error::Failure> {
    let s = admitted.view().structure();
    let verus_genesis_witness_count = admitted.verus_genesis_witness_count();
    if verus_genesis_witness_count < 1
        || verus_genesis_witness_count != s.symbols().len()
        || !admitted.verus_genesis_witnesses().iter().all(|w| {
            w.single_container_npkg_v3()
                && w.thm_references_code_def()
                && w.dev_key_rejected()
                && w.code_len() > 0
        })
    {
        return Err(crate::error::Failure::new(
            E_EXECD_VERUS_GENESIS_WITNESS_MISSING,
            format!(
                "npkg v3 daemon admission requires valid Verus GenesisCodeBoundWitnesses for all {} symbol(s) (got {verus_genesis_witness_count})",
                s.symbols().len()
            ),
        ));
    }
    let payload = s.payload_slice();
    let executable_entry_vaddr = if payload.starts_with(&noble_pcc_core::elf64_loader::ELF_MAGIC) {
        let target_isa = match s
            .symbols()
            .first()
            .and_then(|sym| noble_verify_core::npkg_core::NpkgCoreIsaProfile::parse_strict(sym.isa()))
        {
            Some(
                noble_verify_core::npkg_core::NpkgCoreIsaProfile::X86_64Baseline
                | noble_verify_core::npkg_core::NpkgCoreIsaProfile::X86_64Avx2
                | noble_verify_core::npkg_core::NpkgCoreIsaProfile::X86_64Avx512Vl,
            ) => noble_pcc_core::elf64_loader::TargetIsa::X86_64,
            Some(noble_verify_core::npkg_core::NpkgCoreIsaProfile::Aarch64Neon) => {
                noble_pcc_core::elf64_loader::TargetIsa::Aarch64
            }
            Some(noble_verify_core::npkg_core::NpkgCoreIsaProfile::Riscv64) => {
                noble_pcc_core::elf64_loader::TargetIsa::Riscv64
            }
            Some(noble_verify_core::npkg_core::NpkgCoreIsaProfile::Wasm32) | None => {
                return Err(crate::error::Failure::new(
                    crate::error::E_PAYLOAD_SLICE,
                    "ELF64 payload is invalid for non-ELF ISA profile",
                ));
            }
        };
        inspect_executable_entry_for_isa(payload, target_isa)?
    } else {
        None
    };

    let mut symbols = Vec::with_capacity(s.symbols().len());
    for (sym, entry) in s.symbols().iter().zip(s.proof_entries().iter()) {
        symbols.push(crate::rpc::protocol::SymbolWireEntry {
            name: sym.name().to_string(),
            offset: sym.exec_offset(),
            size: sym.size_bytes(),
            stack_bound: sym.stack_bound_bytes(),
            isa: sym.isa().to_string(),
            vaddr: u64::from(sym.exec_offset()),
            slice_blake3: noble_verify_core::encode_hex(entry.artifact_blake3()),
        });
    }
    let symtab_json = serde_json::to_string(&symbols).map_err(|e| {
        crate::error::Failure::new(
            crate::error::E_PROTOCOL,
            format!("failed serializing v3 symtab: {e}"),
        )
    })?;
    let npkg_blake3 = *blake3::hash(npkg_bytes).as_bytes();
    let npkg_blake3_hex = blake3::Hash::from_bytes(npkg_blake3).to_hex().to_string();
    Ok(VerifiedAdmission {
        npkg_blake3,
        npkg_blake3_hex,
        header_blake3_hex: noble_verify_core::encode_hex(s.header_blake3()),
        spec_id_hex: noble_verify_core::encode_hex(s.spec_id()),
        contract_id_hex: noble_verify_core::encode_hex(s.contract_id()),
        abi_id_hex: noble_verify_core::encode_hex(s.abi_id()),
        artifact_blake3_hex: noble_verify_core::encode_hex(s.artifact_blake3()),
        exec_text_off: s.exec_text_off(),
        exec_text_len: s.exec_text_len(),
        exec_text_blake3_hex: noble_verify_core::encode_hex(s.exec_text_blake3()),
        executable_entry_vaddr,
        is_live_replayed: true,
        is_independent_kernel_verified: con_ron_verified || admitted.view().independent_kernel_verified(),
        verus_genesis_witness_count,
        symbols,
        symtab_json,
    })
}
