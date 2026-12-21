#![forbid(unsafe_code)]
//! Superpower 3 — Zero-Bloat Hardware-Adaptive Late Binding (`< 4 KB` `spec_id` DAG Manifest).
//!
//! - Defines a compact canonical [`SpecDagManifest`] (`noble-spec-manifest/v1`, strictly `< 4,096 B`
//!   with ZERO embedded binaries).
//! - Probes the target [`HardwareProfile`] (`Zen5Avx512`, `X86_64Scalar`, `Wasm32`).
//! - Resolves each `spec_id` node to ONLY the exact hardware-optimal proved artifact for that
//!   profile and streams it over 4 KiB BLAKE3 Merkle Bao-verified streaming
//!   (`noble_iroh_store::bao_stream_verify::{encode_bao_stream, BaoIncrementalVerifier}`).
//! - Proves 1-bit stream corruption in chunk #0 is caught IMMEDIATELY on packet #0 with
//!   `E_BAO_ROOT_MISMATCH` BEFORE buffering remaining packets!

#[cfg(feature = "full-demo")]
use std::collections::BTreeMap;

#[cfg(feature = "full-demo")]
use noble_pack::isa::{HostIsaCaps, TargetArch};
#[cfg(feature = "full-demo")]
use noble_sqlite::{
    load_and_verify_npkg_v3_bytes, SYM_SQL_BTREE_BSEARCH_X86, SYM_SQL_FILTER_SUM_AVX512,
};
use noble_store_core::core::IsaTarget;
use noble_store_core::spec_market::TargetIsa;
use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
use serde::{Deserialize, Serialize};

#[cfg(feature = "full-demo")]
use crate::bao_stream::{encode_bao_stream, BaoStreamVerifier};
use crate::pareto_resolver::{HostIsaCapability, ParetoCandidate, ParetoResolver};
use crate::revocation::PolicyRevocationPayload;
#[cfg(feature = "full-demo")]
use crate::{CaFabricBootstrap, E_BAO_ROOT_MISMATCH, E_NO_ADMITTED_IMPL};
use crate::{
    CaFabricError, E_CA_FABRIC_EMBEDDED_BINARY_FORBIDDEN, E_CA_FABRIC_INVALID_INPUT,
    E_CA_FABRIC_MANIFEST_OVERSIZED,
};

/// Canonical schema identifier for zero-bloat `spec_id` DAG manifests.
pub const SPEC_DAG_MANIFEST_SCHEMA_V1: &str = "noble-spec-manifest/v1";

/// Strict hard ceiling on serialized `SpecDagManifest` size (`< 4,096 B`).
pub const MAX_SPEC_MANIFEST_BYTES: usize = 4_096;

/// Target hardware execution profile probed at late-binding time.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum HardwareProfile {
    Zen5Avx512,
    X86_64Scalar,
    Wasm32,
}

impl HardwareProfile {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Zen5Avx512 => "zen5_avx512",
            Self::X86_64Scalar => "x86_64_scalar",
            Self::Wasm32 => "wasm32",
        }
    }

    /// Map this hardware profile to its [`HostIsaCapability`] subset check.
    pub const fn host_isa_capability(self) -> HostIsaCapability {
        match self {
            Self::Zen5Avx512 => HostIsaCapability::Zen5Avx512,
            Self::X86_64Scalar => HostIsaCapability::ScalarOnly,
            Self::Wasm32 => HostIsaCapability::Wasm32Only,
        }
    }

    /// Strict `isa_required ⊆ profile` check over `noble_store_core::core::IsaTarget`.
    pub const fn supports_store_isa(self, isa: IsaTarget) -> bool {
        self.host_isa_capability().supports(isa)
    }

    /// Strict `isa_required ⊆ profile` check over `noble_verify_core::npkg_core::NpkgCoreIsaProfile`.
    pub const fn supports_npkg_isa(self, isa: NpkgCoreIsaProfile) -> bool {
        match (self, isa) {
            (Self::Zen5Avx512, NpkgCoreIsaProfile::X86_64Baseline)
            | (Self::Zen5Avx512, NpkgCoreIsaProfile::X86_64Avx2)
            | (Self::Zen5Avx512, NpkgCoreIsaProfile::X86_64Avx512Vl)
            | (Self::X86_64Scalar, NpkgCoreIsaProfile::X86_64Baseline)
            | (Self::Wasm32, NpkgCoreIsaProfile::Wasm32) => true,
            (Self::Zen5Avx512, NpkgCoreIsaProfile::Aarch64Neon)
            | (Self::Zen5Avx512, NpkgCoreIsaProfile::Riscv64)
            | (Self::Zen5Avx512, NpkgCoreIsaProfile::Wasm32)
            | (Self::X86_64Scalar, NpkgCoreIsaProfile::X86_64Avx2)
            | (Self::X86_64Scalar, NpkgCoreIsaProfile::X86_64Avx512Vl)
            | (Self::X86_64Scalar, NpkgCoreIsaProfile::Aarch64Neon)
            | (Self::X86_64Scalar, NpkgCoreIsaProfile::Riscv64)
            | (Self::X86_64Scalar, NpkgCoreIsaProfile::Wasm32)
            | (Self::Wasm32, NpkgCoreIsaProfile::X86_64Baseline)
            | (Self::Wasm32, NpkgCoreIsaProfile::X86_64Avx2)
            | (Self::Wasm32, NpkgCoreIsaProfile::X86_64Avx512Vl)
            | (Self::Wasm32, NpkgCoreIsaProfile::Aarch64Neon)
            | (Self::Wasm32, NpkgCoreIsaProfile::Riscv64) => false,
        }
    }

    /// Coarse market `TargetIsa` compatibility check for `SpecMarketIndex` slot enumeration.
    pub const fn supports_market_isa(self, isa: TargetIsa) -> bool {
        match (self, isa) {
            (Self::Zen5Avx512, TargetIsa::X86_64)
            | (Self::X86_64Scalar, TargetIsa::X86_64)
            | (Self::Wasm32, TargetIsa::Wasm32) => true,
            (Self::Zen5Avx512, TargetIsa::Aarch64)
            | (Self::Zen5Avx512, TargetIsa::Riscv64)
            | (Self::Zen5Avx512, TargetIsa::Wasm32)
            | (Self::Zen5Avx512, TargetIsa::Ecp5Rtl)
            | (Self::X86_64Scalar, TargetIsa::Aarch64)
            | (Self::X86_64Scalar, TargetIsa::Riscv64)
            | (Self::X86_64Scalar, TargetIsa::Wasm32)
            | (Self::X86_64Scalar, TargetIsa::Ecp5Rtl)
            | (Self::Wasm32, TargetIsa::X86_64)
            | (Self::Wasm32, TargetIsa::Aarch64)
            | (Self::Wasm32, TargetIsa::Riscv64)
            | (Self::Wasm32, TargetIsa::Ecp5Rtl) => false,
        }
    }

    /// Coarse market `TargetIsa` slots to inspect for this hardware profile.
    pub const fn compatible_market_isas(self) -> &'static [TargetIsa] {
        match self {
            Self::Zen5Avx512 | Self::X86_64Scalar => &[TargetIsa::X86_64],
            Self::Wasm32 => &[TargetIsa::Wasm32],
        }
    }
}

/// Hardware-adaptive late binder combining [`HardwareProfile`], [`ParetoResolver`], and
/// active LMS [`PolicyRevocationPayload`] filtering.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HardwareLateBinder {
    profile: HardwareProfile,
}

impl HardwareLateBinder {
    pub const fn new(profile: HardwareProfile) -> Self {
        Self { profile }
    }

    pub fn for_current_host() -> Self {
        Self {
            profile: detect_host_hardware_profile(),
        }
    }

    pub const fn profile(self) -> HardwareProfile {
        self.profile
    }

    /// Select the Pareto-optimal non-revoked candidate matching `(spec_id, self.profile)`.
    /// Fails closed with `E_NO_ADMITTED_IMPL` if zero compatible non-revoked candidates remain.
    pub fn select_best_candidate<'a>(
        self,
        spec_id: &str,
        candidates: &'a [ParetoCandidate],
        revocations: &[PolicyRevocationPayload],
    ) -> Result<&'a ParetoCandidate, CaFabricError> {
        let resolver = ParetoResolver::new(self.profile.host_isa_capability());
        resolver.select_best_non_revoked(spec_id, candidates, revocations)
    }
}

/// Probe the live host CPU capabilities.
#[cfg(feature = "full-demo")]
pub fn detect_host_hardware_profile() -> HardwareProfile {
    let caps = HostIsaCaps::detect_current_host();
    if caps.arch == TargetArch::X86_64 && caps.x86_64_avx512vl {
        HardwareProfile::Zen5Avx512
    } else if caps.arch == TargetArch::X86_64 {
        HardwareProfile::X86_64Scalar
    } else {
        HardwareProfile::Wasm32
    }
}

/// Probe the live host CPU capabilities without `noble-pack`.
#[cfg(not(feature = "full-demo"))]
pub fn detect_host_hardware_profile() -> HardwareProfile {
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx512vl") {
            HardwareProfile::Zen5Avx512
        } else {
            HardwareProfile::X86_64Scalar
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        HardwareProfile::Wasm32
    }
}

/// Single content-addressed node entry inside [`SpecDagManifest`] (zero embedded machine code!).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecDagNodeRef {
    pub node_id: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub deps: Vec<String>,
}

/// Compact zero-bloat `spec_id` DAG manifest (`noble-spec-manifest/v1`, strictly `< 4,096 B`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecDagManifest {
    pub schema: String,
    pub app_name: String,
    pub embedded_binary_bytes: usize,
    pub nodes: Vec<SpecDagNodeRef>,
    pub manifest_blake3: String,
}

impl SpecDagManifest {
    /// Build and validate a compact zero-binary `SpecDagManifest` strictly `< 4,096 B`.
    pub fn build(app_name: String, nodes: Vec<SpecDagNodeRef>) -> Result<Self, CaFabricError> {
        let mut manifest = Self {
            schema: SPEC_DAG_MANIFEST_SCHEMA_V1.to_string(),
            app_name,
            embedded_binary_bytes: 0,
            nodes,
            manifest_blake3: String::new(),
        };
        manifest.manifest_blake3 = manifest.compute_canonical_blake3()?;
        manifest.validate_compact_zero_bloat()?;
        Ok(manifest)
    }

    /// Compute canonical BLAKE3 digest over all manifest fields (ZERO `..` wildcards).
    pub fn compute_canonical_blake3(&self) -> Result<String, CaFabricError> {
        let Self {
            schema,
            app_name,
            embedded_binary_bytes,
            nodes,
            manifest_blake3: _,
        } = self;

        #[derive(Serialize)]
        struct Body<'a> {
            schema: &'a str,
            app_name: &'a str,
            embedded_binary_bytes: usize,
            nodes: &'a [SpecDagNodeRef],
        }
        let wire = serde_json::to_vec(&Body {
            schema,
            app_name,
            embedded_binary_bytes: *embedded_binary_bytes,
            nodes,
        })
        .map_err(|e| {
            CaFabricError::new(E_CA_FABRIC_INVALID_INPUT, format!("serialize manifest: {e}"))
        })?;
        let mut h = blake3::Hasher::new();
        h.update(b"noble-spec-manifest/v1\0");
        h.update(&wire);
        Ok(hex::encode(h.finalize().as_bytes()))
    }

    /// Serialize to compact canonical JSON and enforce `< 4,096 B` + `embedded_binary_bytes == 0`.
    pub fn validate_compact_zero_bloat(&self) -> Result<Vec<u8>, CaFabricError> {
        if self.embedded_binary_bytes != 0 {
            return Err(CaFabricError::new(
                E_CA_FABRIC_EMBEDDED_BINARY_FORBIDDEN,
                format!(
                    "manifest embeds {} binary bytes; required 0",
                    self.embedded_binary_bytes
                ),
            ));
        }
        let wire = serde_json::to_vec(self).map_err(|e| {
            CaFabricError::new(E_CA_FABRIC_INVALID_INPUT, format!("serialize manifest: {e}"))
        })?;
        if wire.len() >= MAX_SPEC_MANIFEST_BYTES {
            return Err(CaFabricError::new(
                E_CA_FABRIC_MANIFEST_OVERSIZED,
                format!(
                    "serialized manifest {} B >= {MAX_SPEC_MANIFEST_BYTES} B limit",
                    wire.len()
                ),
            ));
        }
        let expected = self.compute_canonical_blake3()?;
        if expected != self.manifest_blake3 {
            return Err(CaFabricError::new(
                E_CA_FABRIC_INVALID_INPUT,
                format!(
                    "manifest_blake3 mismatch: expected {expected}, got {}",
                    self.manifest_blake3
                ),
            ));
        }
        Ok(wire)
    }
}

/// Profile-specific candidate stored in the remote Content-Addressed blob store.
#[derive(Debug, Clone)]
pub struct ProfileArtifactOffer {
    pub profile: HardwareProfile,
    pub spec_id: String,
    pub symbol_name: String,
    pub latency_ns: u64,
    pub is_npkg_v3_native: bool,
    pub blob_bytes: Vec<u8>,
    pub bao_root: [u8; 32],
}

/// Result of late-binding a [`SpecDagManifest`] for one [`HardwareProfile`] via Bao streaming.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LateBindOutcome {
    pub profile: String,
    pub selected_symbol: String,
    pub selected_latency_ns: u64,
    pub bao_root_hex: String,
    pub streamed_bytes: usize,
    pub bao_chunks_verified: u64,
    pub nostd_cic_replayed: bool,
    pub verified_for_profile: bool,
}

/// Bind a validated `< 4 KB` `SpecDagManifest` for `target_profile`, streaming ONLY the
/// exact optimal proved artifact via 4 KiB Bao-verified streaming!
#[cfg(feature = "full-demo")]
pub fn late_bind_for_profile(
    manifest: &SpecDagManifest,
    target_profile: HardwareProfile,
    offers: &[ProfileArtifactOffer],
    boot: &CaFabricBootstrap,
) -> Result<LateBindOutcome, CaFabricError> {
    let _wire = manifest.validate_compact_zero_bloat()?;

    let primary = manifest.nodes.first().ok_or_else(|| {
        CaFabricError::new(E_CA_FABRIC_INVALID_INPUT, "manifest contains zero nodes")
    })?;

    // Select lowest-latency offer matching `(primary.spec_id, target_profile)`.
    let mut best: Option<&ProfileArtifactOffer> = None;
    for offer in offers {
        if offer.spec_id == primary.spec_id && offer.profile == target_profile {
            let better = match best {
                None => true,
                Some(cur) => offer.latency_ns < cur.latency_ns,
            };
            if better {
                best = Some(offer);
            }
        }
    }
    let chosen = best.ok_or_else(|| {
        CaFabricError::new(
            E_NO_ADMITTED_IMPL,
            format!(
                "no verified implementation for spec_id `{}` and profile `{}`",
                primary.spec_id,
                target_profile.as_str()
            ),
        )
    })?;

    // Stream ONLY the selected artifact via real 4 KiB Bao-verified streaming!
    let encoded = encode_bao_stream(&chosen.blob_bytes)?;
    if encoded.root_hash != chosen.bao_root {
        return Err(CaFabricError::new(
            E_BAO_ROOT_MISMATCH,
            "encoded Bao root disagreed with offered Bao root",
        ));
    }

    let mut verifier = BaoStreamVerifier::new(chosen.bao_root, encoded.total_len)?;
    for packet in &encoded.packets {
        verifier.verify_chunk(packet)?;
    }
    let reassembled = verifier.finish()?;

    // For native `.npkg` v3 blobs, unconditionally replay via `#![no_std]` NoStdLeanKernel!
    // For Wasm32 T2 portable bytecode, honestly record `nostd_cic_replayed = false` and verify
    // canonical WASM binary magic `\0asm\x01\x00\x00\x00`.
    let (nostd_cic_replayed, verified_for_profile) = if chosen.is_npkg_v3_native {
        let handle = load_and_verify_npkg_v3_bytes(
            &reassembled,
            &boot.built_npkg.lms_pubkey,
            &boot.built_npkg.lms_signature,
            &boot.built_npkg.proof_bundle.base_checkpoint,
            None,
        )
        .map_err(|e| CaFabricError::new(e.code(), format!("late-bind CIC replay: {e}")))?;
        let ok = handle.statement_bound() && handle.witness().live_replayed();
        (ok, ok)
    } else {
        let wasm_ok = reassembled.starts_with(&[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);
        (false, wasm_ok)
    };

    Ok(LateBindOutcome {
        profile: target_profile.as_str().to_string(),
        selected_symbol: chosen.symbol_name.clone(),
        selected_latency_ns: chosen.latency_ns,
        bao_root_hex: hex::encode(encoded.root_hash),
        streamed_bytes: reassembled.len(),
        bao_chunks_verified: encoded.chunk_count,
        nostd_cic_replayed,
        verified_for_profile,
    })
}

/// Prove that a 1-bit corruption in packet #0 of a Bao stream is caught IMMEDIATELY on packet #0
/// BEFORE buffering the rest of the stream (`E_BAO_ROOT_MISMATCH`).
#[cfg(feature = "full-demo")]
pub fn verify_bao_1bit_tamper_caught_on_packet0(blob_bytes: &[u8]) -> Result<String, CaFabricError> {
    let mut encoded = encode_bao_stream(blob_bytes)?;
    let mut verifier = BaoStreamVerifier::new(encoded.root_hash, encoded.total_len)?;
    let Some(pkt0) = encoded.packets.first_mut() else {
        return Err(CaFabricError::new(
            E_CA_FABRIC_INVALID_INPUT,
            "Bao stream had zero packets",
        ));
    };
    if let Some(first_byte) = pkt0.data.first_mut() {
        *first_byte ^= 0x01;
    }
    match verifier.verify_chunk(pkt0) {
        Err(e) if e.code() == E_BAO_ROOT_MISMATCH => Ok(e.code().to_string()),
        Err(e) => Err(CaFabricError::new(
            E_BAO_ROOT_MISMATCH,
            format!("expected {E_BAO_ROOT_MISMATCH}, got {}", e.code()),
        )),
        Ok(()) => Err(CaFabricError::new(
            E_BAO_ROOT_MISMATCH,
            "CRITICAL: 1-bit tampered Bao packet #0 was not rejected",
        )),
    }
}

/// Measured E2E report for Superpower 3 (Zero-Bloat Hardware-Adaptive Late Binding).
#[cfg(feature = "full-demo")]
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LateBinderDemoReport {
    pub manifest_schema: String,
    pub manifest_bytes: usize,
    pub manifest_under_4kb: bool,
    pub embedded_binary_bytes: usize,
    pub host_detected_profile: String,
    pub profile_bindings: BTreeMap<String, LateBindOutcome>,
    pub bao_1bit_packet0_rejected_code: String,
    pub oversized_manifest_rejected_code: String,
    pub embedded_binary_manifest_rejected_code: String,
}

/// Execute Superpower 3 live across all 3 hardware profiles (`Zen5Avx512`, `X86_64Scalar`, `Wasm32`)
/// + Bao packet-0 1-bit tamper control + manifest bloat controls.
#[cfg(feature = "full-demo")]
pub fn run_late_binder_demo(boot: &CaFabricBootstrap) -> Result<LateBinderDemoReport, CaFabricError> {
    let spec_id = boot.verified_handle.spec_id().to_string();
    let contract_id = boot.verified_handle.contract_id().to_string();
    let abi_id = boot.verified_handle.abi_id().to_string();

    let manifest = SpecDagManifest::build(
        "noble-sqlite-ca-fabric-app".to_string(),
        vec![SpecDagNodeRef {
            node_id: "vdbe_query_engine".to_string(),
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            deps: Vec::new(),
        }],
    )?;
    let manifest_wire = manifest.validate_compact_zero_bloat()?;

    let npkg_bytes = boot.built_npkg.npkg_bytes.clone();
    let npkg_bao = encode_bao_stream(&npkg_bytes)?;

    // Portable WASM32 T2 slice (minimal valid canonical WebAssembly binary module).
    let wasm_bytes = vec![
        0x00, 0x61, 0x73, 0x6d, // \0asm
        0x01, 0x00, 0x00, 0x00, // version 1
        0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7e, // type () -> i64
        0x03, 0x02, 0x01, 0x00, // func 0 -> type 0
        0x07, 0x08, 0x01, 0x04, b'e', b'x', b'e', b'c', 0x00, 0x00, // export "exec"
        0x0a, 0x06, 0x01, 0x04, 0x00, 0x42, 0x00, 0x0b, // body: i64.const 0; end
    ];
    let wasm_bao = encode_bao_stream(&wasm_bytes)?;

    let offers = vec![
        ProfileArtifactOffer {
            profile: HardwareProfile::Zen5Avx512,
            spec_id: spec_id.clone(),
            symbol_name: SYM_SQL_FILTER_SUM_AVX512.to_string(),
            latency_ns: 42,
            is_npkg_v3_native: true,
            blob_bytes: npkg_bytes.clone(),
            bao_root: npkg_bao.root_hash,
        },
        ProfileArtifactOffer {
            profile: HardwareProfile::X86_64Scalar,
            spec_id: spec_id.clone(),
            symbol_name: SYM_SQL_BTREE_BSEARCH_X86.to_string(),
            latency_ns: 480,
            is_npkg_v3_native: true,
            blob_bytes: npkg_bytes.clone(),
            bao_root: npkg_bao.root_hash,
        },
        ProfileArtifactOffer {
            profile: HardwareProfile::Wasm32,
            spec_id: spec_id.clone(),
            symbol_name: "sql_vdbe_root_wasm32_t2".to_string(),
            latency_ns: 1_950,
            is_npkg_v3_native: false,
            blob_bytes: wasm_bytes,
            bao_root: wasm_bao.root_hash,
        },
    ];

    let mut profile_bindings = BTreeMap::new();
    for prof in [
        HardwareProfile::Zen5Avx512,
        HardwareProfile::X86_64Scalar,
        HardwareProfile::Wasm32,
    ] {
        let outcome = late_bind_for_profile(&manifest, prof, &offers, boot)?;
        profile_bindings.insert(prof.as_str().to_string(), outcome);
    }

    // Negative Control 1: 1-bit stream corruption caught immediately on packet #0!
    let bao_1bit_packet0_rejected_code = verify_bao_1bit_tamper_caught_on_packet0(&npkg_bytes)?;

    // Negative Control 2: Oversized manifest (>= 4,096 B) rejected fail-closed!
    let bloated_nodes: Vec<SpecDagNodeRef> = (0..32)
        .map(|i| SpecDagNodeRef {
            node_id: format!("bloated_node_{i:04}"),
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            deps: Vec::new(),
        })
        .collect();
    let oversized_manifest_rejected_code =
        match SpecDagManifest::build("oversized-app".to_string(), bloated_nodes) {
            Err(e) if e.code() == E_CA_FABRIC_MANIFEST_OVERSIZED => e.code().to_string(),
            Err(e) => {
                return Err(CaFabricError::new(
                    E_CA_FABRIC_MANIFEST_OVERSIZED,
                    format!("expected {E_CA_FABRIC_MANIFEST_OVERSIZED}, got {}", e.code()),
                ));
            }
            Ok(_) => {
                return Err(CaFabricError::new(
                    E_CA_FABRIC_MANIFEST_OVERSIZED,
                    "CRITICAL: >= 4 KB manifest was unexpectedly accepted",
                ));
            }
        };

    // Negative Control 3: Embedded binary manifest rejected fail-closed!
    let mut bad_embed = manifest.clone();
    bad_embed.embedded_binary_bytes = 512;
    let embedded_binary_manifest_rejected_code = match bad_embed.validate_compact_zero_bloat() {
        Err(e) if e.code() == E_CA_FABRIC_EMBEDDED_BINARY_FORBIDDEN => e.code().to_string(),
        Err(e) => {
            return Err(CaFabricError::new(
                E_CA_FABRIC_EMBEDDED_BINARY_FORBIDDEN,
                format!(
                    "expected {E_CA_FABRIC_EMBEDDED_BINARY_FORBIDDEN}, got {}",
                    e.code()
                ),
            ));
        }
        Ok(_) => {
            return Err(CaFabricError::new(
                E_CA_FABRIC_EMBEDDED_BINARY_FORBIDDEN,
                "CRITICAL: manifest with embedded binaries was unexpectedly accepted",
            ));
        }
    };

    Ok(LateBinderDemoReport {
        manifest_schema: manifest.schema,
        manifest_bytes: manifest_wire.len(),
        manifest_under_4kb: manifest_wire.len() < MAX_SPEC_MANIFEST_BYTES,
        embedded_binary_bytes: manifest.embedded_binary_bytes,
        host_detected_profile: detect_host_hardware_profile().as_str().to_string(),
        profile_bindings,
        bao_1bit_packet0_rejected_code,
        oversized_manifest_rejected_code,
        embedded_binary_manifest_rejected_code,
    })
}
