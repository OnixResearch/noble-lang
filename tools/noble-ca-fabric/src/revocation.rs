#![forbid(unsafe_code)]
//! Superpower 5 — Instant Self-Healing Supply-Chain & CPU-Erratum Failover.
//!
//! - Broadcasts authenticated NIST SP 800-208 LMS-signed [`SignedPolicyRevocation`] messages
//!   over a real 2-node Iroh QUIC transport (`ALPN = "noble-ca-revocation/v1"`).
//! - Rejects forged, unsigned, wrong-key, or 1-bit tampered revocations fail-closed with
//!   `E_REVOCATION_SIG_INVALID` without perturbing the active policy or live slot.
//! - Immediately disqualifies affected `impl_cert`s (by banned ISA such as `AVX512`, or
//!   quarantined `target_sem_id` / `checker_id`) and auto-fails-over in `< 1 ms` to the
//!   next-best proved `impl_cert` for the exact same `spec_id` (`avx512 -> scalar`, `0` dropped calls).
//! - Fails closed with `E_NO_ADMITTED_IMPL` when ALL implementations for a `spec_id` are revoked.

use std::sync::atomic::{AtomicU64, Ordering};
#[cfg(feature = "full-demo")]
use std::sync::{Arc, Mutex};
#[cfg(feature = "full-demo")]
use std::time::Duration;
use std::time::Instant;

#[cfg(feature = "full-demo")]
use iroh::endpoint::presets;
#[cfg(feature = "full-demo")]
use iroh::{Endpoint, EndpointAddr};
#[cfg(feature = "full-demo")]
use noble_sqlite::{
    SqliteLmsSigner, SYM_SQL_BTREE_BSEARCH_X86, SYM_SQL_FILTER_SUM_AVX512,
    SQL_VDBE_ROOT_PEAK_STACK_BYTES,
};
#[cfg(feature = "full-demo")]
use noble_store_core::core::IsaTarget;
use noble_verify_core::pqc_lms::{
    ct_root_eq, verify_lms_signature, LmsPublicKey, LmsSignature,
};
use serde::{Deserialize, Serialize};

#[cfg(feature = "full-demo")]
use crate::{CaFabricBootstrap, E_CA_FABRIC_QUIC};
use crate::{
    CaFabricError, E_CA_FABRIC_INVALID_INPUT, E_NO_ADMITTED_IMPL, E_REVOCATION_SIG_INVALID,
};

/// ALPN for authenticated LMS policy revocation broadcasts over Iroh QUIC.
pub const NOBLE_CA_REVOCATION_ALPN: &[u8] = b"noble-ca-revocation/v1";

/// Domain separator for SP 800-208 LMS signing of policy revocations.
pub const REVOCATION_SIGNING_DOMAIN: &[u8] = b"noble-ca-revocation/v1\0";

/// Maximum accepted revocation wire message bytes over QUIC (64 KiB).
pub const MAX_REVOCATION_WIRE_BYTES: usize = 64 * 1024;

/// Hard upper bound on active revocations retained per [`RevocationFailoverTable`].
pub const MAX_ACTIVE_REVOCATIONS: usize = 1_024;

/// Sealed revocation payload minted SOLELY by [`SignedPolicyRevocation::verify_against_sealed`]
/// after SP 800-208 LMS verification against the pinned revocation authority public key.
/// Private fields, ZERO `Deserialize`, ZERO `Default`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedPolicyRevocation {
    payload: PolicyRevocationPayload,
}

impl VerifiedPolicyRevocation {
    pub const fn payload(&self) -> &PolicyRevocationPayload {
        &self.payload
    }

    pub fn into_payload(self) -> PolicyRevocationPayload {
        self.payload
    }
}

/// Unsigned canonical payload of a supply-chain or CPU-erratum policy revocation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PolicyRevocationPayload {
    pub revocation_id: String,
    pub reason: String,
    #[serde(default)]
    pub revoked_artifact_blake3s: Vec<String>,
    pub revoked_isas: Vec<String>,
    pub revoked_target_sem_ids: Vec<String>,
    pub revoked_checker_ids: Vec<String>,
    pub issued_epoch: u64,
}

impl PolicyRevocationPayload {
    /// Deterministic canonical signing message (`<= 1,024 B` for SP 800-208 LMS):
    /// `b"noble-ca-revocation/v1\0" || BLAKE3(canonical_fields)`.
    pub fn canonical_signing_message(&self) -> Result<Vec<u8>, CaFabricError> {
        let Self {
            revocation_id,
            reason,
            revoked_artifact_blake3s,
            revoked_isas,
            revoked_target_sem_ids,
            revoked_checker_ids,
            issued_epoch,
        } = self;

        #[derive(Serialize)]
        struct Body<'a> {
            revocation_id: &'a str,
            reason: &'a str,
            revoked_artifact_blake3s: &'a [String],
            revoked_isas: &'a [String],
            revoked_target_sem_ids: &'a [String],
            revoked_checker_ids: &'a [String],
            issued_epoch: u64,
        }
        let body_bytes = serde_json::to_vec(&Body {
            revocation_id,
            reason,
            revoked_artifact_blake3s,
            revoked_isas,
            revoked_target_sem_ids,
            revoked_checker_ids,
            issued_epoch: *issued_epoch,
        })
        .map_err(|e| {
            CaFabricError::new(
                E_CA_FABRIC_INVALID_INPUT,
                format!("serialize revocation payload: {e}"),
            )
        })?;
        let digest = blake3::hash(&body_bytes);
        let mut msg = Vec::with_capacity(REVOCATION_SIGNING_DOMAIN.len() + 32);
        msg.extend_from_slice(REVOCATION_SIGNING_DOMAIN);
        msg.extend_from_slice(digest.as_bytes());
        Ok(msg)
    }
}

/// SP 800-208 LMS-authenticated policy revocation envelope transmitted over Iroh QUIC.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SignedPolicyRevocation {
    pub payload: PolicyRevocationPayload,
    pub lms_pubkey_hex: String,
    pub lms_signature_hex: String,
}

impl SignedPolicyRevocation {
    /// Construct a [`SignedPolicyRevocation`] envelope from an already-signed SP 800-208 LMS
    /// public key and signature over `payload.canonical_signing_message()`.
    pub fn from_lms_parts(
        payload: PolicyRevocationPayload,
        pubkey: &LmsPublicKey,
        signature: &LmsSignature,
    ) -> Self {
        Self {
            payload,
            lms_pubkey_hex: hex::encode(pubkey.to_bytes()),
            lms_signature_hex: hex::encode(signature.to_bytes()),
        }
    }

    /// Sign `payload` using NIST SP 800-208 `LMS_SHAKE_M32_H5` at OTS leaf `q`.
    #[cfg(feature = "full-demo")]
    pub fn sign(
        payload: PolicyRevocationPayload,
        signer: &SqliteLmsSigner,
        leaf_q: u32,
        randomizer_c: [u8; 32],
    ) -> Result<Self, CaFabricError> {
        let msg = payload.canonical_signing_message()?;
        let pk = signer.public_key();
        let sig = signer
            .sign(leaf_q, randomizer_c, &msg)
            .map_err(|e| CaFabricError::new(E_REVOCATION_SIG_INVALID, format!("LMS sign: {e}")))?;
        Ok(Self::from_lms_parts(payload, &pk, &sig))
    }

    /// Fail-closed verification against `pinned_authority_pk` via Verus-backed `verify_lms_signature`.
    pub fn verify_against(
        &self,
        pinned_authority_pk: &LmsPublicKey,
    ) -> Result<PolicyRevocationPayload, CaFabricError> {
        let Self {
            payload,
            lms_pubkey_hex,
            lms_signature_hex,
        } = self;

        let wire_pk = LmsPublicKey::from_hex(lms_pubkey_hex).map_err(|e| {
            CaFabricError::new(
                E_REVOCATION_SIG_INVALID,
                format!("invalid revocation LMS pubkey: {e}"),
            )
        })?;
        if !ct_root_eq(&wire_pk.pubkey_blake3(), &pinned_authority_pk.pubkey_blake3()) {
            return Err(CaFabricError::new(
                E_REVOCATION_SIG_INVALID,
                "revocation signer LMS pubkey does not match pinned revocation authority",
            ));
        }
        let wire_sig = LmsSignature::from_hex(lms_signature_hex).map_err(|e| {
            CaFabricError::new(
                E_REVOCATION_SIG_INVALID,
                format!("invalid revocation LMS signature: {e}"),
            )
        })?;
        let msg = payload.canonical_signing_message()?;
        let _verified = verify_lms_signature(pinned_authority_pk, &wire_sig, &msg).map_err(|e| {
            CaFabricError::new(
                E_REVOCATION_SIG_INVALID,
                format!("SP 800-208 LMS verification failed: {e}"),
            )
        })?;
        Ok(payload.clone())
    }

    /// Authenticate this signed revocation and mint a sealed [`VerifiedPolicyRevocation`].
    pub fn verify_against_sealed(
        &self,
        pinned_authority_pk: &LmsPublicKey,
    ) -> Result<VerifiedPolicyRevocation, CaFabricError> {
        let payload = self.verify_against(pinned_authority_pk)?;
        Ok(VerifiedPolicyRevocation { payload })
    }
}

/// Proved implementation certificate tracked by [`RevocationFailoverTable`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProvedImplRecord {
    pub label: String,
    pub spec_id: String,
    pub artifact_blake3: String,
    pub isa_required: String,
    pub target_sem_id: String,
    pub checker_id: String,
    pub latency_ns: u64,
    pub stack_bound_bytes: u32,
}

impl ProvedImplRecord {
    pub fn is_revoked_by(&self, rev: &PolicyRevocationPayload) -> bool {
        let Self {
            label: _,
            spec_id: _,
            artifact_blake3,
            isa_required,
            target_sem_id,
            checker_id,
            latency_ns: _,
            stack_bound_bytes: _,
        } = self;
        rev.revoked_artifact_blake3s
            .iter()
            .any(|x| x == artifact_blake3)
            || rev.revoked_isas.iter().any(|x| x == isa_required)
            || rev.revoked_target_sem_ids.iter().any(|x| x == target_sem_id)
            || rev.revoked_checker_ids.iter().any(|x| x == checker_id)
    }
}

/// Self-healing revocation & automatic Pareto failover table for a pinned `spec_id`.
pub struct RevocationFailoverTable {
    spec_id: String,
    pinned_authority_pk: LmsPublicKey,
    candidates: Vec<ProvedImplRecord>,
    active_revocations: Vec<PolicyRevocationPayload>,
    active_impl: Option<ProvedImplRecord>,
    served_calls: AtomicU64,
    dropped_calls: AtomicU64,
}

/// Canonical alias used by live consumers (`noble-execd`, `noble-iroh-store`).
pub type LmsRevocationFailover = RevocationFailoverTable;

impl RevocationFailoverTable {
    pub fn new(
        spec_id: String,
        pinned_authority_pk: LmsPublicKey,
        candidates: Vec<ProvedImplRecord>,
    ) -> Result<Self, CaFabricError> {
        let mut table = Self {
            spec_id,
            pinned_authority_pk,
            candidates,
            active_revocations: Vec::new(),
            active_impl: None,
            served_calls: AtomicU64::new(0),
            dropped_calls: AtomicU64::new(0),
        };
        table.active_impl = Some(table.select_best_non_revoked()?);
        Ok(table)
    }

    pub fn active(&self) -> Option<&ProvedImplRecord> {
        self.active_impl.as_ref()
    }

    pub fn active_revocations(&self) -> &[PolicyRevocationPayload] {
        &self.active_revocations
    }

    pub fn is_record_revoked(&self, rec: &ProvedImplRecord) -> bool {
        self.active_revocations.iter().any(|r| rec.is_revoked_by(r))
    }

    fn push_deduped_revocation(
        &mut self,
        payload: PolicyRevocationPayload,
    ) -> Result<(), CaFabricError> {
        if self.active_revocations.iter().any(|existing| {
            existing.revocation_id == payload.revocation_id
                && existing.issued_epoch == payload.issued_epoch
        }) {
            return Ok(());
        }
        if self.active_revocations.len() >= MAX_ACTIVE_REVOCATIONS {
            return Err(CaFabricError::new(
                E_CA_FABRIC_INVALID_INPUT,
                format!("active revocations reached hard cap {MAX_ACTIVE_REVOCATIONS}"),
            ));
        }
        self.active_revocations.push(payload);
        Ok(())
    }

    /// Re-evaluate the best non-revoked candidate after applying a sealed
    /// [`VerifiedPolicyRevocation`] (minted strictly by [`SignedPolicyRevocation::verify_against_sealed`]).
    pub fn apply_verified_payload(
        &mut self,
        verified: VerifiedPolicyRevocation,
    ) -> Result<(ProvedImplRecord, u64), CaFabricError> {
        let t0 = Instant::now();
        self.push_deduped_revocation(verified.into_payload())?;
        match self.select_best_non_revoked() {
            Ok(next) => {
                self.active_impl = Some(next.clone());
                let failover_us = u64::try_from(t0.elapsed().as_micros()).unwrap_or(u64::MAX);
                Ok((next, failover_us))
            }
            Err(e) => {
                self.active_impl = None;
                Err(e)
            }
        }
    }

    pub fn serve_call(&self) -> Result<u64, CaFabricError> {
        if self.active_impl.is_some() {
            Ok(self.served_calls.fetch_add(1, Ordering::Relaxed) + 1)
        } else {
            self.dropped_calls.fetch_add(1, Ordering::Relaxed);
            Err(CaFabricError::new(
                E_NO_ADMITTED_IMPL,
                "all implementations for spec_id are revoked (fail-closed)",
            ))
        }
    }

    pub fn served_calls(&self) -> u64 {
        self.served_calls.load(Ordering::Relaxed)
    }

    pub fn dropped_calls(&self) -> u64 {
        self.dropped_calls.load(Ordering::Relaxed)
    }

    fn select_best_non_revoked(&self) -> Result<ProvedImplRecord, CaFabricError> {
        let mut best: Option<&ProvedImplRecord> = None;
        for cand in &self.candidates {
            if cand.spec_id != self.spec_id {
                continue;
            }
            if self.active_revocations.iter().any(|r| cand.is_revoked_by(r)) {
                continue;
            }
            let better = match best {
                None => true,
                Some(cur) => {
                    cand.latency_ns < cur.latency_ns
                        || (cand.latency_ns == cur.latency_ns
                            && cand.stack_bound_bytes < cur.stack_bound_bytes)
                }
            };
            if better {
                best = Some(cand);
            }
        }
        best.cloned().ok_or_else(|| {
            CaFabricError::new(
                E_NO_ADMITTED_IMPL,
                format!(
                    "zero non-revoked proved implementations remain for spec_id `{}`",
                    self.spec_id
                ),
            )
        })
    }

    /// Authenticate `signed` with SP 800-208 LMS against `pinned_authority_pk`, apply the
    /// revocation, and atomically fail over to the next-best proved implementation (or fail
    /// closed with `E_NO_ADMITTED_IMPL` if none remain).
    ///
    /// Returns `(new_active_impl, failover_latency_us)` on successful failover.
    pub fn apply_signed_revocation(
        &mut self,
        signed: &SignedPolicyRevocation,
    ) -> Result<(ProvedImplRecord, u64), CaFabricError> {
        let verified = signed.verify_against_sealed(&self.pinned_authority_pk)?;
        self.apply_verified_payload(verified)
    }
}

/// Wire reply returned by the QUIC revocation receiver after applying a broadcast.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RevocationQuicReply {
    pub accepted: bool,
    pub error_code: Option<String>,
    pub active_label: Option<String>,
    pub active_isa: Option<String>,
    pub failover_latency_us: u64,
}

/// Send one `SignedPolicyRevocation` over a real Iroh QUIC bidirectional stream and await reply.
#[cfg(feature = "full-demo")]
pub async fn broadcast_revocation_over_quic(
    sender: &Endpoint,
    target_addr: EndpointAddr,
    revocation: &SignedPolicyRevocation,
) -> Result<RevocationQuicReply, CaFabricError> {
    let wire = serde_json::to_vec(revocation).map_err(|e| {
        CaFabricError::new(E_CA_FABRIC_INVALID_INPUT, format!("encode revocation: {e}"))
    })?;
    if wire.len() > MAX_REVOCATION_WIRE_BYTES {
        return Err(CaFabricError::new(
            E_CA_FABRIC_INVALID_INPUT,
            "revocation message exceeds wire cap",
        ));
    }
    let conn = sender
        .connect(target_addr, NOBLE_CA_REVOCATION_ALPN)
        .await
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("QUIC connect: {e}")))?;
    let (mut send, mut recv) = conn
        .open_bi()
        .await
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("open_bi: {e}")))?;
    let len_u32 = u32::try_from(wire.len()).map_err(|_| {
        CaFabricError::new(E_CA_FABRIC_INVALID_INPUT, "revocation length overflows u32")
    })?;
    send.write_all(&len_u32.to_le_bytes())
        .await
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("write len: {e}")))?;
    send.write_all(&wire)
        .await
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("write payload: {e}")))?;
    send.finish()
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("finish send: {e}")))?;

    let mut reply_len_buf = [0u8; 4];
    recv.read_exact(&mut reply_len_buf)
        .await
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("read reply len: {e}")))?;
    let reply_len = u32::from_le_bytes(reply_len_buf) as usize;
    if reply_len > MAX_REVOCATION_WIRE_BYTES {
        return Err(CaFabricError::new(
            E_CA_FABRIC_QUIC,
            "revocation reply exceeds wire cap",
        ));
    }
    let mut reply_buf = vec![0u8; reply_len];
    recv.read_exact(&mut reply_buf)
        .await
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("read reply body: {e}")))?;
    serde_json::from_slice(&reply_buf)
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("decode reply JSON: {e}")))
}

#[cfg(feature = "full-demo")]
async fn handle_one_revocation_connection(
    incoming: iroh::endpoint::Incoming,
    table: Arc<Mutex<RevocationFailoverTable>>,
) {
    let Ok(conn) = incoming.await else {
        return;
    };
    let Ok((mut send, mut recv)) = conn.accept_bi().await else {
        return;
    };
    let mut len_buf = [0u8; 4];
    if recv.read_exact(&mut len_buf).await.is_err() {
        return;
    }
    let msg_len = u32::from_le_bytes(len_buf) as usize;
    if msg_len == 0 || msg_len > MAX_REVOCATION_WIRE_BYTES {
        return;
    }
    let mut body = vec![0u8; msg_len];
    if recv.read_exact(&mut body).await.is_err() {
        return;
    }
    let reply = match serde_json::from_slice::<SignedPolicyRevocation>(&body) {
        Err(e) => RevocationQuicReply {
            accepted: false,
            error_code: Some(E_REVOCATION_SIG_INVALID.to_string()),
            active_label: None,
            active_isa: Some(format!("malformed wire JSON: {e}")),
            failover_latency_us: 0,
        },
        Ok(signed) => match table.lock() {
            Err(_) => RevocationQuicReply {
                accepted: false,
                error_code: Some(E_CA_FABRIC_QUIC.to_string()),
                active_label: None,
                active_isa: None,
                failover_latency_us: 0,
            },
            Ok(mut guard) => match guard.apply_signed_revocation(&signed) {
                Ok((next, failover_us)) => RevocationQuicReply {
                    accepted: true,
                    error_code: None,
                    active_label: Some(next.label),
                    active_isa: Some(next.isa_required),
                    failover_latency_us: failover_us,
                },
                Err(e) => RevocationQuicReply {
                    accepted: false,
                    error_code: Some(e.code().to_string()),
                    active_label: guard.active().map(|a| a.label.clone()),
                    active_isa: guard.active().map(|a| a.isa_required.clone()),
                    failover_latency_us: 0,
                },
            },
        },
    };
    if let Ok(reply_bytes) = serde_json::to_vec(&reply) {
        if let Ok(rlen) = u32::try_from(reply_bytes.len()) {
            let _ = send.write_all(&rlen.to_le_bytes()).await;
            let _ = send.write_all(&reply_bytes).await;
            let _ = send.finish();
        }
    }
    // Give QUIC peer a tiny moment to read before connection drops.
    tokio::time::sleep(Duration::from_millis(20)).await;
}

/// Measured E2E report for Superpower 5 (SP 800-208 LMS Revocation & Auto-Failover over Iroh QUIC).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RevocationDemoReport {
    pub authority_endpoint_id: String,
    pub worker_endpoint_id: String,
    pub initial_active_label: String,
    pub initial_active_isa: String,
    pub forged_revocation_rejected_code: String,
    pub tampered_revocation_rejected_code: String,
    pub failover_active_label: String,
    pub failover_active_isa: String,
    pub failover_latency_us: u64,
    pub failover_under_1ms: bool,
    pub served_calls_before_all_revoked: u64,
    pub dropped_calls_during_failover: u64,
    pub all_revoked_fail_closed_code: String,
}

/// Execute Superpower 5 live over a real 2-node Iroh QUIC channel with SP 800-208 LMS-signed
/// revocations, forged/tampered negative controls, `< 1 ms` `avx512 -> scalar` auto-failover,
/// and all-revoked `E_NO_ADMITTED_IMPL` fail-closed verification.
#[cfg(feature = "full-demo")]
pub async fn run_revocation_failover_demo(
    boot: &CaFabricBootstrap,
) -> Result<RevocationDemoReport, CaFabricError> {
    let spec_id = boot.verified_handle.spec_id().to_string();
    let avx512_sym = boot
        .verified_handle
        .x86_symbol(SYM_SQL_FILTER_SUM_AVX512)
        .ok_or_else(|| {
            CaFabricError::new(
                E_NO_ADMITTED_IMPL,
                "missing sql_filter_sum_avx512 symbol",
            )
        })?;
    let scalar_sym = boot
        .verified_handle
        .x86_symbol(SYM_SQL_BTREE_BSEARCH_X86)
        .ok_or_else(|| {
            CaFabricError::new(
                E_NO_ADMITTED_IMPL,
                "missing sql_btree_bsearch_x86 symbol",
            )
        })?;

    // Authority SP 800-208 LMS signer (distinct from forged attacker key).
    let authority_signer = SqliteLmsSigner::from_seed(
        *b"CA-FABRIC-REVOC!",
        *blake3::hash(b"noble-ca-fabric-revocation-authority-lms/v1").as_bytes(),
    );
    let authority_pk = authority_signer.public_key();

    let attacker_signer = SqliteLmsSigner::from_seed(
        *b"ATTACKER-FORGED!",
        *blake3::hash(b"noble-ca-fabric-attacker-lms/v1").as_bytes(),
    );

    let checker_id = hex::encode(blake3::hash(b"noble-nostd-lean-kernel-checker/v1").as_bytes());
    let avx512_sem_id = hex::encode(blake3::hash(b"x86_64_avx512_target_sem/v1").as_bytes());
    let scalar_sem_id = hex::encode(blake3::hash(b"x86_64_scalar_target_sem/v1").as_bytes());

    let candidates = vec![
        ProvedImplRecord {
            label: "avx512_superopt".to_string(),
            spec_id: spec_id.clone(),
            artifact_blake3: avx512_sym.text_blake3().to_string(),
            isa_required: IsaTarget::X86_64Avx512.as_str().to_string(),
            target_sem_id: avx512_sem_id,
            checker_id: checker_id.clone(),
            latency_ns: 42,
            stack_bound_bytes: SQL_VDBE_ROOT_PEAK_STACK_BYTES,
        },
        ProvedImplRecord {
            label: "scalar_baseline".to_string(),
            spec_id: spec_id.clone(),
            artifact_blake3: scalar_sym.text_blake3().to_string(),
            isa_required: IsaTarget::X86_64Baseline.as_str().to_string(),
            target_sem_id: scalar_sem_id,
            checker_id: checker_id.clone(),
            latency_ns: 480,
            stack_bound_bytes: SQL_VDBE_ROOT_PEAK_STACK_BYTES,
        },
    ];

    let table = Arc::new(Mutex::new(RevocationFailoverTable::new(
        spec_id,
        authority_pk,
        candidates,
    )?));

    let (initial_active_label, initial_active_isa) = {
        let guard = table
            .lock()
            .map_err(|_| CaFabricError::new(E_CA_FABRIC_QUIC, "revocation table lock poisoned"))?;
        for _ in 0..25 {
            let _ = guard.serve_call()?;
        }
        let act = guard
            .active()
            .ok_or_else(|| CaFabricError::new(E_NO_ADMITTED_IMPL, "initial slot missing"))?;
        (act.label.clone(), act.isa_required.clone())
    };

    // Bind 2 real Iroh QUIC endpoints (Authority -> Worker).
    let worker_ep = Endpoint::builder(presets::Minimal)
        .alpns(vec![NOBLE_CA_REVOCATION_ALPN.to_vec()])
        .bind()
        .await
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("bind worker endpoint: {e}")))?;
    let authority_ep = Endpoint::builder(presets::Minimal)
        .alpns(vec![NOBLE_CA_REVOCATION_ALPN.to_vec()])
        .bind()
        .await
        .map_err(|e| {
            CaFabricError::new(E_CA_FABRIC_QUIC, format!("bind authority endpoint: {e}"))
        })?;

    let worker_addr = worker_ep.addr();
    let worker_id = worker_ep.id().to_string();
    let authority_id = authority_ep.id().to_string();

    let server_ep = worker_ep.clone();
    let server_table = Arc::clone(&table);
    let server_task = tokio::spawn(async move {
        while let Some(incoming) = server_ep.accept().await {
            let t = Arc::clone(&server_table);
            tokio::spawn(handle_one_revocation_connection(incoming, t));
        }
    });

    // 1. Negative Control: Forged revocation signed by unauthorized attacker LMS key over live QUIC!
    let avx512_erratum_payload = PolicyRevocationPayload {
        revocation_id: "REV-CPU-ERRATUM-AVX512-001".to_string(),
        reason: "CPU erratum banning AVX-512 execution".to_string(),
        revoked_artifact_blake3s: Vec::new(),
        revoked_isas: vec![IsaTarget::X86_64Avx512.as_str().to_string()],
        revoked_target_sem_ids: Vec::new(),
        revoked_checker_ids: Vec::new(),
        issued_epoch: 1,
    };
    let forged_rev = SignedPolicyRevocation::sign(
        avx512_erratum_payload.clone(),
        &attacker_signer,
        0,
        [0x11u8; 32],
    )?;
    let forged_reply =
        broadcast_revocation_over_quic(&authority_ep, worker_addr.clone(), &forged_rev).await?;
    if forged_reply.accepted || forged_reply.error_code.as_deref() != Some(E_REVOCATION_SIG_INVALID)
    {
        server_task.abort();
        authority_ep.close().await;
        worker_ep.close().await;
        return Err(CaFabricError::new(
            E_REVOCATION_SIG_INVALID,
            format!("forged revocation was not rejected properly: {forged_reply:?}"),
        ));
    }

    // 2. Negative Control: Valid signature with 1-bit tampered payload over live QUIC!
    let mut tampered_rev = SignedPolicyRevocation::sign(
        avx512_erratum_payload.clone(),
        &authority_signer,
        0,
        [0x22u8; 32],
    )?;
    tampered_rev.payload.issued_epoch = 999;
    let tampered_reply =
        broadcast_revocation_over_quic(&authority_ep, worker_addr.clone(), &tampered_rev).await?;
    if tampered_reply.accepted
        || tampered_reply.error_code.as_deref() != Some(E_REVOCATION_SIG_INVALID)
    {
        server_task.abort();
        authority_ep.close().await;
        worker_ep.close().await;
        return Err(CaFabricError::new(
            E_REVOCATION_SIG_INVALID,
            format!("tampered revocation was not rejected properly: {tampered_reply:?}"),
        ));
    }

    // 3. Valid SP 800-208 LMS-signed AVX-512 erratum revocation over live QUIC -> < 1 ms failover!
    let valid_avx512_rev = SignedPolicyRevocation::sign(
        avx512_erratum_payload,
        &authority_signer,
        1,
        [0x33u8; 32],
    )?;
    let failover_reply =
        broadcast_revocation_over_quic(&authority_ep, worker_addr.clone(), &valid_avx512_rev)
            .await?;
    if !failover_reply.accepted {
        server_task.abort();
        authority_ep.close().await;
        worker_ep.close().await;
        return Err(CaFabricError::new(
            E_REVOCATION_SIG_INVALID,
            format!("valid LMS revocation rejected: {failover_reply:?}"),
        ));
    }

    // Serve 25 more calls on the auto-failed-over scalar slot -> 0 dropped calls!
    let (served_before_all_revoked, dropped_during_failover) = {
        let guard = table
            .lock()
            .map_err(|_| CaFabricError::new(E_CA_FABRIC_QUIC, "revocation table lock poisoned"))?;
        for _ in 0..25 {
            let _ = guard.serve_call()?;
        }
        (guard.served_calls(), guard.dropped_calls())
    };

    // 4. Second valid LMS revocation quarantining the checker_id (ALL impls revoked -> fail-closed!).
    let quarantine_all_payload = PolicyRevocationPayload {
        revocation_id: "REV-CHECKER-QUARANTINE-002".to_string(),
        reason: "Quarantine compromised checker_id across all ISAs".to_string(),
        revoked_artifact_blake3s: Vec::new(),
        revoked_isas: Vec::new(),
        revoked_target_sem_ids: Vec::new(),
        revoked_checker_ids: vec![checker_id],
        issued_epoch: 2,
    };
    let valid_quarantine_all = SignedPolicyRevocation::sign(
        quarantine_all_payload,
        &authority_signer,
        2,
        [0x44u8; 32],
    )?;
    let all_revoked_reply =
        broadcast_revocation_over_quic(&authority_ep, worker_addr, &valid_quarantine_all).await?;

    server_task.abort();
    authority_ep.close().await;
    worker_ep.close().await;

    if all_revoked_reply.accepted
        || all_revoked_reply.error_code.as_deref() != Some(E_NO_ADMITTED_IMPL)
    {
        return Err(CaFabricError::new(
            E_NO_ADMITTED_IMPL,
            format!("expected fail-closed {E_NO_ADMITTED_IMPL}, got {all_revoked_reply:?}"),
        ));
    }

    let failover_active_label = failover_reply.active_label.ok_or_else(|| {
        CaFabricError::new(E_NO_ADMITTED_IMPL, "missing active_label after failover")
    })?;
    let failover_active_isa = failover_reply.active_isa.ok_or_else(|| {
        CaFabricError::new(E_NO_ADMITTED_IMPL, "missing active_isa after failover")
    })?;

    Ok(RevocationDemoReport {
        authority_endpoint_id: authority_id,
        worker_endpoint_id: worker_id,
        initial_active_label,
        initial_active_isa,
        forged_revocation_rejected_code: forged_reply
            .error_code
            .unwrap_or_else(|| E_REVOCATION_SIG_INVALID.to_string()),
        tampered_revocation_rejected_code: tampered_reply
            .error_code
            .unwrap_or_else(|| E_REVOCATION_SIG_INVALID.to_string()),
        failover_active_label,
        failover_active_isa,
        failover_latency_us: failover_reply.failover_latency_us,
        failover_under_1ms: failover_reply.failover_latency_us < 1_000,
        served_calls_before_all_revoked: served_before_all_revoked,
        dropped_calls_during_failover: dropped_during_failover,
        all_revoked_fail_closed_code: all_revoked_reply
            .error_code
            .unwrap_or_else(|| E_NO_ADMITTED_IMPL.to_string()),
    })
}
