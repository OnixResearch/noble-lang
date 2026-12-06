#![forbid(unsafe_code)]
//! Release Receipt Authority: `Serialize`-only `ReleaseReceipt::from_evidence` and
//! fail-closed `UntrustedReceipt::revalidate`.
//!
//! - `ReleaseReceipt` has PRIVATE fields, `Serialize` ONLY (NO `Deserialize`, NO `Default`,
//!   NO `From<Report>`, NO caller-settable `trust_model`), and ZERO host-local paths.
//! - Disk JSON MUST be decoded as `UntrustedReceipt` and passed through
//!   `UntrustedReceipt::revalidate(&expected_policy)` to obtain `RevalidatedReceipt`.

use serde::{Deserialize, Serialize};

use crate::pcc_elf::{
    PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256,
    PINNED_LEAN_435_BINARY_SHA256, PINNED_LIBLEANSHARED_435_SHA256, PINNED_NANODA_435_SHA256,
};

use super::check::ReleaseEvidence;
use super::custody::{
    ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL,
};

/// Canonical schema tag for `ReleaseReceipt`.
pub const RELEASE_RECEIPT_SCHEMA: &str = "noble-pcc-release-receipt/v1";

/// Domain tag for canonical `receipt_blake3` computation over EVERY field.
pub const RELEASE_RECEIPT_DIGEST_DOMAIN: &str = "noble-pcc-release-receipt-digest/v1";

fn hex32(bytes: &[u8; 32]) -> String {
    blake3::Hash::from_bytes(*bytes).to_hex().to_string()
}

struct ReceiptDigestInput<'a> {
    schema: &'a str,
    subject_kind: &'a str,
    trust_model: &'a str,
    artifact_blake3: &'a str,
    claim_id: &'a str,
    source_closure_blake3: &'a str,
    base_closure_blake3: &'a str,
    export_blake3: &'a str,
    lean_binary_sha256: &'a str,
    libleanshared_sha256: &'a str,
    leanexport_sha256: &'a str,
    nanoda_sha256: &'a str,
    nanoda_stack_size_bytes: u64,
    leanchecker_paranoid_sha256: &'a str,
    axioms: &'a [String],
}

/// Canonical digest over EVERY receipt field (ZERO `..` wildcards!).
fn compute_receipt_blake3(input: ReceiptDigestInput<'_>) -> String {
    let ReceiptDigestInput {
        schema,
        subject_kind,
        trust_model,
        artifact_blake3,
        claim_id,
        source_closure_blake3,
        base_closure_blake3,
        export_blake3,
        lean_binary_sha256,
        libleanshared_sha256,
        leanexport_sha256,
        nanoda_sha256,
        nanoda_stack_size_bytes,
        leanchecker_paranoid_sha256,
        axioms,
    } = input;

    let mut h = blake3::Hasher::new();
    h.update(RELEASE_RECEIPT_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    for field in [
        schema,
        subject_kind,
        trust_model,
        artifact_blake3,
        claim_id,
        source_closure_blake3,
        base_closure_blake3,
        export_blake3,
        lean_binary_sha256,
        libleanshared_sha256,
        leanexport_sha256,
        nanoda_sha256,
        leanchecker_paranoid_sha256,
    ] {
        h.update(&(field.len() as u64).to_le_bytes());
        h.update(field.as_bytes());
        h.update(&[0u8]);
    }
    h.update(&nanoda_stack_size_bytes.to_le_bytes());
    h.update(&(axioms.len() as u64).to_le_bytes());
    for ax in axioms {
        h.update(&(ax.len() as u64).to_le_bytes());
        h.update(ax.as_bytes());
        h.update(&[0u8]);
    }
    h.finalize().to_hex().to_string()
}

/// Authenticated PCC release receipt.
///
/// - Private fields
/// - `Serialize` ONLY (NO `Deserialize`, NO `Default`, NO `From<Report>`, NO caller-settable `trust_model`)
/// - Constructed SOLELY via `ReleaseReceipt::from_evidence`
/// - Contains ZERO host-local paths
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ReleaseReceipt {
    schema: String,
    subject_kind: String,
    trust_model: String,
    artifact_blake3: String,
    claim_id: String,
    source_closure_blake3: String,
    base_closure_blake3: String,
    export_blake3: String,
    lean_binary_sha256: String,
    libleanshared_sha256: String,
    leanexport_sha256: String,
    nanoda_sha256: String,
    nanoda_stack_size_bytes: u64,
    leanchecker_paranoid_sha256: String,
    axioms: Vec<String>,
    receipt_blake3: String,
}

impl ReleaseReceipt {
    /// Mint a `ReleaseReceipt` SOLELY from verified `ReleaseEvidence`.
    pub fn from_evidence(evidence: &ReleaseEvidence) -> Self {
        let schema = RELEASE_RECEIPT_SCHEMA.to_string();
        let subject_kind = evidence.subject().kind_tag().to_string();
        let trust_model = evidence.trust_model().to_string();
        let artifact_hex = hex32(evidence.artifact_blake3());
        let claim_hex = hex32(evidence.claim_id());
        let source_closure_hex = hex32(evidence.source_closure_blake3());
        let base_closure_hex = hex32(evidence.base_closure_blake3());
        let export_hex = hex32(evidence.export_blake3());
        let lean_binary_sha256 = evidence.lean_binary_sha256().to_string();
        let libleanshared_sha256 = evidence.libleanshared_sha256().to_string();
        let leanexport_sha256 = evidence.leanexport_sha256().to_string();
        let nanoda_sha256 = evidence.nanoda_sha256().to_string();
        let nanoda_stack_size_bytes = evidence.nanoda_stack_size_bytes();
        let leanchecker_paranoid_sha256 = evidence.leanchecker_paranoid_sha256().to_string();
        let axioms = evidence.axioms().to_vec();

        let receipt_blake3 = compute_receipt_blake3(ReceiptDigestInput {
            schema: &schema,
            subject_kind: &subject_kind,
            trust_model: &trust_model,
            artifact_blake3: &artifact_hex,
            claim_id: &claim_hex,
            source_closure_blake3: &source_closure_hex,
            base_closure_blake3: &base_closure_hex,
            export_blake3: &export_hex,
            lean_binary_sha256: &lean_binary_sha256,
            libleanshared_sha256: &libleanshared_sha256,
            leanexport_sha256: &leanexport_sha256,
            nanoda_sha256: &nanoda_sha256,
            nanoda_stack_size_bytes,
            leanchecker_paranoid_sha256: &leanchecker_paranoid_sha256,
            axioms: &axioms,
        });

        Self {
            schema,
            subject_kind,
            trust_model,
            artifact_blake3: artifact_hex,
            claim_id: claim_hex,
            source_closure_blake3: source_closure_hex,
            base_closure_blake3: base_closure_hex,
            export_blake3: export_hex,
            lean_binary_sha256,
            libleanshared_sha256,
            leanexport_sha256,
            nanoda_sha256,
            nanoda_stack_size_bytes,
            leanchecker_paranoid_sha256,
            axioms,
            receipt_blake3,
        }
    }

    pub fn schema(&self) -> &str {
        &self.schema
    }

    pub fn subject_kind(&self) -> &str {
        &self.subject_kind
    }

    pub fn trust_model(&self) -> &str {
        &self.trust_model
    }

    pub fn artifact_blake3(&self) -> &str {
        &self.artifact_blake3
    }

    pub fn claim_id(&self) -> &str {
        &self.claim_id
    }

    pub fn source_closure_blake3(&self) -> &str {
        &self.source_closure_blake3
    }

    pub fn base_closure_blake3(&self) -> &str {
        &self.base_closure_blake3
    }

    pub fn receipt_blake3(&self) -> &str {
        &self.receipt_blake3
    }

    pub fn axioms(&self) -> &[String] {
        &self.axioms
    }
}

/// Expected release policy checked by `UntrustedReceipt::revalidate`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleasePolicy {
    pub expected_trust_model: String,
    pub expected_lean_binary_sha256: String,
    pub expected_libleanshared_sha256: String,
    pub expected_leanexport_sha256: String,
    pub expected_nanoda_sha256: String,
    pub expected_leanchecker_paranoid_sha256: String,
    pub required_nanoda_stack_size_bytes: u64,
    pub permitted_axioms: Vec<String>,
}

impl ReleasePolicy {
    /// Compiled-in Lean 4.35 + `nanoda_bin` (8 MiB) + `leanchecker-paranoid --fresh` policy.
    pub fn pinned_435() -> Self {
        Self {
            expected_trust_model: RELEASE_TRUST_MODEL.to_string(),
            expected_lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            expected_libleanshared_sha256: PINNED_LIBLEANSHARED_435_SHA256.to_string(),
            expected_leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
            expected_nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            expected_leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
            required_nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
            permitted_axioms: RELEASE_PERMITTED_AXIOMS
                .iter()
                .map(|a| (*a).to_string())
                .collect(),
        }
    }
}

/// Revalidated receipt witness produced ONLY by `UntrustedReceipt::revalidate`.
///
/// Private fields, NO `Deserialize`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RevalidatedReceipt {
    subject_kind: String,
    trust_model: String,
    artifact_blake3: String,
    claim_id: String,
    source_closure_blake3: String,
    base_closure_blake3: String,
    receipt_blake3: String,
}

impl RevalidatedReceipt {
    pub fn subject_kind(&self) -> &str {
        &self.subject_kind
    }

    pub fn trust_model(&self) -> &str {
        &self.trust_model
    }

    pub fn artifact_blake3(&self) -> &str {
        &self.artifact_blake3
    }

    pub fn claim_id(&self) -> &str {
        &self.claim_id
    }

    pub fn source_closure_blake3(&self) -> &str {
        &self.source_closure_blake3
    }

    pub fn base_closure_blake3(&self) -> &str {
        &self.base_closure_blake3
    }

    pub fn receipt_blake3(&self) -> &str {
        &self.receipt_blake3
    }
}

/// Untrusted JSON wire representation for reading receipts from disk.
///
/// MUST be validated through `UntrustedReceipt::revalidate(&policy)` before any admission use.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedReceipt {
    pub schema: String,
    pub subject_kind: String,
    pub trust_model: String,
    pub artifact_blake3: String,
    pub claim_id: String,
    pub source_closure_blake3: String,
    pub base_closure_blake3: String,
    pub export_blake3: String,
    pub lean_binary_sha256: String,
    pub libleanshared_sha256: String,
    pub leanexport_sha256: String,
    pub nanoda_sha256: String,
    pub nanoda_stack_size_bytes: u64,
    pub leanchecker_paranoid_sha256: String,
    pub axioms: Vec<String>,
    pub receipt_blake3: String,
}

impl UntrustedReceipt {
    /// Fail-closed revalidation of an untrusted disk JSON receipt against `expected_policy`.
    /// Exhaustively checks EVERY field (ZERO `..` wildcards!).
    pub fn revalidate(
        &self,
        expected_policy: &ReleasePolicy,
    ) -> Result<RevalidatedReceipt, ReleaseDenial> {
        let UntrustedReceipt {
            ref schema,
            ref subject_kind,
            ref trust_model,
            ref artifact_blake3,
            ref claim_id,
            ref source_closure_blake3,
            ref base_closure_blake3,
            ref export_blake3,
            ref lean_binary_sha256,
            ref libleanshared_sha256,
            ref leanexport_sha256,
            ref nanoda_sha256,
            nanoda_stack_size_bytes,
            ref leanchecker_paranoid_sha256,
            ref axioms,
            ref receipt_blake3,
        } = *self;

        let ReleasePolicy {
            ref expected_trust_model,
            ref expected_lean_binary_sha256,
            ref expected_libleanshared_sha256,
            ref expected_leanexport_sha256,
            ref expected_nanoda_sha256,
            ref expected_leanchecker_paranoid_sha256,
            required_nanoda_stack_size_bytes,
            ref permitted_axioms,
        } = *expected_policy;

        if schema != RELEASE_RECEIPT_SCHEMA {
            return Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_SCHEMA",
                format!("unexpected receipt schema `{schema}`"),
            ));
        }
        if trust_model != expected_trust_model {
            return Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_TRUST_MODEL",
                format!(
                    "receipt trust_model `{trust_model}` disagrees with required `{expected_trust_model}`"
                ),
            ));
        }
        if nanoda_stack_size_bytes != required_nanoda_stack_size_bytes {
            return Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_STACK_LIMIT",
                format!(
                    "receipt nanoda_stack_size_bytes ({nanoda_stack_size_bytes}) disagrees with required ({required_nanoda_stack_size_bytes})"
                ),
            ));
        }
        if lean_binary_sha256 != expected_lean_binary_sha256
            || libleanshared_sha256 != expected_libleanshared_sha256
            || leanexport_sha256 != expected_leanexport_sha256
            || nanoda_sha256 != expected_nanoda_sha256
            || leanchecker_paranoid_sha256 != expected_leanchecker_paranoid_sha256
        {
            return Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_TOOLCHAIN_PIN",
                "receipt toolchain SHA-256 hashes disagree with expected ReleasePolicy",
            ));
        }
        for ax in axioms {
            if !permitted_axioms.contains(ax) {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM",
                    format!("receipt declares unpermitted axiom `{ax}`"),
                ));
            }
        }

        let recomputed = compute_receipt_blake3(ReceiptDigestInput {
            schema,
            subject_kind,
            trust_model,
            artifact_blake3,
            claim_id,
            source_closure_blake3,
            base_closure_blake3,
            export_blake3,
            lean_binary_sha256,
            libleanshared_sha256,
            leanexport_sha256,
            nanoda_sha256,
            nanoda_stack_size_bytes,
            leanchecker_paranoid_sha256,
            axioms,
        });
        if recomputed != *receipt_blake3 {
            return Err(ReleaseDenial::new(
                "E_RELEASE_RECEIPT_TAMPERED",
                format!(
                    "receipt_blake3 mismatch: stored `{receipt_blake3}`, recomputed `{recomputed}`"
                ),
            ));
        }

        Ok(RevalidatedReceipt {
            subject_kind: subject_kind.clone(),
            trust_model: trust_model.clone(),
            artifact_blake3: artifact_blake3.clone(),
            claim_id: claim_id.clone(),
            source_closure_blake3: source_closure_blake3.clone(),
            base_closure_blake3: base_closure_blake3.clone(),
            receipt_blake3: receipt_blake3.clone(),
        })
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::fs;
    use std::path::Path;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::{SystemTime, UNIX_EPOCH};

    use crate::pcc_elf::{LeanTrustOptions, PINNED_LEAN_435_BINARY_SHA256};
    use crate::release::check::{
        evaluate_release_gate, DevDiagnostic, DualKernelObservation, Subject,
    };
    use crate::release::custody::{
        AdmittedBaseClosure, PinnedToolchain, SourceSnapshot, RELEASE_NANODA_STACK_BYTES,
        RELEASE_TRUST_MODEL,
    };

    use super::{ReleasePolicy, ReleaseReceipt, UntrustedReceipt};

    static TEST_SEQ: AtomicU64 = AtomicU64::new(1);

    fn fresh_temp_dir(tag: &str) -> std::path::PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-pcc-release-test-{tag}-{}-{nanos}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).expect("create temp test dir");
        dir
    }

    fn cleanup_ro_dir(dir: &Path) {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            if let Ok(entries) = fs::read_dir(dir) {
                for entry in entries.flatten() {
                    let p = entry.path();
                    if p.is_dir() {
                        let _ = fs::set_permissions(&p, fs::Permissions::from_mode(0o700));
                        cleanup_ro_dir(&p);
                    }
                }
            }
            let _ = fs::set_permissions(dir, fs::Permissions::from_mode(0o700));
        }
        let _ = fs::remove_dir_all(dir);
    }

    fn sample_subject() -> Subject {
        Subject::StoreWorldRegalloc {
            fn_name: "cap_attenuate".to_string(),
            ssa_blake3: [0x11; 32],
            alloc_map_blake3: [0x22; 32],
            elf_text_blake3: [0x33; 32],
            stmt_blake3: [0x44; 32],
        }
    }

    fn sample_obs() -> DualKernelObservation {
        DualKernelObservation {
            lean_exit_ok: true,
            nanoda_passed: true,
            nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
            nanoda_declarations_checked: 42,
            leanchecker_paranoid_passed: true,
            export_blake3: [0x55; 32],
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
        }
    }

    #[test]
    fn release_receipt_roundtrip_and_tamper_rejection() {
        let root = fresh_temp_dir("receipt");
        let snap = SourceSnapshot::materialize_from_bytes(
            &root.join("src_snap"),
            &[("X86_64RegAllocSem.lean", b"-- regalloc semantics")],
        )
        .expect("materialize source snapshot");
        let base = AdmittedBaseClosure::stage_compiled_modules(
            &root.join("staged_base"),
            &snap,
            &[("X86_64RegAllocSem", b"OLEAN_BYTES_V1")],
        )
        .expect("stage compiled base");
        let tc = PinnedToolchain::pinned_for_test();
        let subj = sample_subject();
        let expected_claim_id = subj.claim_id(snap.source_closure_blake3());
        let evidence = evaluate_release_gate(&tc, &snap, &base, subj, &sample_obs())
            .expect("release gate succeeds");

        let receipt = ReleaseReceipt::from_evidence(&evidence);
        assert_eq!(receipt.trust_model(), RELEASE_TRUST_MODEL);
        assert_eq!(receipt.artifact_blake3(), super::hex32(&[0x33; 32]));
        assert_eq!(receipt.claim_id(), super::hex32(&expected_claim_id));

        let json = serde_json::to_string(&receipt).expect("serialize ReleaseReceipt");
        let parsed: UntrustedReceipt =
            serde_json::from_str(&json).expect("decode UntrustedReceipt");
        let policy = ReleasePolicy::pinned_435();
        let reval = parsed
            .revalidate(&policy)
            .expect("valid receipt must revalidate");
        assert_eq!(reval.receipt_blake3(), receipt.receipt_blake3());

        // 1. Tampered artifact_blake3 fails closed with E_RELEASE_RECEIPT_TAMPERED
        let mut tampered_field = parsed.clone();
        tampered_field.artifact_blake3 = "0".repeat(64);
        let err = tampered_field
            .revalidate(&policy)
            .expect_err("tampered field must fail closed");
        assert_eq!(err.code, "E_RELEASE_RECEIPT_TAMPERED");

        // 2. Downgraded trust_model fails closed
        let mut bad_trust = parsed.clone();
        bad_trust.trust_model = "unpinned-dev".to_string();
        let err = bad_trust
            .revalidate(&policy)
            .expect_err("downgraded trust_model must fail closed");
        assert_eq!(err.code, "E_RELEASE_RECEIPT_TRUST_MODEL");

        // 3. Wrong stack size fails closed
        let mut bad_stack = parsed.clone();
        bad_stack.nanoda_stack_size_bytes = 16_777_216;
        let err = bad_stack
            .revalidate(&policy)
            .expect_err("non-8MiB stack size must fail closed");
        assert_eq!(err.code, "E_RELEASE_RECEIPT_STACK_LIMIT");

        // 4. Unpermitted axiom fails closed
        let mut bad_axiom = parsed;
        bad_axiom.axioms.push("Lean.ofReduceBool".to_string());
        let err = bad_axiom
            .revalidate(&policy)
            .expect_err("unpermitted axiom must fail closed");
        assert_eq!(err.code, "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM");

        cleanup_ro_dir(&root);
    }

    #[test]
    fn pinned_toolchain_rejects_allow_unpinned_and_custom_sha_overrides() {
        let fake_lean = Path::new("/nonexistent/lean");

        let allow_unpinned = LeanTrustOptions {
            allow_unpinned_lean: true,
            ..LeanTrustOptions::default()
        };
        let err = PinnedToolchain::verify(fake_lean, &allow_unpinned)
            .expect_err("allow_unpinned_lean must be rejected");
        assert_eq!(err.code, "E_RELEASE_UNPINNED_TOOLCHAIN");

        let custom_lean_sha = LeanTrustOptions {
            expected_lean_sha256: Some(PINNED_LEAN_435_BINARY_SHA256.to_string()),
            ..LeanTrustOptions::default()
        };
        let err = PinnedToolchain::verify(fake_lean, &custom_lean_sha)
            .expect_err("custom expected_lean_sha256 override must be rejected");
        assert_eq!(err.code, "E_RELEASE_UNPINNED_TOOLCHAIN");
        assert!(
            !crate::release::check::is_release_pinned_trust(
                true,
                true,
                true,
                &custom_lean_sha,
                PINNED_LEAN_435_BINARY_SHA256,
            ),
            "is_release_pinned_trust must also reject explicit expected_lean_sha256 override even when equal to default"
        );

        let custom_lib_sha = LeanTrustOptions {
            expected_libleanshared_sha256: Some("0".repeat(64)),
            ..LeanTrustOptions::default()
        };
        let err = PinnedToolchain::verify(fake_lean, &custom_lib_sha)
            .expect_err("custom expected_libleanshared_sha256 override must be rejected");
        assert_eq!(err.code, "E_RELEASE_UNPINNED_TOOLCHAIN");

        // DevDiagnostic is distinct and carries dev metadata without minting ReleaseEvidence.
        let diag = DevDiagnostic::new(
            "unpinned-dev",
            "allow_unpinned_lean set",
            "store_world_regalloc",
            "0".repeat(64),
        );
        assert_eq!(diag.trust_model, "unpinned-dev");
    }

    #[test]
    fn cold_build_vs_authenticated_cache_identical_and_tampered_olean_rejected() {
        let root = fresh_temp_dir("cache");
        let sem_bytes = b"-- X86_64RegAllocSem v1";
        let olean_bytes = b"COMPILED_OLEAN_PAYLOAD_V1";
        let olean_pin = blake3::hash(olean_bytes).to_hex().to_string();

        // Cold build path
        let snap_cold = SourceSnapshot::materialize_from_bytes(
            &root.join("src_cold"),
            &[("X86_64RegAllocSem.lean", sem_bytes)],
        )
        .expect("cold snapshot");
        let base_cold = AdmittedBaseClosure::stage_compiled_modules(
            &root.join("staged_cold"),
            &snap_cold,
            &[("X86_64RegAllocSem", olean_bytes)],
        )
        .expect("cold base");

        // Authenticated cache path
        let raw_cache = root.join("raw_caller_cache");
        fs::create_dir_all(&raw_cache).expect("mkdir raw_cache");
        fs::write(raw_cache.join("X86_64RegAllocSem.olean"), olean_bytes)
            .expect("write cached olean");
        let mut pins = BTreeMap::new();
        pins.insert("X86_64RegAllocSem".to_string(), olean_pin);

        let snap_cached = SourceSnapshot::materialize_from_bytes(
            &root.join("src_cached"),
            &[("X86_64RegAllocSem.lean", sem_bytes)],
        )
        .expect("cached snapshot");
        let base_cached = AdmittedBaseClosure::stage_authenticated_cache(
            &root.join("staged_cached"),
            &snap_cached,
            &raw_cache,
            &pins,
            &["X86_64RegAllocSem"],
        )
        .expect("authenticated cache base");

        assert_eq!(
            snap_cold.source_closure_blake3(),
            snap_cached.source_closure_blake3()
        );
        assert_eq!(
            base_cold.base_closure_blake3(),
            base_cached.base_closure_blake3()
        );
        let subj = sample_subject();
        assert_eq!(
            subj.claim_id(snap_cold.source_closure_blake3()),
            subj.claim_id(snap_cached.source_closure_blake3())
        );

        // LEAN_PATH contains ONLY [fresh_out_dir, staged_base], NEVER raw_cache!
        let fresh_out = root.join("fresh_out");
        let lean_paths = base_cached.lean_path_entries(&fresh_out);
        assert_eq!(lean_paths, vec![fresh_out, root.join("staged_cached")]);
        assert!(!lean_paths.contains(&raw_cache));

        // Substituted .olean byte MUST fail closed with E_RELEASE_BASE_TAMPERED
        let mut tampered_bytes = olean_bytes.to_vec();
        tampered_bytes[0] ^= 0xFF;
        fs::write(raw_cache.join("X86_64RegAllocSem.olean"), &tampered_bytes)
            .expect("write tampered olean");
        let err = AdmittedBaseClosure::stage_authenticated_cache(
            &root.join("staged_tampered"),
            &snap_cached,
            &raw_cache,
            &pins,
            &["X86_64RegAllocSem"],
        )
        .expect_err("tampered cached .olean must fail closed");
        assert_eq!(err.code, "E_RELEASE_BASE_TAMPERED");

        cleanup_ro_dir(&root);
    }

    #[test]
    fn prepopulated_staging_dir_rejected_fail_closed() {
        let root = fresh_temp_dir("nonempty_staging");
        let sem_bytes = b"-- X86_64RegAllocSem v1";
        let olean_bytes = b"COMPILED_OLEAN_PAYLOAD_V1";
        let olean_pin = blake3::hash(olean_bytes).to_hex().to_string();

        // 1. Pre-populated SourceSnapshot dir must fail closed with E_RELEASE_STAGING_NOT_EMPTY
        let dirty_src = root.join("dirty_src");
        fs::create_dir_all(&dirty_src).expect("mkdir dirty_src");
        fs::write(dirty_src.join("stray.lean"), b"-- stray").expect("write stray");
        let err = SourceSnapshot::materialize_from_bytes(
            &dirty_src,
            &[("X86_64RegAllocSem.lean", sem_bytes)],
        )
        .expect_err("pre-populated snapshot dir must fail closed");
        assert_eq!(err.code, "E_RELEASE_STAGING_NOT_EMPTY");

        // Fresh snapshot succeeds
        let snap = SourceSnapshot::materialize_from_bytes(
            &root.join("clean_src"),
            &[("X86_64RegAllocSem.lean", sem_bytes)],
        )
        .expect("fresh snapshot succeeds");

        // 2. Pre-populated stage_compiled_modules dir must fail closed
        let dirty_base = root.join("dirty_base");
        fs::create_dir_all(&dirty_base).expect("mkdir dirty_base");
        fs::write(dirty_base.join("stray.olean"), b"STRAY").expect("write stray olean");
        let err = AdmittedBaseClosure::stage_compiled_modules(
            &dirty_base,
            &snap,
            &[("X86_64RegAllocSem", olean_bytes)],
        )
        .expect_err("pre-populated base dir must fail closed");
        assert_eq!(err.code, "E_RELEASE_STAGING_NOT_EMPTY");

        // 3. Pre-populated stage_authenticated_cache dir must fail closed
        let raw_cache = root.join("raw_cache");
        fs::create_dir_all(&raw_cache).expect("mkdir raw_cache");
        fs::write(raw_cache.join("X86_64RegAllocSem.olean"), olean_bytes)
            .expect("write cached olean");
        let mut pins = BTreeMap::new();
        pins.insert("X86_64RegAllocSem".to_string(), olean_pin);
        let err = AdmittedBaseClosure::stage_authenticated_cache(
            &dirty_base,
            &snap,
            &raw_cache,
            &pins,
            &["X86_64RegAllocSem"],
        )
        .expect_err("pre-populated authenticated cache staging dir must fail closed");
        assert_eq!(err.code, "E_RELEASE_STAGING_NOT_EMPTY");

        cleanup_ro_dir(&root);
    }
}
