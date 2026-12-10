#![forbid(unsafe_code)]
//! Option A Release Receipt Authority (`crates/noble-pcc-legacy/src/release/receipt.rs`).
//!
//! `Serialize`-only v2 `ReleaseReceipt::from_evidence(&OptionAReleaseEvidence)` emitting the exact
//! `noble-pcc-release-receipt/v2` wire format revalidated by `noble_pcc::release::UntrustedReceipt`.

use serde::Serialize;

pub use noble_pcc::release::receipt::{
    compute_receipt_blake3, FormatValidatedUnreplayed, ReceiptDigestInput, ReleasePolicy,
    UntrustedReceipt, RELEASE_RECEIPT_DIGEST_DOMAIN, RELEASE_RECEIPT_SCHEMA,
};

use super::check::ReleaseEvidence;

fn hex32(bytes: &[u8; 32]) -> String {
    blake3::Hash::from_bytes(*bytes).to_hex().to_string()
}

/// Private-field, `Serialize`-ONLY Option A triple-kernel release receipt.
///
/// - NO `Deserialize`
/// - NO `Default`
/// - Minted SOLELY by `ReleaseReceipt::from_evidence(&ReleaseEvidence)`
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
    con_ron_sha256: String,
    con_ron_declarations_checked: usize,
    leanchecker_paranoid_sha256: String,
    axioms: Vec<String>,
    receipt_blake3: String,
}

impl ReleaseReceipt {
    pub fn from_evidence(evidence: &ReleaseEvidence) -> Self {
        let schema = RELEASE_RECEIPT_SCHEMA.to_string();
        let subject_kind = evidence.subject().kind_tag().to_string();
        let trust_model = evidence.trust_model().to_string();
        let artifact_blake3 = hex32(evidence.artifact_blake3());
        let claim_id = hex32(evidence.claim_id());
        let source_closure_blake3 = hex32(evidence.source_closure_blake3());
        let base_closure_blake3 = hex32(evidence.base_closure_blake3());
        let export_blake3 = hex32(evidence.export_blake3());
        let lean_binary_sha256 = evidence.lean_binary_sha256().to_string();
        let libleanshared_sha256 = evidence.libleanshared_sha256().to_string();
        let leanexport_sha256 = evidence.leanexport_sha256().to_string();
        let nanoda_sha256 = evidence.nanoda_sha256().to_string();
        let nanoda_stack_size_bytes = evidence.nanoda_stack_size_bytes();
        let con_ron_sha256 = evidence.con_ron_sha256().to_string();
        let con_ron_declarations_checked = evidence.con_ron_declarations_checked();
        let leanchecker_paranoid_sha256 = evidence.leanchecker_paranoid_sha256().to_string();
        let axioms = evidence.axioms().to_vec();

        let receipt_blake3 = compute_receipt_blake3(ReceiptDigestInput {
            schema: &schema,
            subject_kind: &subject_kind,
            trust_model: &trust_model,
            artifact_blake3: &artifact_blake3,
            claim_id: &claim_id,
            source_closure_blake3: &source_closure_blake3,
            base_closure_blake3: &base_closure_blake3,
            export_blake3: &export_blake3,
            lean_binary_sha256: &lean_binary_sha256,
            libleanshared_sha256: &libleanshared_sha256,
            leanexport_sha256: &leanexport_sha256,
            nanoda_sha256: &nanoda_sha256,
            nanoda_stack_size_bytes,
            con_ron_sha256: &con_ron_sha256,
            con_ron_declarations_checked,
            leanchecker_paranoid_sha256: &leanchecker_paranoid_sha256,
            axioms: &axioms,
        });

        Self {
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
            con_ron_sha256,
            con_ron_declarations_checked,
            leanchecker_paranoid_sha256,
            axioms,
            receipt_blake3,
        }
    }

    pub fn schema(&self) -> &str { &self.schema }
    pub fn subject_kind(&self) -> &str { &self.subject_kind }
    pub fn trust_model(&self) -> &str { &self.trust_model }
    pub fn artifact_blake3(&self) -> &str { &self.artifact_blake3 }
    pub fn claim_id(&self) -> &str { &self.claim_id }
    pub fn source_closure_blake3(&self) -> &str { &self.source_closure_blake3 }
    pub fn base_closure_blake3(&self) -> &str { &self.base_closure_blake3 }
    pub fn export_blake3(&self) -> &str { &self.export_blake3 }
    pub fn lean_binary_sha256(&self) -> &str { &self.lean_binary_sha256 }
    pub fn nanoda_sha256(&self) -> &str { &self.nanoda_sha256 }
    pub fn nanoda_stack_size_bytes(&self) -> u64 { self.nanoda_stack_size_bytes }
    pub fn leanchecker_paranoid_sha256(&self) -> &str { &self.leanchecker_paranoid_sha256 }
    pub fn con_ron_sha256(&self) -> &str { &self.con_ron_sha256 }
    pub fn con_ron_declarations_checked(&self) -> usize { self.con_ron_declarations_checked }
    pub fn receipt_blake3(&self) -> &str { &self.receipt_blake3 }
    pub fn axioms(&self) -> &[String] { &self.axioms }
}
