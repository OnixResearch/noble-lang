//! Audit F6: a Fleet kernel slice is `MachineByteCodeBound` only when a code-bound replay bound
//! that exact `(ISA, symbol)` to its bytes under a consumer `DeltaCodeBinding`, and the catalog
//! holds a machine-byte proof for that ISA. The catalog alone certifies nothing.
//!
//! Uses the real Lean 4.35 code-bound fixture (`noble-code-bind-fixture`).

use noble_code_bind_fixture::{CodeBindFixture, X86_ZERO_RET_FORMS};
use noble_pack::fleet_bundles::{
    derive_provenance_tier, FleetBundleId, FleetKernelSpec, ProofProvenanceTier,
    FLEET_REQUIRED_ISAS,
};
use noble_pack::isa::{IsaProfile, TargetArch};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_replay_code_bound, verify_npkg_v3_structural_bytes,
    NpkgV3AdmissionPolicy, NpkgV3Auth,
};

const SYMBOL: &str = "noble_fleet_f6_probe";

fn probe_spec(symbol: &'static str, byte_proof_isas: &'static [TargetArch]) -> FleetKernelSpec {
    FleetKernelSpec {
        symbol,
        nssa_rel_path: "kernels/fleet/f6_probe.nssa",
        bundle: FleetBundleId::DecisionAntiLockoutTcb,
        required_isas: FLEET_REQUIRED_ISAS,
        consumer_repos: &[],
        byte_proof_isas,
        unbound_tier: ProofProvenanceTier::ModelOnlyUnlinked,
    }
}

#[test]
fn f6_byte_bound_tier_needs_a_code_bound_replay_of_that_slice() {
    let fix = CodeBindFixture::get();
    let fat = fix.fat_npkg_v3(X86_ZERO_RET_FORMS[0], SYMBOL);
    let structural = verify_npkg_v3_structural_bytes(&fat.bytes).expect("structural fat v3");
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: Some(*structural.exec_text_blake3()),
        expected_artifact_blake3: Some(*structural.artifact_blake3()),
    };
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fix.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &fat.statements,
        symbol_bindings: &fat.bindings,
        limits: fix.limits,
    };
    let code_bound = verify_npkg_v3_and_replay_code_bound(&fat.bytes, &auth, &policy)
        .expect("code-bound replay of both slices");

    let x86_proved = probe_spec(SYMBOL, &[TargetArch::X86_64]);
    // Catalog byte proof for x86-64 plus a code-bound replay of the x86-64 slice.
    assert_eq!(
        derive_provenance_tier(&x86_proved, IsaProfile::X86_64Baseline, Some(&code_bound)),
        ProofProvenanceTier::MachineByteCodeBound
    );
    // The AArch64 slice is code-bound too, but the catalog holds no AArch64 byte proof.
    assert_eq!(
        derive_provenance_tier(&x86_proved, IsaProfile::Aarch64Neon, Some(&code_bound)),
        ProofProvenanceTier::ModelOnlyUnlinked
    );
    // No replay exists for this profile (the package's x86-64 slice is `x86_64-baseline`).
    assert_eq!(
        derive_provenance_tier(&x86_proved, IsaProfile::X86_64Avx2, Some(&code_bound)),
        ProofProvenanceTier::ModelOnlyUnlinked
    );
    // No evidence at all.
    assert_eq!(
        derive_provenance_tier(&x86_proved, IsaProfile::X86_64Baseline, None),
        ProofProvenanceTier::ModelOnlyUnlinked
    );
    // Another symbol's replay is not evidence for this one.
    let other = probe_spec("noble_fleet_f6_other", &[TargetArch::X86_64]);
    assert_eq!(
        derive_provenance_tier(&other, IsaProfile::X86_64Baseline, Some(&code_bound)),
        ProofProvenanceTier::ModelOnlyUnlinked
    );
    // Byte proofs for both ISAs: both code-bound slices earn the tier.
    let both = probe_spec(SYMBOL, &[TargetArch::X86_64, TargetArch::Aarch64]);
    assert_eq!(
        derive_provenance_tier(&both, IsaProfile::Aarch64Neon, Some(&code_bound)),
        ProofProvenanceTier::MachineByteCodeBound
    );
}
