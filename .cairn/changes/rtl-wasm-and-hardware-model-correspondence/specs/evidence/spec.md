# Mechanized spec dossier grounding and mandatory typed residual TCB assumptions

## ADDED Requirements

### Requirement: HWCORR-RESID-01
r[HWCORR-RESID-01]

Release `SpecDossier` records for formally specified protocols/algorithms MUST bind their frozen `spec_id` to a pinned mechanized Lean 4.35 specification theorem (retaining 100% dual-spec mutation kill rate as a mandatory pre-proof sanity check), and every `ClaimRegistry` entry and `ReleaseReceipt` MUST declare its non-dischargeable physical and external-tooling trust boundary using a non-empty closed `BTreeSet<ResidualAssumption>` enum.

#### Scenario: HWCORR-CASE-04 receipt omitting physical or external-binary residual assumptions rejected

- GIVEN a `ReleaseReceipt` or `ClaimRegistry` entry with an empty `residual_assumptions` set or omitting `PhysicalCpuSilicon` / `PinnedExternalVerifierBinaries` on a native Linux release target
- WHEN validated by `noble-pcc check-claim-registry`
- THEN validation fails closed rather than silently presenting external binaries or physical silicon as formally verified
