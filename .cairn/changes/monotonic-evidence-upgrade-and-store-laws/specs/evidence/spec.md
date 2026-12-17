# Proved antitone authority and monotone residual assumptions on repackaging

## ADDED Requirements

### Requirement: MONOEVID-REPACK-01
r[MONOEVID-REPACK-01]

Every evidence repackaging, container wrapping, and ledger composition step (`verify_repackage_monotone`, `BoundaryAuditLedger`) MUST execute a Verus-verified `#![no_std]` core proving antitone authority (`dst <=_auth src`) and monotone residual-assumption accumulation (`src.assumptions ⊆ dst.assumptions`) across arbitrary chains of adapters.

#### Scenario: MONOEVID-CASE-01 repackage amplification and assumption stripping refuted by proof

- GIVEN a source evidence record at `compilation_verified` carrying `PhysicalCpuSilicon` and `PinnedExternalVerifierBinaries`
- WHEN an adapter attempts to emit `spec_verified` or drop any residual assumption
- THEN `repackage_monotone_core` rejects the transition fail-closed, backed by `lemma_repackage_antitone_authority` and `lemma_compose_monotone_assumptions`
