# Boot-measurement attestation boundary in PVH receipts

## ADDED Requirements

### Requirement: VLOAD-EVID-01
r[VLOAD-EVID-01]

PVH unikernel receipts MUST record host/VMM pre-boot ELF+PT verification (`HostPreBootVerified`), hardware/VMM measured-boot attestation (`HardwareRootAttested`), and in-guest boot self-measurement (`InGuestSelfMeasuredDiagnostic`) as strictly distinct fields so unverified in-guest boot code can never be reported as a hardware root of trust.

#### Scenario: VLOAD-CASE-04 in-guest self-measurement cannot satisfy hardware attestation gate

- GIVEN a PVH receipt containing `InGuestSelfMeasuredDiagnostic` without `HostPreBootVerified` or `HardwareRootAttested`
- WHEN evaluated by `noble-pcc` release policy checks requiring pre-boot or hardware-root verification
- THEN admission fails closed with an explicit attestation-level mismatch diagnostic
