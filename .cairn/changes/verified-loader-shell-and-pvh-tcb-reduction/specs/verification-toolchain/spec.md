# Monotonic PVH unikernel unverified-text elimination

## ADDED Requirements

### Requirement: VLOAD-PVH-01
r[VLOAD-PVH-01]

Every PVH unikernel release build MUST monotonically reduce absolute loader-view `unverified_text_bytes` at equal compiler optimization flags (`UNIKERNEL_C_OPT_FLAG = "-O2"`, with replaced C fallbacks compiled out via `#ifdef`) strictly below `48,294 B` (RESP/VirtIO) and `6,623 B` (composed NVMe-auth), retire fixture-only storage/mesh placeholders from release profiles, and pass `noble-pcc check-coverage-gate --require-provenance` across both Cloud Hypervisor and QEMU KVM ELFs.

#### Scenario: VLOAD-CASE-03 equal-flag PVH coverage drops strictly below 48,294 B

- GIVEN updated Cloud Hypervisor 54.0 and QEMU 11.1.2 KVM PVH ELFs with verified `.nssa` network framing and KV reply formatting replacing `#ifdef`-removed C code at `-O2`
- WHEN audited by `noble-pcc check-coverage-gate --require-provenance`, live stub-ablation, and host + in-guest tamper controls
- THEN `unverified_text_bytes < 48,294 B` on both VMMs, stub ablation proves zero retained C fallback, and all host and in-guest tamper tests fail closed
