# Security Policy

> **Research Preview Notice:** Noble (`OnixResearch/noble-lang`) is an active
> **research preview** exploring proof-carrying machine-code containers
> (`.npkg`), minimal `#![no_std]` proof replay, and multi-target formal
> refinement. It is **not** a production-hardened release. Before relying on any
> artifact, review [`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md) and
> [`docs/vault/37-proof-claims-and-release-evidence.adoc`](docs/vault/37-proof-claims-and-release-evidence.adoc).

---

## 1. Threat Model & Verification Boundary

Noble separates **untrusted code generation** from **trusted admission and proof
checking** under Proof-Carrying Code (PCC):

- **Authentication, structural inspection, generic theorem replay, and
  behavioral certification are distinct checks.** A valid LMS/HSS signature or
  BLAKE3 pin authenticates bytes (`authenticated_unreplayed`); it does **not**
  prove behavior. Replaying a theorem without consumer-owned statement binding
  (e.g., `bytes = bytes`) is strictly `admitted: false, spec_verified: false`.
- **Consumer-owned statement authority:** Top-level theorem statements and
  `ReleaseReceipt`s are constructed and verified solely by the consumer TCB
  (`noble-pcc`, `noble-witness-check`, `noble-verify-core`, `noble-pcc-self`,
  and `noble-stage0-check`) — never supplied by an untrusted compiler, packer,
  or ELF note.

### In-Scope: TCB Soundness & Admission Authority (High / Critical)

We treat any bug that allows an unverified, tampered, misbound, or
policy-violating artifact to be admitted (`admitted: true`, `spec_verified: true`,
or promoted to `mprotect(PROT_READ|PROT_EXEC)`) as a high-priority security
vulnerability. In-scope TCB components are:

| Component | Role |
|---|---|
| `crates/noble-pcc-elf-core/` | `#![no_std]` Verus-verified ELF64/RV64 loader-view, `.npkg` v1–v3 / `NPTB` / `NFAT`, BLAKE3-256, SP 800-208 LMS/HSS, `#![no_std]` CIC kernel arena/level/whnf/ind/driver, FastVC checker, `tcb_parsers/*` |
| `crates/noble-ssa-ast/` | `#![no_std]` minimal `.nssa` parser/AST, alpha-normalized BLAKE3 Merkle hashing, `os_roles` |
| `crates/noble-verify-core/` | `#![no_std]` FIPS 202 / SP 800-208 LMS-HSS, `.npkg` v1–v3 verifier, `NLD1` binary delta parser & forward-only `BaseProfileAllowlist`, `NoStdLeanKernel`, Option B DAG C1 auditor |
| `crates/noble-pcc/` | Option-B-only TCB consumer, `LoaderImage`, consumer-owned statement builder, `bwrap`+`prlimit`+cBPF `seccomp` sandbox, parallel triple-kernel runner, tool-pin enforcement |
| `crates/noble-witness-check/` | Standalone zero-compiler-dep Option B / `.npkg` verifier CLI |
| `crates/noble-pcc-core/` | Optional `#![no_std]` Verus-verified static PVH 4-level page-table audit and OS/ceremony cores |
| `tools/noble-pcc-self/` | Minimal standalone zero-glue `#![no_std]` `.npkg` v3 admitter facade |
| `tools/noble-stage0-check/` | Freestanding zero-libc ISO C89 `.npkg` v1–v3 / `NLD1` verifier & full iterative CIC typechecker (`stage0_cic.c`) |
| `tools/noble-human-signer/` | Air-gapped SP 800-208 stateful HSS/LMS key ceremony & monotonic leaf-index barrier |
| `verification/gpu-lower/proofs/` | Trusted Lean 4.35 formal semantics modules (unsound machine/memory models, vacuous preconditions, hidden axioms, or mismatch between modeled ABI/bytes and admitted ELF slices) |

Examples of **in-scope TCB soundness vulnerabilities**:
- Bypassing consumer-owned statement binding so an unbound theorem or trivial
  self-equality earns `admitted: true` or `spec_verified: true`.
- ELF64 / `.npkg` v3 loader-view discrepancies (`PT_LOAD` vs. `PT_DYNAMIC` split
  views, `p_paddr != p_vaddr` physical aliasing on PVH images, unverified RX
  gaps, W+X segments, dynamic relocations, or `NPTB` bijection bypasses).
- `.olean` / `LEAN_PATH` shadowing, cold-build TOCTOU between source hashing and
  Lean compilation, custom tool-pin override bypassing strict `trust_model`, or
  weakening the 8 MiB `nanoda_bin` stack limit / triple-kernel checks.
- Soundness bugs in `NoStdLeanKernel` or `stage0_cic.c` (e.g., accepting forged
  `Axiom`/`Def`/`Thm`/`Ind`/`Rec` declarations, bypassing strict positivity,
  `Prop -> Type` large-elimination guards, or universe level checks).
- Cryptographic verification bypasses in BLAKE3-256, FIPS 202 SHAKE256, or
  NIST SP 800-208 LMS/HSS verification, or LM-OTS leaf reuse in
  `noble-human-signer`.
- Bypassing `DEV_CI_LMS_PUBKEY_BLAKE3` fail-closed rejection in any production
  loader, verifier, SDK, or market path.

### Out-of-Scope for Soundness: Untrusted Compilers & Experimental Quarantine

The following components sit **explicitly outside the soundness TCB**:

- **Untrusted compiler, exporters, and differential oracles:**
  `crates/noble-lower/`, `crates/noble-isa-lap/`, `crates/noble-ssa/` (full IR),
  `tools/noble-nld1-export/`, `tools/noble-rust-to-nssa/`, and
  `tools/x86-oracle-ci/`. Bugs in these components may cause crashes,
  miscompilations, or failed proof checks, which the TCB is designed to reject
  fail-closed. A compiler or emitter bug is only a security vulnerability if it
  causes an in-scope TCB verifier to **admit** an invalid artifact.
- **Experimental research quarantine (`crates/noble-research/`):**
  Contains opt-in unverified research prototypes (GPU/MLIR/MLX/RWKV-7/LSP and
  legacy helpers). Zero TCB crates depend on `crates/noble-research/`, and it
  carries no security or soundness guarantees.
- **Non-dischargeable `ResidualAssumption` boundaries** (disclosed in
  [`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md) §4 and
  [`docs/vault/66-rattle-adoption-and-zen5-hardware-errata-ledger.adoc`](docs/vault/66-rattle-adoption-and-zen5-hardware-errata-ledger.adoc)):
  - Physical CPU/FPGA silicon and microarchitectural side channels beyond the
    modeled `MicroArchObserver` DIT contract (including AMD Zen 5 errata
    `1566`/`1567`/`1617`/`1621`/`1718` and masked `/proc/cpuinfo` microcode).
  - Host OS kernel and sandbox substrate (Linux `mmap`/`mprotect`, `bwrap`,
    `prlimit`, cBPF `seccomp`, VMM isolation).
  - External BLAKE3/SHA-256-pinned verifier binaries (`lean 4.35.0`,
    `libleanshared.so`, `libInit_shared.so`, `leanexport`, `nanoda_bin`,
    `con-ron`, `leanchecker-paranoid`, `verus`).
  - FPGA P&R/bitstream tooling (`T1_RTL_HARDWARE`) and browser JS/WASM JIT
    engines (`T2_PORTABLE_BYTECODE`).

---

## 2. `DEV_CI_LMS_PUBKEY_BLAKE3` Policy

The deterministic test/CI `LMS_SHAKE_M32_H5` public key defined by
`TestLmsSigner::dev_ci_default()` in `crates/noble-tools/src/lms_signer.rs`
(and pinned in `DEV_CI_LMS_PUBKEY_BLAKE3` in
`crates/noble-verify-core/src/npkg_v3_core.rs`) has BLAKE3-256 digest:

```text
DEV_CI_LMS_PUBKEY_BLAKE3 = 68b037bd70adb2f75b65676800f5b6b3623852fc8398415276368cce70f54ad8
```

- **Zero trust:** This key is public, deterministic, and exists solely for
  reproducible CI and local testing. It must **never** be trusted in any
  production deployment.
- **Fail-closed firewall:** All production release profiles, loaders, verifiers,
  C99 headers, SDKs, `tools/noble-pcc-self`, `tools/noble-stage0-check`,
  `crates/noble-embed`, `crates/noble-store-core` (`spec_market`), and
  `tools/noble-execd` reject `DEV_CI_LMS_PUBKEY_BLAKE3` fail-closed
  (`E_RELEASE_DEV_KEY_FORBIDDEN` / `E_MARKET_DEV_KEY_FORBIDDEN`) unless an
  explicit non-production dev override flag is passed.
- **Real key custody & keyless mode:** Use either:
  1. **Mode A (Keyless BLAKE3 Pinning):** Exact per-symbol `spec_id`,
     `artifact_blake3`, and `exec_offset` pins in a consumer-controlled
     `noble-pinned-spec-manifest/v2` file, or
  2. **Mode B (Air-Gapped SP 800-208 `H10×H10` Ceremony):** Follow
     [`docs/KEY_CEREMONY.md`](docs/KEY_CEREMONY.md) using
     `tools/noble-human-signer/`. Because LMS/HSS is stateful, **never** restore
     `state.json` or `leaf_journal.ndjson` from a backup or VM snapshot.

---

## 3. Reporting a Vulnerability

Please report suspected TCB soundness bugs, cryptographic verification bypasses,
or sandbox escapes privately via GitHub Security Advisories:

- **Private disclosure:**
  `https://github.com/OnixResearch/noble-lang/security/advisories/new`

Please **do not** open public issues or pull requests for unpatched TCB
soundness or admission-bypass vulnerabilities.

### What to Include

1. Exact git commit SHA and affected component/file(s).
2. A minimal reproducer (`.nssa`, `.npkg`, `NLD1`, ELF64 input, Lean module,
   or Rust/C test) and exact command line used.
3. Observed vs. expected verdict fields (`admitted`, `spec_verified`,
   `independent_kernel_verified`, `trust_model`, error code), and confirmation
   that no `--allow-dev-ci-key` / `--allow-unpinned-*` dev override was enabled.
4. Impact assessment (e.g., forged proof admission, RX W^X bypass, signature
   forgery, or Lean kernel divergence).

### Response Expectations

Because Noble is currently a Research Preview, vulnerability triage is handled
on a best-effort basis without a paid bug bounty program. We aim to acknowledge
reports promptly, reproduce and classify confirmed TCB defects with
compile-time/type/proof-level fixes and fail-closed regression tests, and credit
reporters in the advisory and `CHANGELOG.md` upon coordinated disclosure.
