# Fat Multi-Arch `.npkg` v3 Fleet Security TCB Bundles & Anti-Lockout Admission

## ADDED Requirements

### Requirement: FLTTCB-WIRE-01
r[FLTTCB-WIRE-01]

Every Fleet Security TCB bundle MUST be distributed exclusively as a fat multi-arch (`x86_64` + `aarch64`) `.npkg` v3 container (`NPKG\x03\x00\x00\x00`, `FLAG_FAT_MULTI_ISA`, mandatory 1-to-1 `NPTB` `(isa_slice, exported_symbol) -> NLD1` proof table), authenticated by NIST SP 800-208 `LMS/HSS-SHAKE256` (or out-of-band `noble-pinned-spec-manifest/v2`) and 4-level BLAKE3 identity (`spec_id`, `contract_id`, `abi_id`, `impl_cert` bound to `artifact_blake3` and `stack_bound`), backed by producer-side triple-kernel Lean 4.35 verification (`nanoda_bin` 8 MiB stack + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`), and admitted in-process via Verus-verified `#![no_std]` `NoStdLeanKernel` `NLD1` replay (`~1.5 ms` baseline) with consumer-owned statement binding BEFORE `mmap`/`mprotect(PROT_READ | PROT_EXEC)`. Fleet loaders MUST fail closed on unverified `.unpkg` (`UNPK\x01\x00\x00\x00`, `E_UNPKG_NOT_NPKG` / `E_UNPKG_EXECUTION_FORBIDDEN`), legacy v1/v2 containers (`E_NPKG_LEGACY_UNREPLAYED_RETIRED`), missing `NLD1` deltas (`E_NPKG_V3_MISSING_EMBEDDED_NLD1`), unbound statements (`E_NPKG_V3_UNBOUND_STATEMENT`), and CI dev LMS keys (`DEV_CI_LMS_PUBKEY_BLAKE3`, `E_RELEASE_DEV_KEY_FORBIDDEN` / `E_FLEET_DEV_KEY_FORBIDDEN`).

#### Scenario: FLTTCB-CASE-01 unverified .unpkg, dev LMS key, or compromised-key forgery fails closed before mmap(RX)

- GIVEN an `.unpkg` container (`UNPK\x01\x00\x00\x00`), a `.npkg` v3 signed with `DEV_CI_LMS_PUBKEY_BLAKE3`, OR a validly SP 800-208 LMS-signed `.npkg` v3 whose `x86_64` or `aarch64` machine bytes deviate by 1 instruction from `spec_id`
- WHEN presented to `noble-embed`, `noble-witness-check`, or `libnoble_verify_abi` under fleet security admission
- THEN admission fails closed before `mmap`/`mprotect(PROT_READ | PROT_EXEC)` with `E_UNPKG_NOT_NPKG` / `E_RELEASE_DEV_KEY_FORBIDDEN` / `E_NPKG_V3_REPLAY_FAILED`, and zero executable pages are mapped

### Requirement: FLTTCB-CRYPTO-01
r[FLTTCB-CRYPTO-01]

`noble-pack` and `verification/gpu-lower/proofs/` MUST produce and certify the fat (`x86_64` + `aarch64`) PQ & Constant-Time Crypto TCB `.npkg` v3 bundle (`fleet-crypto-tcb.npkg`) containing all 8 pure `.nssa` kernels under `kernels/crypto/` (`ml_dsa87_verify_gate.nssa`, `mlkem1024_ct_select.nssa`, `mlkem1024_ntt_fast.nssa`, `lms_verify.nssa`, `lms_ct_root_eq.nssa`, `chacha20_poly1305_aead.nssa`, `rfc8439_ct_verify.nssa`, `blake3_streaming_tree.nssa`), each with consumer-bound `spec_id` native refinement + constant-time DIT `NLD1` proofs for admission by `brittonr/aspen` (`IrohPeerMesh`/Vault) and `OnixResearch/mantle` (signed store verification).

#### Scenario: FLTTCB-CASE-02 aspen and mantle admit all 8 PQ/CT crypto symbols on both x86_64 and aarch64

- GIVEN `fleet-crypto-tcb.npkg` v3 containing `x86_64` and `aarch64` slices for all 8 `kernels/crypto/` symbols and consumer `expected_statements` from `brittonr/aspen` and `OnixResearch/mantle`
- WHEN verified via `#![no_std]` `NoStdLeanKernel` and exercised against NIST FIPS 203/204, SP 800-208 LMS, RFC 8439 AEAD, and BLAKE3 streaming KATs inside `PROT_NONE`-guarded RX pages
- THEN every `(isa_slice, symbol)` replays to `admitted: true, spec_verified: true, statement_bound: true` with zero cross-ISA credit transfer and zero secret-dependent branch violations

### Requirement: FLTTCB-GATE-01
r[FLTTCB-GATE-01]

`noble-pack` and `verification/gpu-lower/proofs/` MUST produce and certify the fat (`x86_64` + `aarch64`) Agent / MCP Egress & Compositor Auth TCB `.npkg` v3 bundle (`fleet-gatekeeper-compositor-tcb.npkg`) containing `kernels/gatekeeper/` (`agent_eval_admit.nssa`, `mcp_egress_filter.nssa`, `mcp_json_egress_gatekeeper.nssa`) and `kernels/os/` (`os_gpu_compositor_auth.nssa`, `os_cap_arena.nssa`), each carrying embedded triple-kernel-verified `NLD1` proofs for admission by `brittonr/tile` (`tile-hermit` compartments and `tile-wayland-smithay-adapter` BiometricPill / CommandHud focus integrity) and `tools/noble-agent-firewall/`.

#### Scenario: FLTTCB-CASE-03 tile-hermit egress smuggling and compositor caller-impersonation fail closed

- GIVEN `fleet-gatekeeper-compositor-tcb.npkg` v3 admitted via `NoStdLeanKernel` into `brittonr/tile`
- WHEN presented with (a) an RFC 8259 JSON-RPC MCP payload containing duplicate keys or `\uXXXX`-escaped traversal smuggling, or (b) an unauthenticated surface attempting to steal BiometricPill / CommandHud focus or forge a capability generation in `os_cap_arena`
- THEN `mcp_json_egress_gatekeeper` rejects the smuggled payload with `-6` (`E_DUPLICATE_KEY`) / deny verdict and `os_gpu_compositor_auth` / `os_cap_arena` rejects the forged focus/capability request fail-closed

### Requirement: FLTTCB-STORE-01
r[FLTTCB-STORE-01]

`noble-pack`, `tools/noble-sqlite/`, and `verification/gpu-lower/proofs/` MUST produce and certify the fat (`x86_64` + `aarch64`) Bao/Merkle CAFS & Proved Pure-`.nssa` SQLite `.npkg` v3 bundle set (`fleet-storage-sqlite-tcb.npkg` containing `kernels/os/os_bao_stream.nssa`, `kernels/os/os_merkle_cafs.nssa`, and `kernels/os/os_blake3_auth.nssa`, alongside fat `noble-sqlite` `.npkg` v3 `noble-sqlite-pure-nssa` linked from `kernels/sqlite/` with zero SQL/B-tree/WAL/VDBE logic in Rust or C) for admission by `OnixResearch/mantle`, `OnixResearch/onix-mesh`, and `brittonr/tile` to replace C `libsqlite3` and unproved CAS/Bao streaming code.

#### Scenario: FLTTCB-CASE-04 mantle, onix-mesh, and tile verify Bao/CAFS chunks and execute pure-.nssa SQLite without libsqlite3

- GIVEN `fleet-storage-sqlite-tcb.npkg` v3 and fat `noble-sqlite` `.npkg` v3 admitted via `NoStdLeanKernel`
- WHEN a tampered 4 KiB Bao chunk or mutated Merkle CAFS block is streamed and a SQLite WAL transaction executes through `sql_vdbe_root_exec` inside its 1 MiB `%world` arena
- THEN `os_bao_stream` / `os_merkle_cafs` / `os_blake3_auth` reject the tampered chunk fail-closed, `sql_vdbe_root_exec` commits valid SQL/WAL state without linking `libsqlite3`, and zero unproved `.unpkg` fallback is permitted

### Requirement: FLTTCB-DECISION-01
r[FLTTCB-DECISION-01]

`tools/noble-nostd-to-nssa/` MUST mechanically lower `#![no_std]` fleet security decision kernels (`molten-capability-authority-core`, `onixos-decision-core::generation_seal`, and `onix-mesh-core` lease non-escalation & drop validation) into canonical StoreWorld `.nssa` and fat (`x86_64` + `aarch64`) `.npkg` v3 (`fleet-decision-antilockout-tcb.npkg`), accompanied by triple-kernel-verified Lean 4.35 **Anti-Lockout Theorems** (`0` `sorry`/`axiom`/`native_decide`/`bv_decide`, axioms `⊆ [propext, Classical.choice, Quot.sound]`) embedded as `NLD1` proof deltas proving that across all admissible policy transitions, generation seals, and lease drops, four operator recovery/approval paths remain permanently reachable: (1) local TTY / NanoKVM console, (2) `onixos-rescue-iroh`, (3) offline FIDO2 slot, and (4) primary **iPhone (Apple Secure Enclave + Face ID)** `onix.mesh.lease.v1` approvals.

#### Scenario: FLTTCB-CASE-05 lockout-inducing policy transition or lease escalation is proved unreachable and rejected fail-closed

- GIVEN `fleet-decision-antilockout-tcb.npkg` v3 admitted via `NoStdLeanKernel` against the consumer's `AntiLockoutInvariant` `spec_id`
- WHEN evaluated on (a) a policy rotation or `generation_seal` update that attempts to revoke or sever local TTY/NanoKVM, `onixos-rescue-iroh`, offline FIDO2, or primary iPhone Secure Enclave/Face ID `onix.mesh.lease.v1` reachability, OR (b) an `onix-mesh-core` lease drop/renewal attempting privilege escalation
- THEN the proved compiled decision kernel rejects the lockout/escalation transition fail-closed, and any altered binary lacking a valid Anti-Lockout `NLD1` proof fails `NoStdLeanKernel` admission before `mmap(RX)`

### Requirement: FLTTCB-TCB-01
r[FLTTCB-TCB-01]

All Fleet Security TCB bundling, lowering, and proof work MUST keep `crates/noble-lower/` and `tools/noble-nostd-to-nssa/` strictly untrusted (`execution_admitted: false`, `source_verified: false`), MUST preserve all existing `noble-lang` TCB boundaries and CI gates (`check-tcb-hygiene` `16/16` including `noble-pcc <= 16,396` prod LOC, `check-zero-posix` `7/7`, `verify-verus` `0` errors with `100%` pinned obligations, `check-tcb-rule-ledger` `0` errors, `lean-core-uniqueness` `0` violations, `lap-constructor-audit` `0` violations, pure-sandbox `nix flake check --offline`), and MUST stamp honest `ResidualAssumption` disclosures (physical silicon/Zen 5 errata, host Linux kernel `mmap`/`mprotect`, pinned external verifier binaries, and physical NanoKVM/FIDO2/Apple Secure Enclave hardware) on every release receipt.

#### Scenario: FLTTCB-CASE-06 untrusted lowerer bug cannot admit unproved bytes and TCB hygiene ratchets hold

- GIVEN a simulated fault injected into untrusted `tools/noble-nostd-to-nssa/` or `crates/noble-lower/` and a full clean-tree CI audit run
- WHEN the generated `.npkg` v3 candidate is passed to `NoStdLeanKernel` and the repository is checked by `cargo xtask check-tcb-hygiene`, `check-zero-posix`, `verify-verus`, and `nix flake check --offline`
- THEN `NoStdLeanKernel` rejects the faulty output fail-closed before `mmap(RX)`, `noble-pcc` remains `<= 16,396` prod LOC, and all TCB hygiene, Verus, Zero-POSIX, and triple-kernel Lean gates pass with `0` violations
