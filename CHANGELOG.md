# Changelog

All notable changes to **Noble (`OnixResearch/noble-lang`)** are documented in
this file.

> **Research Preview:** Noble is an active research preview. All milestone
> entries below distinguish formal proofs (`Lean 4.35` triple-kernel, `Verus`)
> from empirical silicon runs (`ObservedRun`) and unproved research kernels. See
> [`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md) and
> [`docs/vault/37-proof-claims-and-release-evidence.adoc`](docs/vault/37-proof-claims-and-release-evidence.adoc).

---

## [Unreleased] — Public Release Preparation & 100x Moonshot Wave (2026-12-18)

### Added
- **Open-Source Release Governance:** Added `LICENSE` (Apache-2.0, Copyright
  2026 OnixResearch), consolidated `NOTICE` (preserving Anthropic PBC Rattle
  `x86-model`, Intel XED, Lean 4, BLAKE3, and NIST/IETF standard notices),
  `SECURITY.md`, `CONTRIBUTING.md`, `CHANGELOG.md`, and workspace
  `license = "Apache-2.0"` in `Cargo.toml`.
- **Freestanding Zero-Libc ISO C89 Full CIC Typechecker (`stage0_cic`, `35c3948b`):**
  Implemented `tools/noble-stage0-check/stage0_cic.{h,c}` (`M2-Planet`-compatible
  strict ISO C89, zero `malloc`, zero recursion, zero libc, `0` undefined
  symbols in freestanding mode) with full iterative CIC replay (`whnf`,
  `is_def_eq`, `infer_type`, universe algebra, `Axiom`/`Def`/`Thm`/`Opaque`/
  `Quot`/`Ind`/`Ctor`/`Rec`, strict positivity, and `Prop -> Type` large-elim
  guards), unconditionally wired into `s0_verify_nld1` with `18/18` differential
  parity against Rust `NoStdLeanKernel` on real Lean 4.35.0 exports and `16`
  adversarial forged-proof rejections under ASAN+UBSAN.
- **Direct Lean 4.35 → `NLD1` Exporter & Forward-Only `BaseProfileAllowlist` (`963eb186`):**
  Added standalone untrusted `tools/noble-nld1-export/DirectNld1Export.lean`
  (pure-Lean BLAKE3-256 + `--base-module`/`--base-roots` binary delta emission
  bypassing `leanexport` NDJSON, `0` LOC added to `crates/noble-pcc/src/`), and
  producer-agnostic forward-only `ProducerLeanVersion >= 4.35.0`
  (`E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION`) + `BaseProfileAllowlist` in
  `crates/noble-verify-core/src/binary_delta_export.rs`.
- **Equation-Based CFG & RegAlloc Witness Validator (`c16d61d3`):**
  Added `verification/gpu-lower/proofs/NobleCfgRegAllocValid.lean` (Leap #1 / D2)
  and MIR witness emitter in `crates/noble-lower/src/native_refine_bridge.rs`.
- **Isolated Non-TCB x86-64 Differential Oracle (`tools/x86-oracle-ci/`, `1f007d8c`):**
  Shimmed the 149-module Apache-2.0 `x86-model` decoder, `portableEncodings`,
  and single-instruction general/SIMD step subset onto Noble's single pinned
  Lean 4.35.0 toolchain strictly outside the TCB (`0` TCB LOC) with compile-time
  manual-only lock (omitting `X86.Chip.*` and `Profile.with*` combinators),
  `948/948` instructions Intel==AMD differential parity across 6 Noble kernels,
  and `15/15` fail-closed negative controls (including AMD erratum `1339` EVEX
  leniency).
- **Rattle Wave 1 & Wave 2 Adoptions (`57ca770d`, `65ac561c`, `c40e9f37`, `5209f1c1`):**
  - *A1/A2 (`57ca770d`):* AMD Zen 5 silicon quirk & errata ledger
    ([Vault #66](docs/vault/66-rattle-adoption-and-zen5-hardware-errata-ledger.adoc)),
    `MFENCE; WRPKRU; MFENCE` PKU store-buffer drain proofs in
    `X86_64HardeningSem.lean`, AMD `loadPassesWalk` / split-TLB / erratum `1718`
    proofs & disclosures in `X86_64PageTableTsoSem.lean`, and CPUID-gated
    AVX-512VL masked-EVEX `PROT_NONE` fuzzing with honest `/proc/cpuinfo`
    microcode fallback in `tools/noble-crypto-so/zen5_prot_none_fuzz.c`.
  - *A3/A8 (`65ac561c`):* Gate 15 whole-library Lean anti-bypass & import-graph
    lint (`cargo xtask check-tcb-hygiene` `15/15`) and Twin-Spec/Checked-Emitter
    skill playbook.
  - *A6/D6/D9 (`c40e9f37`):* `plain-way` CI gate, Verus-proved open-addressing
    `KExprArena`, and zero-cost `UnfoldObserver`.
  - *A7/D7 (`5209f1c1`):* Read-only `noble-witness-check --show` audit view and
    DAG-parallel `NoStdLeanKernel` with `Schedule::Chaos` parity.
- **100x Compiler, Store, Lifter & Flagship Eval Enhancements (`b9a9fb26`, `b76f9beb`, `81dd5258`, `596b263c`):**
  - `D1`/`D3`/`D8` (`b76f9beb`): `shared_ra` region-tree spill DP, phase-1 hold
    + pre-wrap alias guards, and wave-ordered PGO inlining in `noble-lower`.
  - `D4` (`596b263c`): `VerifiedLeafAsm` market attachment and compositional
    `.nsto` DAG stack/CT composition in `crates/noble-store-core`.
  - `D10` (`b9a9fb26`): Erased `@cut`/`@model` hints, `--dialect=checked`
    scaffolding, and `--only DevDiagnostic` in `tools/noble-rust-to-nssa/`.
  - Flagship Eval (`81dd5258`): `adler32_swar.nssa` (honestly marked
    `UNPROVED IN LEAN`), `AgentEvalRuntime` E2E verification, and C11/Rust
    verified stdlib KAT suite.
- **Honest Research Preview Framing (`c0428fac`):** Framed `README.md`
  explicitly as a Research Preview and reconciled live metrics.
- **Generated README Figures (`cargo xtask readme`):** The TCB line counts,
  Verus pin counts and `.lean` file count in `README.md` now sit in marked
  regions that `cargo xtask readme` renders from the tree. `cargo xtask readme
  --check` fails on a stale, malformed, unknown or missing region and runs as
  its own CI job (`generated-docs-gate`).

### Security & Audits
- **Shift-left audit fixes F1 to F7 ([Vault 69](docs/vault/69-shift-left-audit-f1-f7-fixes.adoc)):**
  - *F1:* `BareMetalAdmissionLoader::verify_raw_code_image` is now
    `verify_unadmitted_raw_code_image`, compiled only in tests and under the
    new `noble-embed` feature `unadmitted-raw-images` (the zero-trust demo).
    Default builds stage bare-metal code only from `NpkgV3Admitted`.
  - *F2:* The C header's integrity-only loaders are `noble_npkg_open_unadmitted`
    and `noble_npkg_open_nld1_unadmitted`; `noble_npkg_check_integrity` maps
    nothing. `noble_abi_verify_npkg_nld1` reports `admitted = 0`. The SDKs'
    `load_verified_npkg*` / `loadVerifiedNpkg*` are now `load_unadmitted_npkg*`
    / `loadUnadmittedNpkg*`. `verify-and-run.sh` executes nothing unless passed
    `--run-unadmitted-demo`.
  - *F3:* Gate 17 reads Rust with a literal-aware lexer, attributes a site to
    the function whose body contains it, scans examples, ratchets
    `wx_seal_rx_after_verify`, `wx_mark_tlb_flushed` and `from_audited_os_port`,
    keeps the two new features out of other manifests, and ledgers every non-Rust
    source naming `PROT_EXEC`.
  - *F4:* `SealedExecRegion::from_audited_os_seal` and
    `ExecRegionId::from_audited_os_port` need the `audited-os-exec-port`
    feature (only `noble-verify-abi`). The bare-metal and foundry TLB-flushed
    transitions take a seal's `IcacheFlushWitness`; `wx_seal_rx_for_admitted`
    replaces the admission boolean with `&NpkgV3Admitted`.
  - *F5:* Every seal site maps only the host architecture's code
    (`NpkgV3StructuralView::native_exec_image`); other ISAs' bytes become trap
    filler and a package without host code is refused
    (`E_NPKG_V3_EXEC_ARCH_ABSENT`).
  - *F6:* Fleet provenance is per `(ISA, symbol)`. `MachineByteCodeBound` comes
    only from `derive_provenance_tier` over an `NpkgV3CodeBound` replay of that
    slice; the catalog records x86-64 byte proofs as a ceiling.
  - *F7:* `noble-witness-check` `.npkg` verdicts report `unverified_text_bytes`
    as the whole `exec_text` while `verified` is false, and symbol coverage as
    the new `uncovered_text_bytes`. Consumers that read the old 0 as coverage
    (`noble-execd`, `noble-iroh-store`, `noble-agent-firewall`, `noble-pack
    verify`, the RSI factory, `evidence_transport`, `verify-and-run.sh`) now
    check what they mean: proof-requiring paths require
    `unverified_symbol_bytes() == 0`.

---

## [v2.0 Research Preview] — 100x Swarm Pillars, Pass-4 Audit & Post-v2 Extensions (2026-12-17)

Ref: [Vault #65 (`f0630a4f`)](docs/vault/65-noble-v2-100x-swarm-and-adversarial-audit.adoc),
commits `e2f8da39`–`1df57675`.

### Added
- **Pillar #1 — FastVC Proof Factory (`bae7a18e`, `e514a436`, `ceeeb60d`):**
  Extended Verus `#![no_std]` `crates/noble-pcc-elf-core/src/vc_cert_checker_core.rs`
  with `LiaFarkas`, `BvCongruence`, `SliceDisjointFrame`, and `LoopInvInduct`;
  proved universal soundness and 6 fail-closed counterexamples in triple-kernel
  Lean 4.35 `NobleFastVcSound.lean`; built closed-loop `.nssa -> FastVC -> Lean`
  synthesizer (`vc_cert_solver.rs`, `vcgen_synth.rs`).
- **Pillars #1 + #4 — `NobleNativeRefineExt3` + Verified E-Graph Superopt & AVX2 SIMD (`48fa4196`, `69e3fc11`):**
  Proved compositional `call_sw`, subword/big-endian/`bswap`/`rol`/`imul-imm32`,
  and AVX2 4×u64 refinement (`vpaddq`/`vpxor`/`vpshufb`) in triple-kernel
  `NobleNativeRefineExt3.lean`; added bounded deterministic e-graph MIR
  superoptimizer (`superopt.rs`) and 4-lane AVX2 vectorizer (`simd_kit.rs`) with
  `14,192+` live Zen 5 `PROT_NONE` calls (`0` mismatches).
- **Pillar #2 — Minimal Zero-Glue `#![no_std]` Admitter & Self-Hosted `.nssa` Kernels (`6265b859`, `d348ac01`, `20f81b7c`):**
  Added standalone `tools/noble-pcc-self/` (`1,477` prod LOC `< 1,500`, backed
  solely by `noble-pcc-elf-core`), self-hosted `.nssa` admitter kernels with
  `266` 3-way differential parity cases, 2-compiler DDC Stage0 support, and
  `workflows/noble-minimal-tcb.ncl`.
- **Pillar #3 — Sub-2 ms AI `eval()`, Verified C-ABI Stdlib & Rust/C→`.nssa` Lifter (`1a3722b8`, `f6c1e40e`, `aa3eb9c5`–`504b1883`):**
  Added proof-carrying `AgentEvalRuntime` (`tools/noble-execd/src/agent_eval.rs`),
  drop-in verified C-ABI stdlib (`examples/verified-stdlib/`), and upgraded
  `tools/noble-rust-to-nssa/` with `@requires`/`@ensures`/`@invariant`,
  short-circuit `&&`/`||`, structured early return, `if/else-if/else`, lexical
  shadowing, `@ct` masking, and `eval-json` CLI verification.
- **Pillar #4 — PVH Unverified-C Shrink & ZK-AIR / ZK-STARK Backend (`cb28313c`, `32f4acf8`, `1df57675`):**
  Added `kernels/nssa2/pvh_tcp_arp_tx.nssa` (`-960 B` equal-`-O2`
  `unikernel_net.o` `.text` shrink behind `-DNOBLE_VERIFIED_TCP_ARP_TX`), and
  pure-Rust Goldilocks (`p = 2^64 - 2^32 + 1`) batched-FRI ZK-AIR backend
  (`crates/noble-lower/src/zk_air_emit.rs`, triple-kernel `NobleZkAirSem.lean`),
  subsequently upgraded to 128-bit `Fp2` ZK-STARK with blinding, 2-limb mod
  `2^64`, and LogUp/permutation RAM.
- **Pillar #5 — Permissionless `spec_id` Superoptimization Market, `bao-tree` & Live W^X Hot-Swap (`e2f8da39`, `6d2fe788`):**
  Added `#![no_std]` `crates/noble-store-core/src/spec_market.rs`, O(log N)
  4 KiB BLAKE3 `bao-tree` streaming verifier (`tools/noble-iroh-store/`),
  zero-RX-leak `SpecHandle` W^X hot-swap (`crates/noble-embed/`), and
  `workflows/noble-spec-superopt-market.ncl`.
- **Post-v2.0 Research Preview Extensions (`badecd22`, `51115176`, `2fd2ffca`):**
  Added `noble-eval-mcp` JSON-RPC 2.0 server, quantized int8/int4 GEMV +
  Q16.16 RWKV-WKV tensor lowering with 4-kernel Lean numerical error bounds,
  and `noble-foundry` closed loop with 11/11 standards bridge.

### Security & Audits
- **Pass-4 Adversarial Red-Team Audit & Re-Audit (`f0630a4f`):** Independent
  2-track audit surfaced `15` P0 and `16` P1 findings; 6-track parallel
  remediation closed 100% with type/proof-level fixes and exploit regressions;
  independent re-audit verified **`0` open P0, `0` open P1**.

---

## [v1.0 Research Preview] — Multi-ISA `.npkg` v3, Pass-3 Audit & Unified Release Gate (2026-12-17)

Ref: [Vault #64 (`5309276b`)](docs/vault/64-v1-production-readiness-audit-and-release-gate.adoc).

### Added
- **`.npkg` v3 Container, Embedded `#![no_std]` CIC Replay & Stage0 C89:**
  Embedded per-symbol `NLD1` proofs (`NPTB` 1-to-1 bijection + zero unverified
  RX gaps), unconditional `NoStdLeanKernel` CIC replay with mandatory consumer
  statement binding before `mprotect(RX)`, `DEV_CI_LMS_PUBKEY_BLAKE3`
  fail-closed rejection across all production loaders/verifiers/SDKs/Stage0,
  air-gapped SP 800-208 `H10×H10` key ceremony (`tools/noble-human-signer/`,
  `docs/KEY_CEREMONY.md`), keyless `noble-pinned-spec-manifest/v2` pins, and
  freestanding zero-libc ISO C89 Stage0 verifier (`tools/noble-stage0-check/`).
- **Multi-ISA Targets, FPGA RTL & Browser WASM:**
  Bidirectional Adapted LAP across `x86_64`, `aarch64`, and `riscv64`
  (`crates/noble-isa-lap/`, `Aarch64NativeRefine.lean`,
  `Riscv64LowerRefinement.lean`), Lattice ECP5 FPGA formal equivalence from
  pre-synth through post-bitstream decompilation (`T1_RTL_HARDWARE`,
  `workflows/noble-rtl-equiv.ncl`), and pure-Rust `wasm_emit.rs` + Verus
  `wasm_interp_core` (`T2_PORTABLE_BYTECODE`).
- **Verus `#![no_std]` TCB Core, Triple-Kernel Flake Gate & Standards Dossiers:**
  `cargo xtask verify-verus` (`2,242` verified at `v1.0` gate, `0` errors,
  `49/49` Verus/Vermilion modules), `46` exported Nix flake checks
  (`nanoda_bin` 8 MiB + `con-ron --verified --jobs=1` +
  `leanchecker-paranoid --fresh`, `0` native axioms), `11/11` canonical
  RFC/FIPS/SP-800/ITU-T standards dossiers (`NobleStandardsSpecLib.lean`),
  Mantle (`Snix`/`Casita`) store compatibility + `.nsto` DAG linker
  (`crates/noble-store-core/`), pure-Rust `xtask/` automation, unified `noble`
  CLI (`crates/noble-tools/`), standalone AI Agent MCP Firewall
  (`tools/noble-agent-firewall/`), and unified clean-tree certification DAG
  (`workflows/noble-v1-release-gate.ncl`).

### Security & Audits
- **Pass-3 Adversarial Red-Team Audit & 6-Track Remediation (`5309276b`):**
  5-track independent read-only audit + 6-track remediation + 2-track
  independent re-audit closed to **`0` open P0, `0` open P1** (`diff-fuzz-5-verifiers`
  `250/250` PASS, `0` divergences).

---

## [v0-final] — Foundational PCC Baseline & PVH Unikernel (2026-12-01)

Ref: git tag `v0-final` (`bf3f4403`),
[Vault #02](docs/vault/02-audit-postmortems-and-tcb-invariants.adoc).

### Added
- **Foundational PCC TCB Invariants (`GPU-HW-45`..`GPU-HW-54`):**
  Deleted producer-supplied Lean proof tactics in favor of data-only witnesses
  and consumer-owned theorem statements; bound symbols via ELF64 `PT_LOAD` /
  `DT_SYMTAB` loader views; enforced pinned `lean 4.35.0`, `libleanshared.so`,
  `leanexport`, `nanoda_bin` (strict 8 MiB stack), and `leanchecker-paranoid`.
- **Cloud Hypervisor PVH VirtIO 1.0 Unikernel:**
  Verified `resp_index_lf_avx512` load-bearing scanner with stub-ablation and
  W^X fault controls (`1.01M req/s`, `22.1 ms` boot on Cloud Hypervisor).
- **Waist Transition:** Archived legacy pre-NSSA concatenative Noble v0
  (`proofs/m2..mc2`, `specs/README.md`) in favor of the pure `.nssa` waist.
