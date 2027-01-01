# Noble

Noble is a research toolchain for proof-carrying machine code.

Kernels are written in Noble SSA (`.nssa`), a first-order IR with no raw pointers and no undefined behaviour. A compiler lowers them to native code, Lean 4 proofs about the exact emitted bytes are packaged with that code in a relocation-free container (`.npkg`), and a checker replays the proofs before any byte is mapped executable.

Only the checker is trusted, together with the statements and pinned definitions the consumer supplies. The compiler, the optimizer and whatever wrote the implementation sit outside the trusted computing base (TCB): a bug there can fail a build or produce a proof that is rejected, but it cannot get code admitted.

[Website](https://noble-lang.org/) · [Quick start](docs/QUICKSTART.md) · [Scope card](docs/SCOPE_CARD.md) · [Proof-claims audit](docs/vault/37-proof-claims-and-release-evidence.adoc)

> [!NOTE]
> **`v1.5.0` Production Toolchain.** Noble's `#![no_std]` TCB (`0` unverified Rust TCB LOC across 6 Verus-verified crates + `533`-LOC audited OS syscall shell, including Verus-verified `cic_soundness_core` and live `VerifiedCicByteArrayAdmissionWitness`), `.npkg` v3 code-bound admission (`DeltaCodeBinding`, native `ByteListLayout::Blake3ByteArrayRef` integrity-only O(1) replay at `148` CIC steps / `<0.31 ms` up to `128 KiB` in Rust + ISO C89 `stage0_cic.c`), automated `ucm prove --auto` & `--multi-isa` (`NobleRelEquivMultiIsa` verified relational equivalence + unified 3-ISA `x86_64`/`aarch64`/`riscv64` behavioral auto-prover on `NobleCanonicalIsaBase`, plus `NobleNativeRefineExt5`/`Ext6`), `noble evolve --synthesize --prove-admitted` autonomous AI/Z3 superopt Pareto foundry, first-class `.nsrc` structured frontend + live Z3 counterexamples in `noble ucm lsp`, 15 real `SPEC_VERIFIED_BEHAVIORAL_CANONICAL_ISA` drop-in kernels (`noble-crypto`/`noble-parse`/`noble-db-kernels` via `NobleCanonicalDropInPacks`, `5,055` live stack-poisoned silicon checks) + zero-install Verus `wasm_interp_core` playground, compact `NobleCanonicalIsaBase` multi-ISA base closure (`9,877` LOC — **7.46×** smaller than the legacy `73,695` LOC closure), PVH v1.3 decode/ABI (`NoblePvhV13ByteProof`, `25,740 B` `OptimizedLeaf`) + full `.nssa`-to-bytes functional refinement (`NoblePvhV13FunctionalRefineProof`, `41,719 B` `CanonicalLinkedPcc`), and zero-Nix Mantle-native manifests/DAG/pins (`mantle.ncl`, `mantle.devshell.ncl`, `mantle.dag.json`, `/mantle/store`-first Verus/Clang, `check-mantle-native` `5/5`, `nix_files_ceiling = 3`) are gated by `workflows/noble-v1-release-gate.ncl` (`nix eval`, `81` checks; full triple-kernel Lean 4.35 proofs across `292` `.lean` files). Keyless BLAKE3 exact-code pinning + `DeltaCodeBinding` proof replay admits code regardless of origin without requiring an LMS ceremony (optional SP 800-208 LMS/HSS signing is available for offline/CDN distribution). Every formal guarantee rests on explicit non-dischargeable hardware/OS boundaries — read the [scope card](docs/SCOPE_CARD.md) and [What is and is not proved](#what-is-and-is-not-proved) before relying on any artifact.

## How it works

```text
kernel.nssa ──▶ noble-lower ──▶ machine code ──▶ .npkg ──▶ checker ──▶ mmap(R+X)
                (untrusted)     + Lean proofs              (trusted)
```

1. **Source.** A kernel is a set of functions in Noble SSA: first-order, monomorphic and total. Buffers are passed explicitly and preconditions are declared inline.
2. **Compilation.** [`noble-lower`](crates/noble-lower/) emits x86-64 (including AVX2 and AVX-512), AArch64 and RV64 machine code, and WebAssembly. It is not trusted.
3. **Proof.** Semantics and proofs are plain Lean 4.35 in [`verification/gpu-lower/proofs/`](verification/gpu-lower/proofs/). Proof modules wired into the `flake.nix` checks are re-checked by three independent kernels: `nanoda_bin` (under an 8 MiB stack limit), `con-ron --verified --jobs=1` and `leanchecker-paranoid --fresh`.
4. **Packaging.** An `.npkg` is a single file with no relocations, no dynamic dependencies and no ELF interpreter, so a consumer maps it directly instead of calling `dlopen`. Version 3 embeds a proof for each symbol and can carry `x86_64`, `aarch64` and `riscv64` code side by side.
5. **Admission.** The consumer checks the container's BLAKE3 hashes, authenticates it against an LMS/HSS signature (NIST SP 800-208) or a pin on the code bytes, and replays the embedded proofs in an in-process `#![no_std]` Lean kernel against statements the consumer supplies. Each statement must reach a definition whose value is the symbol's exact bytes for that ISA, and the definitions it depends on must match a digest the consumer derived from its own specification build (a `DeltaCodeBinding`). Only then is the code mapped read-and-execute. Replay time grows with the proof: the Fleet deltas need 58k to 449k kernel steps each, and the often-quoted 1.5 ms is a 14-symbol microbenchmark of 16-byte stubs with trivial proofs.

This split is what lets optimizers and AI agents write the implementation. A specification is frozen and reviewed before implementation starts, and whatever produced the code, the checker decides whether it is admitted.

### Identity

Every artifact is content-addressed with BLAKE3-256 at four levels. The identifiers name the specification, contract and ABI an artifact claims; on the `.npkg` v3 admission path, the code binding ties each proof to one exact sequence of bytes per ISA.

| Layer | Identifies |
|---|---|
| `spec_id` | The behavioural specification, independent of target. Frozen in a spec dossier ([`crates/noble-spec-dossier/`](crates/noble-spec-dossier/)) before implementation. |
| `contract_id` | Types, ownership, capabilities and resource contract. Portable across targets. |
| `abi_id` | Target, calling convention, stack bound and permitted clobbers. |
| `impl_cert` | The verified machine-code artifact: its hash, checker, verification tier and residual assumptions. |

The exact hash inputs are specified in [`docs/architecture-and-roadmap.md`](docs/architecture-and-roadmap.md).

## A kernel

[`kernels/crypto/rfc8439_ct_verify.nssa`](kernels/crypto/rfc8439_ct_verify.nssa) compares a computed and an expected 128-bit Poly1305 tag and zeroes the output block on mismatch:

```text
@pre writable_const 0 64
@pre writable_const 1 64
fn rfc8439_ct_verify_exec(buf.u8 %tags, buf.u8 %out, %op: i64, %arg: i64) -> i64 {
  %c0 = const 0
  %c8 = const 8
  %c16 = const 16
  %c24 = const 24

  %comp_lo = buf.load.u64 %tags, %c0
  %comp_hi = buf.load.u64 %tags, %c8
  %exp_lo = buf.load.u64 %tags, %c16
  %exp_hi = buf.load.u64 %tags, %c24

  %x_lo = i64.xor %comp_lo, %exp_lo
  %x_hi = i64.xor %comp_hi, %exp_hi
  %diff = i64.or %x_lo, %x_hi

  let mut %rc = 0
  if %diff {
    buf.store.u64 %out, %c0, %c0
    buf.store.u64 %out, %c8, %c0
    %rc = const -33
  } else {
  }

  ret %rc
}
```

Its Lean development, [`NobleRfc8439Sem.lean`](verification/gpu-lower/proofs/NobleRfc8439Sem.lean), is stated over the 436-byte x86-64 image that `noble-lower` emits for this file. More kernels (crypto, parsers, search, OS and data structures) are in [`kernels/`](kernels/).

## Quick start

### Run packaged kernels from C

The consumer bundle includes `libnoble_crypto.npkg` (BLAKE3 compression, ChaCha20-Poly1305, and ML-KEM-1024 and ML-DSA-87 kernels), a standalone verifier, C headers and a demo. Using it needs `x86_64` Linux, `b3sum` and a C99 compiler, and the crypto kernels need a CPU with AVX2, BMI1, AVX-512F and AVX-512VL. It needs no Nix, Rust or Lean.

There is no tagged binary release yet, so build the bundle once from this repository:

```sh
nix develop
cargo xtask build-consumer-bundle     # writes dist/noble-v0.1-alpha-x86_64-linux-consumer.tar.gz and dist/BLAKE3SUMS
```

Then, in the directory that holds those two files:

```sh
b3sum -c BLAKE3SUMS
tar -xzf noble-v0.1-alpha-x86_64-linux-consumer.tar.gz
cd noble-v0.1-alpha-x86_64-linux-consumer
./bin/noble-pack verify-bundle
```

`bin/noble-pack verify-bundle` checks the packages with the bundled `noble-witness-check`, compiles the C demo with the system compiler, checks each package's integrity with the C loader, and confirms that a package with one flipped bit is rejected before any executable mapping is created. The checker reports these packages as `admitted: false` (their proofs are not bound to your statements or to these bytes), so by default nothing is executed; `./bin/noble-pack verify-bundle --run-unadmitted-demo` runs the demo's kernels anyway, labelled as unadmitted code. The C header's loaders are named for this: `noble_npkg_open_unadmitted`, `noble_npkg_open_nld1_unadmitted`, and in the SDKs `load_unadmitted_npkg` and `loadUnadmittedNpkg`.

To check a package against exact per-symbol pins instead of a signing key:

```sh
./bin/noble-witness-check verify-npkg \
  --npkg lib/libnoble_crypto.npkg \
  --pinned-spec-manifest pins/spec-pins.json
```

Pins that arrive in the same tarball as the code protect against corruption, not against whoever controls the download. Get them from a channel you trust.

### Replay the proofs

```sh
nix develop                      # pinned Rust, Lean 4.35 and the three proof kernels
nix flake check --offline -L     # Lean proof checks in the Nix sandbox, each re-checked by all three kernels
cargo test --offline -p noble-pcc --test option_b_reflective_cert_bench -- --nocapture
```

The last command runs one end-to-end three-kernel replay under the hardened sandbox (`bwrap`, `prlimit` and `seccomp`). The same toolchain can be built as a container image from [`tools/noble-release/Dockerfile.verifier`](tools/noble-release/Dockerfile.verifier). [`docs/QUICKSTART.md`](docs/QUICKSTART.md) covers both paths in full.

## What is and is not proved

Authenticating a package, replaying a theorem and proving what a shipped symbol does are three different checks. Noble reports them separately, and a package's own tier label (for example `T1_NATIVE_BYTES`) is a claim to check, not a result.

| Result | What it establishes |
|---|---|
| `authenticated_unreplayed` | The bytes match a pin or a signature. Nothing about behaviour. |
| `statement_checked_unadmitted` | The submitted proof exports also replay, but not against a statement the consumer bound. Not admission. |
| `compilation_verified` | The machine code is a correct translation of the `.nssa` program, for a statement the consumer built from the parsed source and the exact artifact bytes. |
| `spec_verified` | In addition, the program's result equals the independently pinned specification. For `.npkg` v3 this means the consumer's statement replayed and is about the symbol's exact bytes under definitions that match the consumer's pinned digest; `admitted` also needs a signature or a byte pin. Replay without a code binding reports `replayed_statement_bound_unadmitted`. |

Limits to keep in mind:

- **Coverage is per symbol and per target.** The number of symbols in a package is not a count of machine-code proofs, and evidence never transfers between symbols or between ISA slices.
- **Admission needs the consumer's statement and code binding.** `.npkg` v3 reports `admitted: true, spec_verified: true` only when consumer-owned statements and code bindings cover every symbol and the package is authenticated. The Fleet, SQLite and release-script flows bind statements only, so they report `replayed_statement_bound_unadmitted`. To certify each symbol's contract, supply trusted profiles, programs and exports to `noble_witness_check::option_b::certify_npkg_store_world`, or use `noble-witness-check certify-native-refine`. A missing receipt, an unmatched symbol or a digest mismatch stops certification. The rule is enforced at compile time: `verify_npkg_v3_and_admit` takes an `NpkgV3AdmissionPolicy` in which both maps are required fields, and only it returns `NpkgV3Admitted`, the type `noble-embed` needs to map code executable. That includes the bare-metal loader: its raw-bytes path exists only under the `unadmitted-raw-images` feature used by the zero-trust demo. A host maps only its own architecture's code from a fat package. Gate 17 of `cargo xtask check-tcb-hygiene` fails on any new admission call, statement-only replay, executable-memory seal, direct use of the Verus W^X core's boolean seal or unwitnessed TLB transition, or non-Rust `PROT_EXEC` source that is not on its reviewed list, and on any manifest that enables a feature compiling a weaker path. The loaders in the C header and the Python and Bun SDKs, and the pin-only NSTO hot-swap paths, map code that is not admitted and are named or ledgered as such ([Vault 69](docs/vault/69-shift-left-audit-f1-f7-fixes.adoc)).
- **One kernel is not three.** In-process replay by the embedded kernel reports `independent_kernel_verified: false`. Only the three-kernel replay sets it.
- **Preview keys are test keys.** The consumer bundle ships a CI development key for testing, which production loaders and verifiers reject. For real key custody, run the air-gapped ceremony in [`docs/KEY_CEREMONY.md`](docs/KEY_CEREMONY.md) or use pins.
- **Bounds are counts, not time.** Resource bounds are modelled instructions or steps and static stack bytes. They are not cycle-accurate worst-case execution times.
- **Constant time has preconditions.** The [composition theorem](verification/gpu-lower/proofs/NobleCtComposition.lean) covers terminating runs and requires private frames, the ABI and the callees' leakage contracts. A passing control-flow check on the caller does not discharge them.
- **The Fleet machine-byte proofs compose with external producers.** `FleetStoreWorldRefineProof.lean`, `FleetX86_64ByteProof.lean` (5/5 kernels: `onix_mesh_drop_fsm`, `rising_tide_promotion_gate`, `onixos_rescue_guard`, `aspen_quorum_auth`, `mantle_seal_verify`), and `NobleAarch64FleetByteProof.lean` are triple-kernel proved end to end from the `.nssa` programs and verbatim machine-code bytes down to the Fleet security models (including 1-byte tamper negative controls; `FleetX86_64ByteProof.lean` uses the local `execUnifiedMemAbi` helper over `X86_64MemSem.execMemInstr` with arbitrary `stackMem0`). Their security laws still check fields supplied by upstream producers (signature flags, nonces, digests, provenance masks), so quorum, attestation and anti-lockout claims compose with proofs about those producers (`quorum_auth_composed_with_verified_sig_producer`, `mantle_seal_verify_x86_composed_with_crypto_producers`).
- **Parser proofs cover arbitrary relocatable layouts.** `NobleFullParserUniversalRelocProof.lean` and `NobleFullParserSymbolicStepProof.lean` discharge the fixed-harness limitation for the shipped HTTP (`2,831 B`) and DNS (`1,180 B`) parsers via triple-kernel-verified direct symbolic-pointer `RALinkedState` stepping across arbitrary disjoint `RelocatableLayout`s (including aliasing negative controls); the earlier `dns_universal` and `http_universal` theorems remain fixed-harness witnesses.
- **The SQLite proofs simulate into shared `X86_64MemSem`.** `NobleSqliteMemSemBridgeProof.lean` and `NobleSqliteX86MemSemSimProof.lean` prove direct step-by-step (`stepX86Sql -> X86_64MemSem.execMemInstr`) and multi-step (`execX86MemAbi`) simulation from the 30-opcode SQLite semantics into Noble's shared `X86_64MemSem` model across all three verbatim shipped SQLite images (`86 B`, `150 B`, `163 B`), eliminating the extra trusted-semantics boundary (the three images are leaf kernels with `stackAlloc = 0` and zero `rsp` writes).
- **Some lowering paths remain unproved.** [`kernels/crypto/adler32_swar.nssa`](kernels/crypto/adler32_swar.nssa) is triple-kernel proved at the algorithmic/RFC 1950 level (`NobleAdler32SwarProof.lean`), on AVX-512 VNNI bytes (`NobleAdler32Avx512ByteProof.lean`, `987 B`), and on scalar SWAR x86-64 bytes (`NobleAdler32ScalarSwarByteProof.lean`, `1,183 B`, via `execUnifiedMemAbi` with arbitrary `stackMem0`); the [Levenshtein kernels](#byte-levenshtein-benchmark) remain outside release certification.

Every result also assumes things outside the Lean and Verus proofs:

- physical CPU and FPGA silicon, and microarchitectural side channels (cache, power, speculation) beyond the modelled leakage contract;
- the Linux kernel and the sandbox built on it (`mmap`, `bwrap`, `seccomp`);
- the pinned external binaries: Lean 4.35, `leanexport`, `nanoda_bin`, `con-ron`, `leanchecker-paranoid` and Verus;
- the FPGA toolchain (`yosys`, `nextpnr-ecp5`, `ecppack`) for RTL targets, and the browser's JavaScript and WebAssembly engines for `wasm32`.

Runs on real hardware and under QEMU are recorded as observations, not proofs. The [scope card](docs/SCOPE_CARD.md) has the full list, including the AMD Zen 5 errata Noble works around.

## Targets

| Target | Verification tier | Notes |
|---|---|---|
| `x86_64-linux` (AVX2, BMI1, AVX-512VL) | `T1_NATIVE_BYTES` | The consumer bundle ships 14 crypto and three parser symbols. |
| `aarch64` (NEON) | `T1_NATIVE_BYTES` | The consumer bundle ships BLAKE3 compression. |
| `riscv64` (RV64IM) | `T1_NATIVE_BYTES` | |
| `wasm32` | `T2_PORTABLE_BYTECODE` | The host or browser JIT is outside the TCB. |
| Lattice ECP5 FPGA | `T1_RTL_HARDWARE` | Formal equivalence from RTL through bitstream decompilation for four kernels. |

## Trusted computing base

Full proof replay on a hosted system trusts five Rust crates. The workspace forbids `unsafe` code.

| Crate | Role | Production LOC |
|---|---|---:|
| [`noble-pcc-elf-core`](crates/noble-pcc-elf-core/) | `#![no_std]`, no external dependencies, verified with Verus. ELF64 loader view, `.npkg` parsing, the embedded Lean kernel, BLAKE3 and LMS/HSS. | <!-- gen:loc.noble-pcc-elf-core -->239,576<!-- /gen --> |
| [`noble-ssa-ast`](crates/noble-ssa-ast/) | `#![no_std]` `.nssa` parser, AST and Merkle hashing. Depends only on `blake3`. | <!-- gen:loc.noble-ssa-ast -->2,366<!-- /gen --> |
| [`noble-verify-core`](crates/noble-verify-core/) | `#![no_std]` `.npkg` verifier, LMS/HSS, the Lean kernel driver and the frozen schemas. | <!-- gen:loc.noble-verify-core -->14,763<!-- /gen --> |
| [`noble-witness-check`](crates/noble-witness-check/) | Standalone verifier CLI. Does not depend on the compiler. | <!-- gen:loc.noble-witness-check -->4,287<!-- /gen --> |
| [`noble-pcc`](crates/noble-pcc/) | Consumer-side certification, the sandbox and the three-kernel runner. CI holds it under a ceiling of <!-- gen:loc.noble-pcc-ceiling -->0<!-- /gen --> unverified lines. | <!-- gen:loc.noble-pcc -->11,858<!-- /gen --> |
| **Total** | | **<!-- gen:loc.tcb-total -->272,850<!-- /gen -->** |

The first three crates (<!-- gen:loc.bare-metal-core -->256,705<!-- /gen --> lines) also build for bare-metal targets. Replay additionally depends on the pinned Lean base semantics: `NobleBaseDefs.lean` is <!-- gen:loc.lean-base-defs -->639<!-- /gen --> lines, the core base modules <!-- gen:loc.lean-base-core -->48,336<!-- /gen --> and their transitive import closure <!-- gen:loc.lean-base-closure -->73,695<!-- /gen -->.

Two smaller entry points exist for audits and constrained deployments:

- [`tools/noble-pcc-self/`](tools/noble-pcc-self/) is a `#![no_std]` `.npkg` v3 admitter facade of <!-- gen:loc.noble-pcc-self-code -->1,494<!-- /gen --> lines of code, not counting comments or blank lines, that depends only on `noble-pcc-elf-core`.
- [`tools/noble-stage0-check/`](tools/noble-stage0-check/) is a freestanding ISO C89 checker for `.npkg` containers and their proofs, with no libc dependency.

Outside the TCB:

- The compiler and its IR: [`noble-lower`](crates/noble-lower/), [`noble-ssa`](crates/noble-ssa/) (<!-- gen:loc.noble-ssa -->46,967<!-- /gen --> lines) and [`noble-isa-lap`](crates/noble-isa-lap/).
- Offline tooling such as [`tools/noble-nld1-export/`](tools/noble-nld1-export/).
- [`noble-pcc-core`](crates/noble-pcc-core/) (<!-- gen:loc.noble-pcc-core -->27,709<!-- /gen --> lines), an optional extension behind the `pvh-audit` feature that adds a Verus-verified page-table audit for PVH unikernel images.

The external verifier binaries are pinned by BLAKE3 in [`flake.nix`](flake.nix) and checked at run time in [`toolchain.rs`](crates/noble-pcc/src/pcc_elf/toolchain.rs). The crate line counts exclude `#[cfg(test)]` code and come from `cargo run --offline -p noble-ci-gates -- tcb-footprint-report`.

## Verification status

| Check | Result | Reproduce |
|---|---|---|
| Verus proofs of the `#![no_std]` core | 13,406 + 118 + 153 + 1,644 + 869 + 224 items verified, 0 errors; <!-- gen:verus.obligations-verified -->7,468/7,468<!-- /gen --> pinned obligations, <!-- gen:verus.spec-fns -->2,038<!-- /gen --> `spec_fns`, <!-- gen:verus.consts -->2,095<!-- /gen --> `pub const`s | `cargo xtask verify-verus` |
| Lean 4.35 proofs | <!-- gen:lean.files -->292<!-- /gen --> `.lean` files; no `sorry`, `native_decide` or `bv_decide`; axioms limited to `propext`, `Classical.choice` and `Quot.sound` | `nix flake check --offline -L` |
| Static TCB hygiene | 23/23 gates | `cargo xtask check-tcb-hygiene` |
| Bare-metal build of the core | 7/7 gates | `cargo xtask check-zero-posix` |
| Differential fuzzing across five verifiers | 250/250 cases, 0 divergences | `cargo xtask diff-fuzz-5-verifiers` |
| Frozen wire and container schemas | 9/9 golden fixtures | `noble schemas --json` |

Two adversarial review passes ("Pass-3" and "Pass-4") each ended with no open P0 or P1 findings. Findings and fixes are recorded in [Vault 64](docs/vault/64-v1-production-readiness-audit-and-release-gate.adoc) and [Vault 65](docs/vault/65-noble-v2-100x-swarm-and-adversarial-audit.adoc). A later audit found that `.npkg` v3 admission did not bind theorems to the shipped bytes; the fix and the one open item are in [Vault 67](docs/vault/67-npkg-v3-code-binding-audit-fixes.adoc), and [Vault 68](docs/vault/68-npkg-v3-typed-admission-shift-left.adoc) records how the fix is enforced by types and by Gate 17. A shift-left audit of that enforcement found seven gaps (raw bytes in the bare-metal loader, an integrity-only consumer path, Gate 17 blind spots, forgeable I-cache witnesses, other ISAs' code mapped executable, hand-typed Fleet provenance, a hard-coded byte count); [Vault 69](docs/vault/69-shift-left-audit-f1-f7-fixes.adoc) records the fixes and what remains open.

The line counts in the previous section and the Verus pin and Lean file counts in this table are generated. In this file's source they sit between `gen:` comment markers; `cargo xtask readme` rewrites them from the tree, and CI fails on `cargo xtask readme --check` when one is stale. The other results in the table are entered by hand from the runs that produce them.

## Repository layout

| Path | Contents |
|---|---|
| [`crates/`](crates/) | The Rust workspace: checker, compiler, store, embedding API and the `noble` CLI. |
| [`kernels/`](kernels/) | `.nssa` sources. |
| [`verification/`](verification/) | Lean 4.35 semantics and proofs. No `.olean` files are committed. |
| [`tools/`](tools/) | Standalone tools and harnesses kept outside the workspace. |
| [`examples/`](examples/) | C99 consumer demo, a verified C-ABI standard library, and Bun, Go and Python SDKs. |
| [`workflows/`](workflows/) | Multi-stage pipelines as typed Nickel DAGs. |
| [`skills/`](skills/) | Four agent skills for working in this repository. |
| [`xtask/`](xtask/) | Repository automation (`cargo xtask ...`). |
| [`docs/`](docs/) | Guides, and the vault of design decisions, audits and milestone receipts. |

Tools worth knowing about:

| Tool | Purpose |
|---|---|
| [`noble-pack`](tools/noble-pack/) | Packs single-ISA and multi-ISA `.npkg` containers. |
| [`noble-execd`](tools/noble-execd/README.md) | Daemon that runs `.npkg` files, including through `binfmt_misc`. |
| [`noble-human-signer`](tools/noble-human-signer/) | Air-gapped LMS/HSS key ceremony and signing. |
| [`noble-iroh-store`](tools/noble-iroh-store/) | Content-addressed store CLI over Iroh, compatible with Mantle. |
| [`mcp_json_egress_gatekeeper.nssa`](kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa) + [`stdlib_cabi.rs`](tools/noble-verify-abi/src/stdlib_cabi.rs) | Verified MCP JSON egress gatekeeper policy engine (`noble_stdlib_mcp_policy_eval`) bound to [`mcp-json-gatekeeper.v1.json`](tools/noble-spec-dossier/dossiers/mcp-json-gatekeeper.v1.json). |
| [`structured_frontend.rs`](crates/noble-ssa/src/structured_frontend.rs) | Strictly untrusted structured Rust-subset (`#[repr(packed)]` BE/LE views, `for i in 0..n`, `uses`, `split_mut`/`par_split_mut`) -> canonical `.nssa` frontend. |
| [`noble-verify-abi`](tools/noble-verify-abi/) | The verifier as a bare-metal static library with a C ABI (`noble_npkg_open_admitted_v3`). |
| [`noble-rtl`](tools/noble-rtl/) | RTL lowering and equivalence checking for Lattice ECP5. |
| [`wasm_emit.rs`](crates/noble-lower/src/wasm_emit.rs) + [`wasm_t2.rs`](crates/noble-verify-core/src/wasm_t2.rs) | Pure-Rust `.nssa` -> WebAssembly emitter + Verus-verified `wasm_interp_core` (`T2_PORTABLE_BYTECODE`). |

## Development

```sh
nix develop
cargo build --locked --release --workspace --bins
```

The `noble` binary is written to `target/release/`. With it on your `PATH`:

```sh
noble version --json               # version, identity scheme and frozen schemas
noble schemas --json               # validate the golden fixtures for every frozen schema
noble tcb-footprint --markdown     # TCB line counts
noble verify --help                # standalone verifier (noble-witness-check)
noble verify pcc --help            # consumer-side certification (noble-pcc)
noble store mantle-info --help     # store CLI
```

Run the gates before opening a pull request:

```sh
cargo xtask check-tcb-hygiene
cargo xtask check-zero-posix
cargo xtask check-public-release
cargo xtask readme --check
cargo xtask verify-verus
cargo xtask verify-vermilion-core
cargo test --offline -p noble-verify-core --test schema_freeze_v1
nix flake check --offline -L
```

`cargo xtask noble skill list` lists the bundled agent skills, and `cargo xtask noble mcp` starts an MCP server over stdio. The server is untrusted and outside the TCB.

The pipelines in [`workflows/`](workflows/), including the release gate [`noble-v1-release-gate.ncl`](workflows/noble-v1-release-gate.ncl), run with the `lattice` workflow runner, which is installed separately from the dev shell. [`CONTRIBUTING.md`](CONTRIBUTING.md) describes the contributor workflow and the TCB rules.

## Byte Levenshtein benchmark

[`kernels/search/`](kernels/search/) contains a bit-parallel (Myers) and a scalar byte-Levenshtein kernel, with a C header, [`levenshtein.h`](kernels/search/levenshtein.h), that exposes `noble_distance` and `noble_distances`. They are a development benchmark for Linux x86-64 and are not release-certified.

The Lean proofs cover two levels:

- The algorithm models (scalar, Myers and two packed Wagner–Fischer variants) return the minimum edit cost for all finite byte strings.
- For the exact machine-code images of the Blocks, Myers and scalar builds, `valid_run` theorems show that every call meeting the ABI preconditions returns that minimum in `RAX` within a stated bound, with the callee-saved registers restored.

These theorems are about a scalar x86-64 model of specific images. They do not cover the compiler, the host allocator or the physical CPU. [`docs/byte-levenshtein.md`](docs/byte-levenshtein.md) explains how to run the benchmark and replay each proof, and what each theorem states.

## Documentation

- [`docs/QUICKSTART.md`](docs/QUICKSTART.md): the consumer and verifier paths in full.
- [`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md): supported targets, what the proofs establish, and the residual assumptions.
- [`docs/KEY_CEREMONY.md`](docs/KEY_CEREMONY.md): the air-gapped LMS/HSS root ceremony and keyless pinning.
- [`docs/architecture-and-roadmap.md`](docs/architecture-and-roadmap.md): architecture, integration status and roadmap.
- [`docs/byte-levenshtein.md`](docs/byte-levenshtein.md): the Levenshtein benchmark and its native proofs.
- [`docs/vault/`](docs/vault/): the engineering record. Start with the [overview](docs/vault/00-noble-overview-and-hourglass-architecture.adoc), the [TCB invariants](docs/vault/02-audit-postmortems-and-tcb-invariants.adoc), the [open boundaries](docs/vault/05-nssa2b-direction-and-open-boundaries.adoc) and the [proof-claims audit](docs/vault/37-proof-claims-and-release-evidence.adoc).
- Tool guides: [`noble-execd`](tools/noble-execd/README.md), [`noble-stage0-check`](tools/noble-stage0-check/README.md), the [C consumer demo](examples/ff-consumer-demo/) and the [verified standard library](examples/verified-stdlib/).
- [`CONTRIBUTING.md`](CONTRIBUTING.md), [`SECURITY.md`](SECURITY.md), [`CHANGELOG.md`](CHANGELOG.md) and [`AGENTS.md`](AGENTS.md), the operating rules for AI agents working in this repository.

This file, the scope card, the quick start, the key ceremony guide, `AGENTS.md` and the vault are the canonical documentation for current Noble. The earlier concatenative Noble (v0) is archived at the git tag `v0-final`.

## License

Apache-2.0. See [`LICENSE`](LICENSE) and, for third-party attributions, [`NOTICE`](NOTICE).
