---
name: noble-boundary-audit
description: Perform adversarial TCB and formal-proof boundary audits using all 18 verbatim Never-Regress TCB Invariants, check-tcb-hygiene.sh (10/10), Verus (400/400), Vermilion zero-Z3 (680/680 core), Rust type-level invariants, and Option B prelude/axiom Merkle-pin checks.
---

# Noble Adversarial TCB & Boundary Audit Playbook

Use this skill before merging any TCB change (`crates/noble-pcc-core`, `crates/noble-ssa`, `crates/noble-pcc`, `verification/gpu-lower/proofs/`), before spawning swarm workers, or when running an adversarial review wave.

> **Single Unifying Lesson:** Almost zero defects in Noble's history came from false Lean theorems passing the kernel. Nearly every P0/P1 failure occurred in the **glue around Lean** — where the source hashed, the `.olean` imported, the bytes extracted from an ELF, the physical memory loaded by the VMM, and the receipt ingested by coverage or admission stopped referring to the exact same object.

---

## 1. Mandatory 18 Never-Regress TCB Invariants (Verbatim)

Source of truth: `docs/vault/02-audit-postmortems-and-tcb-invariants.adoc §7`. Inject all 18 verbatim into every swarm implementation brief and pre-merge audit prompt:

1. **Consumer-Owned Statement & Receipt Binding:** `noble-pcc` alone renders theorem statements from parsed inputs and writes receipts. Never allow `noble-lower`, JS harnesses, or ELF notes to author Lean proof statements, `status: "verified"` receipts, or axiom counts.
2. **In-Memory Pinned `src_snapshot/` (Zero Disk TOCTOU):** Read every `.lean` module in the transitive closure into memory once, hash and compare against a compiled-in `PINNED_*_SEMANTICS_BLAKE3`, write those exact bytes into a private `0o500`/`0o400` `src_snapshot/`, and compile with `-R <src_snapshot>`.
3. **Staged `LEAN_PATH` Order (`[out_olean, staged_base]`):** Never pass raw `--olean-dir` or callee store dirs on `LEAN_PATH`. Stage *only* enumerated, manifest-verified `.olean` files into a private `0o500` dir and place the fresh consumer `out_dir` strictly **first**.
4. **Canonicalize Before Sandbox `chdir`:** Always `fs::canonicalize` `--proof-dir` and `--olean-dir` before entering any sandbox directory so relative defaults never break cold builds.
5. **Exact Tool-Pin Equality in `trust_model` & Registration:** Require `!allow_unpinned_semantics && !allow_unpinned_lean && lean_binary_sha256 == PINNED_LEAN_435_BINARY_SHA256` for the strict `trust_model` (`"lean4.35+nanoda-8MB+leanchecker-paranoid"`). Custom `--expected-lean-sha256` MUST downgrade to `"unpinned-dev"` and fail `--register-store`.
6. **Strict 8 MiB `nanoda_bin` + Fresh `leanchecker-paranoid` Sentinel:** Configure `stack_size_bytes: 8_388_608` in *every* runner, require `nanoda_stack_size_bytes == 8_388_608` (no `serde(default)`) during receipt ingestion, and require `--fresh --verbose` with a module-specific stdout sentinel and zero error diagnostics.
7. **Reject Disk-Smuggled `Builtin` Origins & Unpinned Callees:** Store deserialization MUST reject any non-`CertifiedCaller` record loaded from disk and reject any `CertifiedCaller` lacking strict pinned dual-kernel trust.
8. **Static-PVH Physical Non-Overlap Across ALL `PT_LOAD`s:** On `--vaddr` / PVH ELFs, require `ET_EXEC`, zero `PT_DYNAMIC`/`PT_INTERP`/relocation sections, `p_paddr == p_vaddr` on **every** `PT_LOAD` (exec and non-exec alike), checked `p_paddr + p_memsz`, and pairwise physical non-overlap.
9. **`PT_DYNAMIC` Mapped-Byte Equality:** On dynamic ELFs, enforce `p_memsz == p_filesz` and byte-for-byte equality between `PT_DYNAMIC` file bytes and its mapped `PT_LOAD` slice at `p_vaddr` before scanning dynamic entries or relocations.
10. **Authoritative Loader-View Coverage & Recomputed Gate Invariants:** Derive `unverified_text_bytes` strictly from `PF_X` `PT_LOAD` minus the recomputed canonical union of verified ranges (never `.text` `sh_size`). Recompute `provenance_verified`, merged range counts, canonical leaf lengths, `elf_blake3`, `ssa_blake3`, and `stmt_blake3` during ingestion—never trust disk booleans or synthetic byte fixtures.
11. **Every Claimed Boot Image Verified + Host/Guest Tamper Controls:** If a milestone boots both Cloud Hypervisor and QEMU ELFs, run `verify-leaf-pcc --independent-kernel` on *both* final ELFs and require exact error-code negative controls (`E_PCC_LEAF_BYTES_MISMATCH` strictly on `rfl`/type mismatch, never on recursion-depth/module errors).
12. **Single-Read Verified Snapshots & Non-Widening Scope:** Never double-read a mutable store file between digest verification and lookup, and never let a caller-supplied scope override a tighter recorded unroll/bound limit.
13. **Whole-Input Parser Exhaustion & Structural AST Fidelity:** Reject trailing tokens after top-level `}` (`E_CALL_TRAILING_SOURCE`) and dead code after `ret` (`E_CALL_UNREACHABLE_AFTER_RET`). Any template lowerer MUST reject any AST deviation outside its supported structure and bind its hash to the exact lowered AST.
14. **Exact Width & Spec Parity on Target Decoders:** Enforce bit-width limits (e.g., WASM 5th-byte ULEB128 `<= 0x0f`) identically in JS/Rust and Lean, and test malformed encodings against the real runtime (`WebAssembly.validate`, live Zen 5 silicon) in CI.
15. **Commit-Bound Receipts & Honest Labels:** Record `git_commit` and `noble_pcc_sha256` in every milestone receipt; never label structural/policy checks as `admitted: true` without resolved certificates; keep `crates/noble-ssa` free of `Command::new`/compilers.
16. **Make Invalid States Unrepresentable (Newtypes, Closed Enums, Zero `..` Wildcards):** Wrap validated/authenticated TCB values in private-constructor newtypes (`VerifiedOleanBytes`, `CanonicalCalleeIdentifiers`, `VerifiedStoreWorldSlice`, `CheckedDefInit`) and closed enums (`StoreWorldExtractionMode`); **forbid `..` struct wildcards** inside TCB digest, binding, serialization-check, and admission functions so adding any field is an immediate compile error.
17. **Arbitrary `stackMem0`, Definite Assignment & Concrete `peakStackFn`:** Never default initial stack memory to `emptyMem` or hide peak stack behind unconstrained `∃ peakFn`; require `(stackMem0 : Mem)` and concrete `LinkedCallee.peakStackFn`, enforce definite assignment in both Rust parser and Lean safety checker, and poison stack frames (`0xA5A5A5A5DEADBEEF`) in live silicon fuzzing.
18. **Equal-Flag Unikernel Baselines, `#ifdef` Fallback Removal & Instruction-Derived Traces:** Share compiler optimization flags via a single compile-time `const` across baseline and upgraded builds (`UNIKERNEL_C_OPT_FLAG = "-O2"`), compile out replaced C fallbacks via `#ifdef`, prove zero fallback via live stub ablation, and derive DMA/memory access traces strictly from decoded machine instructions (`execX86MemLogged`) rather than self-reported lists.

---

## 2. Automated Verification Gates (Run Every Audit Wave)

```bash
# 1. Static TCB hygiene & downward prod-LOC ratchet (MUST pass 10/10):
./scripts/check-tcb-hygiene.sh

# 2. Pinned Verus #![no_std] TCB core verification (400 verified, 0 errors, --no-cheating):
./scripts/verify-verus.sh

# 3. Zero-Z3 Vermilion -> Lean 4 #vrml_audit across production TCB core (680/680 = 100.0%):
./scripts/verify-vermilion-core.sh
# Optional full 9-module probe (including OS/PVH modules):
./scripts/verify-vermilion-core.sh --all-modules

# 4. Dependency isolation check (noble-pcc MUST NOT depend on noble-lower/noble-research/noble-pcc-legacy):
cargo tree -p noble-pcc --depth 2

# 5. Full workspace tests + zero-warning clippy + release claims check:
cargo test --locked --workspace
cargo clippy --locked --workspace --all-targets -- -D warnings
bun scripts/verify-release-claims.mjs --check-only
```

---

## 3. Structural Rust TCB & Option B Merkle-Pin Audit Checklist

Inspect diffs line-by-line against these high-signal failure classes:

### A. Rust Type-Level & Hygiene Invariants
- **Zero `..` struct wildcards** in any digest, binding, serialization, or admission function (`crates/noble-pcc/src/`, `crates/noble-ssa/src/sw_merkle_bridge.rs`). Every added field MUST trigger a compile error until explicitly hashed/checked.
- **Zero `#[allow(...)]`** on safety/bug-class lints in hardened TCB modules (`check-tcb-hygiene.sh` gate 1).
- **Zero `Deserialize` on proof-witness types** (`Validated*`, `Checked*`, `Verified*`, `ReleaseReceipt`, `ReleaseEvidence`, `LoaderImage`, `RxRange`, `Admitted*`, `SwImportId` — `check-tcb-hygiene.sh` gate 3).
- **Zero `unsafe` code** (`#![forbid(unsafe_code)]` at every workspace crate root — gate 2).
- **Zero subprocess/compiler creep** inside `crates/noble-ssa/src/` (`Command::new`, `std::process`, `clang`).
- **One-way downward TCB prod-LOC ratchet** (`crates/noble-pcc/src/` `<= 45,156` prod LOC — gate 10).

### B. Option B Export DAG Prelude & Axiom Merkle-Pin Checks (`crates/noble-pcc/src/release/option_b_sandbox.rs`)
- Verify every declared axiom in the exported NDJSON DAG is in `RELEASE_PERMITTED_AXIOMS` (`["propext", "Classical.choice", "Quot.sound"]`); any other axiom MUST fail closed with `E_OPTB_FORBIDDEN_AXIOM`.
- Verify every permitted axiom and core prelude declaration (`List`, `UInt8`, root instances/types) matches its compiled-in Lean 4.35 Merkle digest (`expr_merkle_digest` / `level_merkle_digest`), preventing prelude shadowing.
- Verify every `OptionBTargetBinding` includes at least one `ByteListMatchingBlake3` binding `artifact_blake3`, plus `ExactDefValueAst` and `CompanionTheoremAst` binding BOTH `evalStoreWorldProg` and `swStepBound`.
- Verify sandbox temporary directory creation is non-recursive with BLAKE3 nonce and teardown uses iterative bounded worklist (`safe_remove_private_tree`, depth cap `256`).

### C. Honesty & Anti-Overclaim Audit
Verify every receipt, Vault Note, and claim obeys exact scope boundaries:
- Never report per-artifact Lean byte refinement + differential fuzzing as a relational Lean equivalence proof.
- Never report abstract capability-graph projection non-interference as whole-OS DMA or timing isolation.
- Never report `nextpnr-ecp5` static P&R `Fmax` estimates as measured hardware throughput.
- Never claim `admitted: true` on structural/policy-only checks lacking resolved certificates.
- Include the mandatory 1-line audit in every PR, Vault Note, and milestone report:
  `Upstream Friction: none | <repo>: <gap> -> <upstream commit SHA / worker / Kiln blocker>`
