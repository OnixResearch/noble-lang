# Contributing to Noble (`OnixResearch/noble-lang`)

Thank you for your interest in Noble! Noble is an active **research preview**
exploring proof-carrying machine-code containers (`.npkg`), minimal `#![no_std]`
proof replay, and multi-target formal refinement. Because Noble's core goal is a
minimal, auditable Trusted Computing Base (TCB), pull requests are held to
strict static hygiene, type-level safety, and multi-kernel proof standards.

Before editing TCB code, read:
- [`docs/SCOPE_CARD.md`](docs/SCOPE_CARD.md) — current verification boundaries
  and mandatory `ResidualAssumption` disclosures
- [`docs/vault/02-audit-postmortems-and-tcb-invariants.adoc`](docs/vault/02-audit-postmortems-and-tcb-invariants.adoc)
  (§7) — the **18 Never-Regress TCB Invariants**

---

## 1. Repository Architecture & Experimental Quarantine

Noble enforces a strict trust boundary across its workspace and standalone
tools:

| Trust Zone | Paths | Rules |
|---|---|---|
| **Trusted Minimal / Zero-POSIX `#![no_std]` TCB** | `crates/noble-pcc-elf-core/`, `crates/noble-ssa-ast/`, `crates/noble-verify-core/`, `crates/noble-pcc/`, `crates/noble-witness-check/`, `tools/noble-pcc-self/`, `tools/noble-stage0-check/` (plus optional PVH extension `crates/noble-pcc-core/`) | Strict `#![forbid(unsafe_code)]` (Rust) or freestanding zero-libc ISO C89 (`tools/noble-stage0-check/`), zero `#[allow(...)]`, zero `..` wildcards in digest/binding/admission code, downward prod-LOC ratchet on `crates/noble-pcc/src/` (`<= 16,396`). |
| **Trusted Formal Semantics** | `verification/gpu-lower/proofs/` | Pure Lean 4.35.0; triple-kernel checked (`nanoda_bin` 8 MiB + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`); zero `sorry`/`axiom`/`native_decide`/`bv_decide`; zero committed `.olean` files. |
| **Untrusted Compilers, Oracles & Tooling** | `crates/noble-lower/`, `crates/noble-isa-lap/`, `crates/noble-ssa/`, `crates/noble-store-core/`, `crates/noble-embed/`, `crates/noble-tools/`, `crates/noble-ci-gates/`, `crates/noble-spec-dossier/`, `crates/noble-workflow-tools/`, `tools/noble-nld1-export/`, `tools/noble-rust-to-nssa/`, `tools/x86-oracle-ci/`, `xtask/` | Still `#![forbid(unsafe_code)]`, but NEVER trusted for soundness. Must NEVER emit authoritative Lean proof tactics or synthetic `independent_kernel_verified: true`. |
| **Experimental Quarantine** | **`crates/noble-research/`** | Strictly opt-in research prototypes (GPU/MLIR/MLX/RWKV-7/LSP/legacy helpers). **Zero TCB crate may ever depend on `crates/noble-research/`.** Keep exploratory or unverified prototypes quarantined here until specified, cleaned up, and verified. |

### Pure `.nssa` Waist & Spec/Impl Separation

- Verified hot paths are authored in pure **Noble SSA (`.nssa`)**. Do not
  introduce new surface languages or re-add deprecated v0 `.ncore` frontends.
- Keep `Noble SSA` free of tracing GC, async/await runtimes, shared-memory
  multithreading, unbounded recursion, and hot-path heap allocation.
- Never modify a frozen `spec_id` or Dual-Spec Dossier (`crates/noble-spec-dossier/`)
  to make an implementation pass.

---

## 2. Development Environment

Enter the pinned Nix development shell (which exports the exact BLAKE3-pinned
Rust toolchain, Lean 4.35.0, `leanexport`, `nanoda_bin`, `con-ron`,
`leanchecker-paranoid`, `b3sum`, and C/binutils tools):

```sh
nix develop
```

Build the workspace offline:

```sh
cargo build --locked --workspace --bins
```

---

## 3. Rust Standards & Compile-Time Safety

Every Rust contribution must satisfy the following invariants (enforced by
`cargo xtask check-tcb-hygiene`):

1. **`#![forbid(unsafe_code)]` everywhere:** Workspace lint
   `workspace.lints.rust.unsafe_code = "forbid"` applies to every crate root
   (Gate 2).
2. **Zero `#[allow(...)]` suppressions in hardened modules:** Do not add
   `#[allow(...)]` lint suppressions in hardened TCB, compiler, tool, test, or
   `xtask` modules (Gate 1). Fix the underlying issue directly.
3. **Make invalid states unrepresentable:**
   - Wrap authenticated/validated TCB values in private-constructor newtypes and
     closed enums.
   - **Never** derive `Deserialize` on in-memory proof witness types (Gate 3).
   - **Forbid `..` struct wildcards** inside TCB digest, binding,
     serialization-check, and admission functions so adding any new field is an
     immediate compile error.
4. **Zero-POSIX `#![no_std]` purity:** `crates/noble-pcc-elf-core`,
   `crates/noble-ssa-ast`, and `crates/noble-verify-core` must compile cleanly
   offline on bare-metal `x86_64-unknown-none`, `aarch64-unknown-none`, and
   `riscv64gc-unknown-none-elf` with zero POSIX/ambient OS calls (Gate 11).
5. **No new Bash/Python glue scripts:** Repository automation lives in pure
   Rust (`xtask/`) or typed Lattice Nickel DAGs (`workflows/*.ncl`), enforced by
   the script ratchet (Gate 14).
6. **Zero private host/path leaks:** Never commit absolute user home-directory
   or temporary-directory paths, private hostnames, personal usernames, or LAN
   IP addresses in code, tests, or `docs/vault/*.adoc` notes (Gate 7).

---

## 4. Lean 4.35 Triple-Kernel Proof Standards

Every canonical Lean module under `verification/gpu-lower/proofs/` MUST pass:

1. **Lean 4.35.0 compilation** with zero warnings where practical and zero
   forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`,
   anti-bypass attributes; Gates 6 & 15).
2. **Permitted axioms strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`**.
3. **All three independent proof kernels:**
   - `nanoda_bin` under a strict **8 MiB stack** (`ulimit -s 8192`,
     `stack_size_bytes: 8388608`, `unpermitted_axiom_hard_error: true`).
     Factor per-instruction decode/step lemmas into top-level `private theorem`s
     to avoid deep-recursion stack overflows.
   - `con-ron --verified --jobs=1`
   - `leanchecker-paranoid --fresh --from-export`
4. **Flake & uniqueness registration:** Register new canonical Lean modules in
   `flake.nix` and `crates/noble-ci-gates/src/lean_dup_check.rs`, and keep
   `lean-core-uniqueness` at `0` violations.
5. **Zero committed `.olean` files:** Build outputs must never be checked into
   git (Gate 5).

---

## 5. Hardware Fuzzing & Negative Controls

- Every new x86-64 / AVX2 / AVX-512 codegen path requires live hardware
  differential fuzzing (`>= 5,000` calls) with `PROT_NONE` guard pages and
  poisoned stack frames (`0xA5A5A5A5DEADBEEF`), reporting `0` mismatches, `0`
  unexpected `SIGSEGV`, and `0` callee-saved register clobbers — paired with
  well-formed fail-closed negative controls (e.g., active-lane guard fault or
  semantic mutant rejection).
- Empirical hardware runs are strictly labeled `ObservedRun`, never proof
  certificates.

---

## 6. Mandatory `cargo xtask` & CI Gates

Run these locally before opening a pull request:

```sh
# 1. Static TCB hygiene, downward LOC, Zero-POSIX, script & Lean anti-bypass gates
cargo xtask check-tcb-hygiene

# 2. Zero-POSIX #![no_std] bare-metal targets & 3-target freestanding C99 (7/7)
cargo xtask check-zero-posix

# 3. Rust unit & integration tests (offline)
cargo test --offline --workspace

# 4. Schema Freeze v1 & live TCB footprint audit
cargo test --offline -p noble-verify-core --test schema_freeze_v1
cargo run --offline -p noble-ci-gates -- tcb-footprint-report

# 5. Verus contracts (required when editing noble-pcc-elf-core or noble-pcc-core)
cargo xtask verify-verus

# 6. Pure-sandbox Nix flake checks (when editing Lean proofs or Nix files)
nix flake check --offline -L

# 7. Generated README figures match the tree
cargo xtask readme --check
```

Figures in `README.md` between `<!-- gen:KEY -->` and `<!-- /gen -->` markers are
rendered from the tree. Do not edit them by hand: run `cargo xtask readme` to
update them, and `cargo xtask readme --list` to see every key and its value.

When changing Stage0 C89 (`tools/noble-stage0-check/`), verify both freestanding
zero-libc builds (`nm -u` = `0` undefined symbols under `-std=c89 -Wall -Wextra -Werror -pedantic -DSTAGE0_FREESTANDING`)
and full ASAN+UBSAN parity (`test_stage0_parity`).

---

## 7. Pull Request Checklist & Licensing

- Keep changes narrowly scoped and include fail-closed negative tests for every
  new invariant or security fix.
- Update `docs/SCOPE_CARD.md`, `CHANGELOG.md`, and relevant `docs/vault/*.adoc`
  notes honestly whenever verification boundaries, TCB counts, or milestones
  change.
- By submitting a Contribution to this repository, you agree that your
  Contribution is licensed under the **Apache License, Version 2.0** (see
  Section 5 of [`LICENSE`](LICENSE)) and preserves third-party notices in
  [`NOTICE`](NOTICE).
