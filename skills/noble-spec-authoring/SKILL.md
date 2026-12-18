---
name: noble-spec-authoring
description: Author, red-team, freeze, and sign 4-layer BLAKE3 dual-spec dossiers (spec_id -> contract_id -> abi_id -> impl_cert) with 100% mutation kill rate, adversarial spec-breaker auditing, SP 800-208 LMS approval, and strict spec/implementation author separation.
---

# Noble Spec Authoring & Dual-Spec Dossier Workflow

Use this skill whenever defining or revising a behavioral specification in `OnixResearch/noble-lang` **before** any implementation synthesis agent runs.

> **Core Invariant:** Humans and spec-authoring agents own the **specification** and **frozen dossier**. Implementation agents NEVER modify a frozen `spec_id`, `pure_spec_ast`, or dossier (`E_SPEC_WRITE_FORBIDDEN`).

---

## 1. The 4-Layer Content-Addressed Identity Stack

Every Noble artifact is bound across four decoupled, domain-separated BLAKE3 layers (`tools/noble-spec-dossier/dossier.mjs`, `tools/noble-spec-dossier/blake3.mjs`, `crates/noble-ssa/src/nssa_merkle.rs`):

| Layer | Domain Tag | Canonical Inputs | Purpose |
|---|---|---|---|
| **1. `spec_id`** | `"noble-spec/v1"` | `canon{pure_spec_ast, spec_sem_id}` | Pure behavioral truth (target- & ISA-agnostic). |
| **2. `contract_id`** | `"noble-contract/v1"` | `canon{spec_id, types, ownership, capabilities, sparse_grades, oom_success_region}` | Resource, memory ownership, and capability contract (sparse-grade invariant: omitted/`null` grades hash identically). |
| **3. `abi_id`** | `"noble-abi/v1"` | `canon{contract_id, target, calling_conv, max_stack_bytes, allowed_clobbers}` | Target ABI & calling convention (e.g., System V AMD64, `wasm32`, `riscv64`, `aarch64`). |
| **4. `impl_cert`** | `"noble-impl-cert/v1"` | `{abi_id, artifact_blake3, core_sem_id, target_sem_id, checker_id, verification_tier, residual_assumptions, isa_required}` | Verified binary/artifact certificate. |

Dossier-level hashing also uses `"noble-spec-dossier/v1"` (`dossier_blake3`) and `"noble-oracle-vector/v1"` for concrete differential test vectors.

### Honest Verification Tiers (`verification_tier`)
Every `impl_cert` MUST declare its exact tier and residual TCB assumptions:
- `T1_NATIVE_BYTES` — Exact loader-view native machine bytes verified in Lean 4.35 (`OoO` step bounds only; never claim x86 cycle-WCET).
- `T1_RTL_HARDWARE` — Synthesizable clocked Verilog RTL verified against formal pipeline semantics.
- `T2_PORTABLE_BYTECODE` — Direct `.nssa -> wasm32` bytecode (browser/host JIT explicitly disclosed outside Lean TCB).
- `T3_ACCEL_IR` — Accelerator IR (GPU driver/runtime explicitly disclosed outside Lean TCB).

---

## 2. Dual-Spec Differential Checking & 100% Mutation Kill Rate

A single specification written by one agent is vulnerable to tautologies, missing edge cases, and reward-hacking loopholes. Every Noble dossier requires:

1. **Two Independent Executable Specs (`specA` vs `specB`):**
   - Author an algebraic/declarative reference (`specA`) and an independent state-machine or bit-exact oracle (`specB`).
   - Run `runDualSpecCheck` across boundary inputs (empty, max-length, near-`u64::MAX` wraparound, malformed headers, invalid opcodes, error paths). Any discrepancy emits a minimal distinguishing concrete counterexample.
2. **100% Mutation Kill Rate (`E_SPEC_MUTANT_SURVIVED`):**
   - Run `runMutationKillHarness` against adversarial spec/implementation mutants (off-by-one bounds, skipped checksum, silent state mutation on error, dropped capability check, unmasked wraparound).
   - **Hard Gate:** Every required mutant MUST be killed (`kill_rate == 1.0`). Any surviving mutant fails closed with `E_SPEC_MUTANT_SURVIVED`.
3. **Explicit Ownership & Write Footprints:**
   - Declare exact readable/writable buffer extents (`@pre writable_const`), zero-mutation guarantees on every error return path, and bounded narrow domains (e.g., boolean/phase flags constrained to `{0, 1}`).

### Reference Dossier Freeze & Verification Commands
```bash
# Run the full 4-layer identity, dual-spec, subsumption, and mutation kill-rate suite:
bun tools/noble-spec-dossier/verify-spec-dossier.mjs

# Freeze an existing domain dossier (examples in tools/noble-spec-dossier/):
bun tools/noble-spec-dossier/freeze-rfc8439-dossier.mjs
bun tools/noble-spec-dossier/freeze-mlkem1024-dossier.mjs
bun tools/noble-spec-dossier/freeze-mldsa87-dossier.mjs
bun tools/noble-spec-dossier/freeze-r5-composed-auth-nvme-dossier.mjs
```

Committed frozen dossiers live in `tools/noble-spec-dossier/dossiers/*.json`.

---

## 3. Adversarial Pre-Signoff Red-Teaming (`spec-breaker.mjs`)

Before requesting human cryptographic sign-off, run Noble's adversarial spec red-team tool (`tools/noble-spec-dossier/spec-breaker.mjs`, `trust_role: "adversarial-spec-red-team"`):

```bash
# Self-test all 9 adversarial loophole detectors + audit all committed dossiers:
bun tools/noble-spec-dossier/spec-breaker.mjs --self-test --json

# Red-team a specific draft or frozen dossier:
bun tools/noble-spec-dossier/spec-breaker.mjs --dossier tools/noble-spec-dossier/dossiers/pqc-mlkem1024-cnsa2.v1.json --json

# Audit every committed dossier in the repository:
bun tools/noble-spec-dossier/spec-breaker.mjs --all --json
```

`spec-breaker.mjs` catches AI reward-hacking loopholes before synthesis begins:
- **Narrow-domain trapdoors** (`SB_DOM_001_UNCONSTRAINED_NARROW_DOMAIN`, e.g., `cq_phase >= 2` unconstrained).
- **Silent error-path mutations** (`SB_WFP_001_SILENT_ERROR_PATH_MUTATION`, `SB_WFP_002_MISSING_OWNERSHIP_FOOTPRINT`).
- **Missing `u64` wraparound oracle vectors** (`SB_ARITH_002_MISSING_U64_WRAPAROUND_VECTOR`).
- **Canonical JSON & hash-binding integrity errors** (`SB_INT_004_*`, `SB_INT_005_*`).
- **Risk grades:** `A_HARDENED` through `F_BROKEN_SPEC` (use `--max-score <N>` as a CI gate).

> **Trust Boundary:** `spec-breaker.mjs` is an untrusted red-team pre-gate. It NEVER mints `ReleaseEvidence` and NEVER substitutes for triple-kernel Lean 4.35 verification in `noble-pcc`.

---

## 4. SP 800-208 `LMS_SHAKE_M32_H5` Detached Human Approval

Once a dossier passes dual-spec equivalence, 100% mutation kill rate, and `spec-breaker.mjs`, freeze its canonical JSON and attach a detached post-quantum NIST SP 800-208 LMS approval file (`noble-spec-dossier-lms-approval/v1`):

```json
{
  "schema": "noble-spec-dossier-lms-approval/v1",
  "dossier_blake3": "<64-hex-blake3>",
  "spec_id": "<64-hex-blake3>",
  "contract_id": "<64-hex-blake3>",
  "abi_id": "<64-hex-blake3>",
  "approved_by": "<human-reviewer>",
  "approved_at_utc": "2026-12-06T19:04:06Z",
  "signature_kind": "lms_shake_m32_h5_cnsa2",
  "lms_signature_hex": "<hex-encoded-SP-800-208-LMS_SHAKE_M32_H5-signature>"
}
```

See `tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.lms-approval.json` for a real committed approval verified by `crates/noble-pcc/src/pqc_lms.rs`.

---

## 5. Strict Spec/Impl Author Separation (`E_SPEC_WRITE_FORBIDDEN`)

- **During Spec Phase:** Iterate on `specA`, `specB`, mutation suite, and `spec-breaker.mjs` until `100%` mutation kill rate and clean red-team grade are achieved, then freeze and sign.
- **During Impl Phase:** Implementation and synthesis agents receive the frozen dossier as **strictly read-only input**.
  - `enforceSpecWriteSeparation` rejects any attempt by an implementation agent to modify `spec_id`, `pure_spec_ast`, oracle vectors, or the frozen dossier with **`E_SPEC_WRITE_FORBIDDEN`**.
  - If an implementation agent discovers a genuine ambiguity in a frozen spec, STOP and issue a versioned erratum (see `tools/noble-spec-dossier/dossiers/r5-nvme-queue-behavioral.v2.erratum.json`) requiring fresh human sign-off — never silently weaken a frozen spec.

---

## 6. Twin-Spec Multi-Variant Refinement Under a Single Frozen `spec_id`

A frozen `spec_id` + `contract_id` dossier is deliberately algorithm- and layout-agnostic so multiple implementations can share one immutable source of truth (see [`../noble-nssa-synth/references/twin-spec-and-checked-emitter.md`](../noble-nssa-synth/references/twin-spec-and-checked-emitter.md)):

1. **Plain `.nssa` Reference Twin First:** Implementation agents author a simple, readable `.nssa` reference twin first against the frozen `spec_id`, using it to validate edge cases and extract reusable Lean semantic lemmas.
2. **Fast / SIMD / Superopt Variants Against Identical `spec_id` + `contract_id`:** Optimized variants (AVX2/AVX-512VL, regalloc/superopt, or heuristics behind a narrow fail-closed `.nssa` emitter enforcing pre-wrap bounds checks) MUST prove refinement against the **exact same** frozen `spec_id` + `contract_id` without modifying the dossier (`E_SPEC_WRITE_FORBIDDEN`).
3. **Non-Admittable Dev Diagnostics:** Incremental `--only` or single-function checks during spec/twin iteration are strictly `DevDiagnostic`s (`admitted: false`) and NEVER substitute for full consumer-owned Option B triple-kernel certification.
