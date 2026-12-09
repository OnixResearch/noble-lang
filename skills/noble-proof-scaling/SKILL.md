---
name: noble-proof-scaling
description: Scale pure Lean 4.35 machine-byte proofs to multi-kilobyte cryptographic and OS binaries under strict 8 MiB nanoda_bin stack limits, triple-kernel verification (nanoda_bin + con-ron + leanchecker-paranoid), and full P1-3 + P2-2 consumer-owned Option B certify_option_b bindings.
---

# Noble Lean 4.35 Triple-Kernel Proof Scaling Playbook

Use this skill when writing or scaling pure Lean 4.35 machine-byte refinement proofs in `verification/gpu-lower/proofs/` and wiring consumer-owned Option B admission tests in `crates/noble-pcc/tests/`.

This playbook is distilled directly from Noble's verified production machine-byte proofs:
- **ChaCha20 (RFC 8439):** `4,226 B` (`NobleRfc8439FullAlgByteProof.lean`)
- **ML-KEM-1024 (FIPS 203):** `7,171 B` (`NobleMlKem1024FullByteProof.lean`)
- **ML-DSA-87 (FIPS 204):** `6,390 B` (`NobleMlDsa87FullByteProof.lean`)
- **Keccak-f[1600] / SHA3-384 / SHA3-512 / SHAKE256 (FIPS 202):** `14,509 B` (`NobleKeccakF1600FullByteProof.lean`, `23` exported theorems, `nanoda_bin` 8 MiB `5,874` decls, `con-ron` `5,409` decls, `leanchecker-paranoid` PASS)

---

## 1. Strict Pure-Kernel Axiom Law (Zero Escape Hatches)

Every canonical Lean module MUST satisfy:
- **Zero forbidden tactics/axioms:** `0 sorry`, `0 admit`, `0 native_decide`, `0 bv_decide`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`.
- **Standard axioms ONLY:** `#print axioms <thm>` on EVERY exported root theorem MUST be a subset of:
  ```text
  ["propext", "Classical.choice", "Quot.sound"]
  ```
- **No committed `.olean` files:** Never commit `.olean` artifacts into `verification/gpu-lower/proofs/` (`./scripts/check-tcb-hygiene.sh` gate 5 enforces `0` `.olean`s).

---

## 2. Surviving Strict 8 MiB `nanoda_bin` Stack (`ulimit -s 8192`)

`nanoda_bin` enforces a hard `stack_size_bytes: 8_388_608` (8 MiB) limit. Proof terms that elaborate cleanly in `lean` will stack-overflow `nanoda_bin` unless engineered with these four structural patterns:

### 2.1 Factor Per-Instruction & Per-Round Lemmas into Top-Level `private theorem`s
- **Anti-pattern:** Monolithic proof blocks inlining instruction decoding, PC lookup, and 24-round / 256-coeff symbolic execution produce deeply nested kernel ASTs that blow 8 MiB stack.
- **Pattern:** Hoist every recurring decode prefix, PC lookup, round step, and register/stack preservation step into its own top-level `private theorem`. `nanoda_bin` typechecks each constant independently with a shallow stack frame, then composes flat constant references in the top-level theorem.

### 2.2 Eliminate Deep Lazy Setter Thunk Chains with `PolyTree 8`
- **Anti-pattern:** Updating a 256-coefficient array (ML-KEM / ML-DSA NTT) or 25-lane state via 256 nested functional updates `fun i => if i = k then v else ...` builds a 256-deep reduction chain that explodes both kernel time and stack depth.
- **Pattern (`NobleMlKem1024FullByteProof.lean`):** Represent large fixed-size arrays as a balanced binary tree `PolyTree 8` (`leaf (v : Nat)` / `node (l r : PolyTree n)`), with `PolyTree.get`, `PolyTree.set`, `PolyTree.get_set_eq`, and `PolyTree.get_set_ne`. Every lookup and update has strict `O(log N)` depth (`8` for 256 elements).

### 2.3 Balanced 32-Byte Chunk Lists (`List (List UInt8)`) for Linear `O(N)` Scaling
- **Anti-pattern:** Representing a `4 KB`–`64 KB` machine-code image as a single flat `List UInt8` creates an `N`-deep `List.cons` spine that overflows `nanoda_bin` at 8 MiB.
- **Pattern:** Split emitted bytes into `List (List UInt8)` chunks of at most `32` bytes (`LEAN_CODE_CHUNK_BYTES = 32` / `STORE_WORLD_LEAN_CHUNK_BYTES = 32`) and validate via streaming chunk walkers (`validateStoreWorldLinked`). This scales linearly (`~120 ms/KB`) up to `65 KB+` under strict 8 MiB stack.

### 2.4 Scoped `maxRecDepth`, `with_reducible rfl`, and `O(1)` Congruence Transport
- Scope `set_option maxRecDepth 4096 in` narrowly on byte-list definitions and `rfl` validators `>= 191 B` (never globally).
- Prefer `with_reducible rfl` when reducing 64-bit `BitVec` literals to avoid `Nat.rec` blowup.
- Quantify `∀ (havoc : Nat → CallerSavedHavoc)` **outside** `∃ steps post` (universal havoc, never angelic existential havoc).
- For universal initial SIMD state (`ymmInit`, `zmmHiInit`, `kInit`), run heavy `rfl` validation **once** on a closed zero term and transport to universal binders in `O(1)` via an abstract congruence lemma (`sw_validate_congr`).

---

## 3. Full P1-3 + P2-2 Consumer-Owned Option B Bindings

Under Noble's Option B (`crates/noble-pcc/src/release/option_b_sandbox.rs`, `check.rs`), `noble-pcc` verifies the exported Lean kernel DAG directly against consumer-owned `OptionBTargetBinding` expectations — never trusting detached strings or compiler claims:

1. **`OptionBExpectedDefValue::ByteListMatchingBlake3`** (Mandatory P1-3):
   - Binds the verbatim emitted x86-64 byte list (flat or chunked `List (List UInt8)`) inside the exported kernel DAG directly to `artifact_blake3` and `expected_len`.
   - `noble-pcc` verifies that `List` and `UInt8` resolve to authorized Lean 4.35 prelude declarations (blocking shadowed definitions).
2. **`OptionBExpectedDefValue::ExactDefValueAst`**:
   - Binds semantic constants, program ASTs, or alpha-normalized `ssa_blake3` definitions by exact exported kernel AST.
3. **`OptionBExpectedDefValue::CompanionTheoremAst`** (Mandatory P2-2):
   - Must conjoin **BOTH** `evalStoreWorldProg` semantic equivalence **AND** exact universal `swStepBound` equality (e.g., via pure definitional `optb_stepList_flat`, closing the Wave-4 P2-2 step-bound escape hatch).
4. **Constructive Non-Vacuity Probes (`#noble_nonvacuous_check`)**:
   - Import `NobleOptionBTactics` (`verification/gpu-lower/proofs/NobleOptionBTactics.lean`) and attach `#noble_nonvacuous_check <thm>` to every exported top-level theorem, alongside explicit `EntryPreSat` satisfiability witnesses, proving no precondition is vacuously `False`.

---

## 4. Triple-Kernel Replay & Public `certify_option_b` Façade

Every canonical proof must clear **all three independent kernels** AND the live public `noble_pcc::release::certify_option_b` façade:

1. **Lean 4.35.0** elaboration + `leanexport` NDJSON DAG export (`0` errors, `0` forbidden axioms).
2. **`nanoda_bin`** (independent Rust kernel) under strict `ulimit -s 8192` (`stack_size_bytes: 8_388_608`, `unpermitted_axiom_hard_error: true`, `unsafe_permit_all_axioms: false`).
3. **`con-ron --verified --jobs=1`** (independent Rust kernel).
4. **`leanchecker-paranoid --fresh --from-export`** (independent C++ kernel with module-specific stdout sentinel).

### Wiring & Running Live Option B Admission Tests
Follow `crates/noble-pcc/tests/keccak_f1600_option_b_proof.rs`, `mldsa87_option_b_proof.rs`, and `option_b_facade.rs`:
- Invoke public `noble_pcc::release::certify_option_b(...)` with full P1-3 + P2-2 `OptionBTargetBinding`.
- Round-trip the resulting `ReleaseReceipt` through `UntrustedReceipt::revalidate_against(...)`.
- Add at least 4 fail-closed live negative controls:
  1. 1-byte tampered artifact (`artifact_blake3` mismatch -> rejected).
  2. Detached hex binding without `ByteListMatchingBlake3` -> rejected.
  3. Missing or tampered `CompanionTheoremAst` / `ExactDefValueAst` -> rejected.
  4. Forbidden axiom (`E_OPTB_FORBIDDEN_AXIOM`) -> rejected.

```bash
# Run Option B facade & cryptographic byte-proof integration tests:
cargo test --locked -p noble-pcc --test option_b_facade
cargo test --locked -p noble-pcc --test keccak_f1600_option_b_proof
cargo test --locked -p noble-pcc --test mldsa87_option_b_proof
cargo test --locked -p noble-pcc --test mlkem1024_option_b_proof

# Register canonical Lean modules in scripts/check-tcb-hygiene.sh and verify 10/10 PASS:
./scripts/check-tcb-hygiene.sh
```
