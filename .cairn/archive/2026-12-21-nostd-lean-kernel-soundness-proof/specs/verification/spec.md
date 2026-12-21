# Mechanized soundness for the embedded `#![no_std]` Lean 4.35 kernel

## ADDED Requirements

### Requirement: NKERN-SOUND-01
r[NKERN-SOUND-01]

The embedded `#![no_std]` Lean 4.35 export kernel (`NoStdLeanKernel` and `NLD1` binary delta verifier) MUST be backed by a machine-checked soundness proof relating its `Ok` acceptance predicate to a formal Lean 4.35 CIC specification (`LeanExportCicSpec`).

- **Soundness implication:** `verify_export_dag(dag, root) == Ok(_)` or `verify_binary_delta_export(checkpoint, delta, root) == Ok(_)` MUST imply that `root` is a closed, cycle-free, safe theorem (`T : Prop`, `v : V`, `DefEq V T`) in `LeanExportCicSpec` whose transitive axioms are a subset of `["propext", "Classical.choice", "Quot.sound"]` pinned by `OPTB_BASE_DECL_DIGEST_DOMAIN`.
- **Fail-closed resource exhaustion:** Exhausting expression depth, fuel, declaration budget, or arena capacity MUST always return an error and MUST NEVER approximate or assume definitional equality.

#### Scenario: NKERN-CASE-01 mechanized kernel rejects all CIC soundness exploits

- GIVEN the adversarial CIC exploit suite (non-mutual `"ind"` block negative occurrence, empty `Eq.ctors`, parametric-universe `Prop` proof-irrelevance spoof, forged `num_nested != 0`, unpinned `Nat`/`String` literal, forged axiom digest, and `NLD1` base-declaration shadowing)
- WHEN evaluated by the Verus-verified `#![no_std]` `NoStdLeanKernel`
- THEN every exploit is rejected with its exact typed `E_KERNEL_*` / `E_DELTA_*` error code, while genuine `NobleMemFillComplete` (`4,062` decls) and `binary_delta_bench` `NLD1` exports succeed within budget

### Requirement: NKERN-DEFENSE-01
r[NKERN-DEFENSE-01]

Hosted Option B release certification (`noble-pcc`) MUST retain independent multi-kernel replay (`nanoda_bin` at strict 8 MiB stack, `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`) alongside the verified `#![no_std]` kernel, and receipts MUST distinguish hosted multi-kernel replay from standalone `#![no_std]` mechanized-kernel replay via a closed `KernelProofAuthority` enum.

#### Scenario: NKERN-CASE-02 closed authority enum prevents silent downgrade

- GIVEN a receipt produced solely by bare-metal `#![no_std]` `NoStdLeanKernel` replay without hosted `nanoda_bin`/`con-ron`/`leanchecker-paranoid` runs
- WHEN inspected by `noble-pcc` release policy checks requiring hosted multi-kernel replay
- THEN the closed `KernelProofAuthority` type prevents the bare-metal receipt from masquerading as a hosted triple-kernel release receipt
