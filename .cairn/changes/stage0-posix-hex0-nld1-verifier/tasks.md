## Phase 1: Pinned `stage0-posix` Offline Bootstrap Substrate

- [ ] [serial] Pin an exact `oriansj/stage0-posix` revision + BLAKE3-256 manifest of the 357-byte `hex0` seed and pure-source `M2-Planet` bootstrap chain; verify deterministic offline bootstrap inside an empty-compiler sandbox (`0` `gcc`/`clang`/`rustc` on `PATH`). r[STG0-BOOT-01]

## Phase 2: Minimal `M2-Planet` C Implementation (`tools/noble-stage0-checker/`)

- [ ] [parallel] Implement `stage0_blake3.c` and `stage0_container.c` in strict `M2-Planet` C (bounded static memory, zero external libc/POSIX, zero recursion) and verify `46/46` `.npkg` + `40/40` `.nsto` conformance vector parity. r[STG0-CHECK-01]
- [ ] [parallel] Implement `stage0_nld1.c` and `stage0_cic.c` in strict `M2-Planet` C matching `LeanExportCicSpec.lean` (`OPTB_BASE_DECL_DIGEST_DOMAIN` pins, explicit fuel, `Ind.all` SCC strict positivity, `Sort 0`-only proof irrelevance, `Quot`/`Proj`/`Nat` rules). r[STG0-CHECK-01]

## Phase 3: Diverse Double-Checking DAG & Multi-Arch Parity

- [ ] [serial] Author typed Lattice Nickel DAG `workflows/noble-stage0-checker.ncl` bootstrapping `stage0-nld1-check` from the 357-byte `hex0` seed and asserting `100%` accept/reject verdict parity against `NoStdLeanKernel`, `nanoda_bin`, `con-ron`, and `leanchecker-paranoid` across all positive `NLD1` proofs and all CIC/container exploit fixtures. r[STG0-DDC-01]
- [ ] [serial] Verify reproducible `stage0-nld1-check` builds on `x86_64-linux` (and `aarch64`/`riscv64` via `stage0-posix` native seeds), add `Stage0Hex0VerifiedChecker` provenance support to `ClaimRegistry`, and pass `cargo xtask check-tcb-hygiene` (`14/14`). r[STG0-BOOT-01] r[STG0-DDC-01]
