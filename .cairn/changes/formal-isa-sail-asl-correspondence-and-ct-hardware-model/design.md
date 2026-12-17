## Architecture & Trust Boundaries

1. **Authoritative ISA Extraction Pipeline:** Pin upstream RISC-V Sail (Lean 4 backend) and ARM ASL reference semantics digests in `pins/`, extract only the exact instruction subset used by Noble (`rv64im`, `A64Inst`, `X86Inst`), and prove per-instruction bisimulation theorems in pure Lean 4.35 (`IsaSailAslCorrespondence.lean`).
2. **Microarchitectural Observer Extension:** Extend `execX86MemLogged` / `Aarch64PureSem` with an explicit `MicroArchObs` projection (64 B cache-line index of every load/store, every PC/branch outcome, plus denylist of data-dependent-timing opcodes) while keeping speculative transient execution (Spectre/Meltdown) honestly disclosed in `ResidualAssumption::CpuMicroarchitecture`.
3. **Triple-Kernel Purity:** All correspondence and microarchitectural theorems MUST pass strict 8 MiB `nanoda_bin`, `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh` with `0` native axioms.
