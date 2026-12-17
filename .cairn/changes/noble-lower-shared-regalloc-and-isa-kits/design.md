## Architecture & Trust Boundaries

1. **100% Untrusted Compiler Architecture (`AGENTS.md §3`):** `crates/noble-lower/src/shared_ra/` lives strictly inside untrusted `noble-lower`. It NEVER emits Lean source, proof tactics, or `independent_kernel_verified: true` — it emits only raw machine bytes + data-only `locations/v2` hints that consumer-owned `noble-pcc` / `NobleNativeRefine*` independently validate fail-closed.
2. **Compact `TargetBackendKit` Separation:**
   - **Shared (`shared_ra/`):** CFG/structured-loop vreg MIR, liveness & lifetime-hole computation, hole-aware linear-scan register allocation, callee-saved/spill frame layout (`peakStackFn`-exact), cycle-safe parallel-copy resolution (`block_params`), value-pinned fact propagation, and `locations/v2` report construction.
   - **Per-ISA Kit (`kits/{x86_64,aarch64,riscv64}.rs`):** Calling convention (`SysV AMD64`, `AAPCS64`, `RV64 LP64`), fixed-register constraints (e.g., `rcx` shifts, `rax`/`rdx` `mul`), typed instruction selection (`X86Inst`/`A64Inst`/`Rv64Inst` — 100% covered by `lap-constructor-audit`), prologue/epilogue emission, and local peepholes.
3. **Deterministic Byte-Identical Lowering:** Every pass iterates in dense block/value-id order (`BTreeMap`/`Vec`, never `HashMap`), guaranteeing byte-identical machine code across runs and platforms.
